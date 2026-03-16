use std::collections::HashMap;
use std::fmt;

use crate::ast::{self, BinOp, Purity, UnOp};
use crate::types::{Type, TypeId};

// --- Error type ---

#[derive(Debug)]
pub struct TypeError {
    pub msg: String,
}

impl fmt::Display for TypeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "type error: {}", self.msg)
    }
}

type Result<T> = std::result::Result<T, TypeError>;

fn err(msg: impl Into<String>) -> TypeError {
    TypeError { msg: msg.into() }
}

// --- Environment ---

#[derive(Clone)]
pub struct Env {
    /// Variable bindings (name → type). Later entries shadow earlier ones.
    vars: Vec<(String, Type)>,
}

impl Env {
    fn new() -> Self {
        Env { vars: Vec::new() }
    }

    pub fn new_public() -> Self {
        Self::new()
    }

    fn bind(&mut self, name: String, ty: Type) {
        self.vars.push((name, ty));
    }

    fn lookup(&self, name: &str) -> Option<&Type> {
        self.vars
            .iter()
            .rev()
            .find(|(n, _)| n == name)
            .map(|(_, t)| t)
    }
}

// --- Type Checker ---

pub struct Checker {
    next_id: TypeId,
    /// Global name hints for abstract type IDs (for display purposes)
    pub type_names: HashMap<TypeId, String>,
}

impl Checker {
    pub fn new() -> Self {
        Checker {
            next_id: 0,
            type_names: HashMap::new(),
        }
    }

    fn fresh_id(&mut self) -> TypeId {
        let id = self.next_id;
        self.next_id += 1;
        id
    }

    /// Record display name hints for abstract type IDs based on the type structure.
    fn record_type_names(&mut self, ids: &[TypeId], ty: &Type) {
        if let Type::Record(fields) = ty {
            for (name, field_ty) in fields {
                if let Type::Transparent(inner) = field_ty
                    && let Type::Abstract(id) = inner.as_ref()
                    && ids.contains(id)
                {
                    self.type_names.insert(*id, name.clone());
                }
            }
        }
    }

    // =======================================================================
    // Top-level
    // =======================================================================

    pub fn check_program(&mut self, program: &ast::Program) -> Result<Vec<(String, Type)>> {
        let mut env = Env::new();
        self.check_program_with_env(&mut env, program)
    }

    pub fn check_program_with_env(
        &mut self,
        env: &mut Env,
        program: &ast::Program,
    ) -> Result<Vec<(String, Type)>> {
        let mut results = Vec::new();
        for item in &program.items {
            match item {
                ast::TopItem::Bind(bind) => {
                    let (display_name, display_ty, env_bindings) = self.check_bind(env, bind)?;
                    results.push((display_name, display_ty));
                    for (name, ty) in env_bindings {
                        env.bind(name, ty);
                    }
                }
                ast::TopItem::Expr(expr) => {
                    let ty = self.infer_expr(env, expr)?;
                    results.push(("_".into(), ty));
                }
            }
        }
        Ok(results)
    }

    /// Check a binding. Returns:
    /// - display name and type (for output, preserves Exists)
    /// - env bindings (opened existentials, for the environment)
    fn check_bind(
        &mut self,
        env: &Env,
        bind: &ast::Bind,
    ) -> Result<(String, Type, Vec<(String, Type)>)> {
        match bind {
            ast::Bind::Expr { name, ann, body } => {
                let ty = self.infer_expr(env, body)?;
                let ty = if let Some(ann_ty) = ann {
                    let expected = self.elaborate_type(env, ann_ty)?;
                    self.check_subtype_transparent(&ty, &expected)?;
                    expected
                } else {
                    ty
                };
                // Open existentials for the environment
                let (exist_ids, inner_ty) = ty.clone().open_exists();
                // Record name hints for abstract types
                self.record_type_names(&exist_ids, &inner_ty);
                Ok((name.clone(), ty, vec![(name.clone(), inner_ty)]))
            }
            ast::Bind::Include(expr) => {
                let ty = self.infer_expr(env, expr)?;
                let (_, inner_ty) = ty.clone().open_exists();
                if let Type::Record(fields) = &inner_ty {
                    let bindings: Vec<_> =
                        fields.iter().map(|(n, t)| (n.clone(), t.clone())).collect();
                    Ok(("_include_".into(), ty, bindings))
                } else {
                    Err(err(format!(
                        "include requires a record type, got {inner_ty}"
                    )))
                }
            }
        }
    }

    // =======================================================================
    // Type elaboration: surface type → semantic type
    // =======================================================================

    fn elaborate_type(&mut self, env: &Env, ty: &ast::Typ) -> Result<Type> {
        match ty {
            ast::Typ::Int => Ok(Type::Int),
            ast::Typ::Bool => Ok(Type::Bool),
            ast::Typ::Text => Ok(Type::Text),

            ast::Typ::TypeType => {
                // type ≈ ∃α.[= α]
                let id = self.fresh_id();
                Ok(Type::Exists(
                    vec![id],
                    Box::new(Type::Transparent(Box::new(Type::Abstract(id)))),
                ))
            }

            ast::Typ::Path(expr) => self.resolve_type_path(env, expr),

            ast::Typ::Record(decls) => self.elaborate_record_type(env, decls),

            ast::Typ::Fun {
                param,
                param_ty,
                ret_ty,
                purity,
            } => {
                let elab_param = self.elaborate_type(env, param_ty)?;
                // For dependent function types, the param may be used as a type in ret_ty
                let mut inner_env = env.clone();
                self.bind_param_in_env(&mut inner_env, param, &elab_param);
                let elab_ret = self.elaborate_type(&inner_env, ret_ty)?;

                // Handle existentials from parameter type
                let (param_exists, param_inner) = elab_param.open_exists();

                // For pure functions: ∃β̄.∀ᾱ.Σ₁ →P Σ₂
                // For impure functions: ∀ᾱ.Σ₁ →I ∃β̄.Σ₂
                if *purity == Purity::Pure {
                    // Pure: lift existentials from return type over the whole function
                    let (ret_exists, ret_inner) = elab_ret.open_exists();
                    let fun_ty = Type::Fun {
                        param: param.clone(),
                        param_ty: Box::new(param_inner),
                        ret_ty: Box::new(ret_inner),
                        purity: Purity::Pure,
                    };
                    let mut all_exists = ret_exists;
                    all_exists.extend(param_exists);
                    Ok(Type::wrap_exists(all_exists, fun_ty))
                } else {
                    // Impure: existentials in return type stay local
                    let fun_ty = Type::Fun {
                        param: param.clone(),
                        param_ty: Box::new(param_inner),
                        ret_ty: Box::new(elab_ret),
                        purity: Purity::Impure,
                    };
                    Ok(Type::wrap_exists(param_exists, fun_ty))
                }
            }

            ast::Typ::Singleton(expr) => {
                // [= E]: the type of E, wrapped in Transparent
                let ty = self.infer_expr(env, expr)?;
                let (_, inner) = ty.open_exists();
                Ok(Type::Transparent(Box::new(inner)))
            }

            ast::Typ::Where {
                base,
                field,
                refinement,
            } => {
                let base_ty = self.elaborate_type(env, base)?;
                let refine_ty = self.elaborate_type(env, refinement)?;
                self.apply_where(base_ty, field, refine_ty)
            }
        }
    }

    /// Resolve a type path expression (e.g., `A.t`) to a semantic type.
    fn resolve_type_path(&mut self, env: &Env, expr: &ast::Expr) -> Result<Type> {
        let ty = self.infer_expr(env, expr)?;
        let (_, inner) = ty.open_exists();
        match inner {
            Type::Transparent(t) => {
                // Freshen existentials so each use gets fresh abstract types
                Ok(self.freshen(*t))
            }
            other => Err(err(format!(
                "expression used as type but has type {other}, not a type value"
            ))),
        }
    }

    /// Replace bound type IDs in an Exists with fresh ones.
    fn freshen(&mut self, ty: Type) -> Type {
        match ty {
            Type::Exists(ids, body) => {
                let mut subst = HashMap::new();
                let mut new_ids = Vec::new();
                for id in &ids {
                    let new_id = self.fresh_id();
                    subst.insert(*id, Type::Abstract(new_id));
                    new_ids.push(new_id);
                }
                Type::Exists(new_ids, Box::new(body.substitute(&subst)))
            }
            other => other,
        }
    }

    fn elaborate_record_type(&mut self, env: &Env, decls: &[ast::Decl]) -> Result<Type> {
        let mut fields = Vec::new();
        let mut exist_ids = Vec::new();
        let mut inner_env = env.clone();

        for decl in decls {
            match decl {
                ast::Decl::Val { name, typ } => {
                    let elab = self.elaborate_type(&inner_env, typ)?;
                    let (ids, inner) = elab.open_exists();
                    exist_ids.extend(ids);
                    fields.push((name.clone(), inner.clone()));
                    inner_env.bind(name.clone(), inner);
                }
                ast::Decl::Type {
                    name,
                    def: Some(typ),
                } => {
                    // Transparent type: type t = T
                    let elab = self.elaborate_type(&inner_env, typ)?;
                    let (ids, inner) = elab.open_exists();
                    exist_ids.extend(ids);
                    let ty = Type::Transparent(Box::new(inner.clone()));
                    fields.push((name.clone(), ty.clone()));
                    inner_env.bind(name.clone(), ty);
                }
                ast::Decl::Type { name, def: None } => {
                    // Abstract type: type t
                    let id = self.fresh_id();
                    exist_ids.push(id);
                    let ty = Type::Transparent(Box::new(Type::Abstract(id)));
                    fields.push((name.clone(), ty.clone()));
                    inner_env.bind(name.clone(), ty);
                }
                ast::Decl::Include(typ) => {
                    let elab = self.elaborate_type(&inner_env, typ)?;
                    let (ids, inner) = elab.open_exists();
                    exist_ids.extend(ids);
                    if let Type::Record(inc_fields) = inner {
                        for (n, t) in &inc_fields {
                            inner_env.bind(n.clone(), t.clone());
                        }
                        fields.extend(inc_fields);
                    } else {
                        return Err(err("include in type requires a record type"));
                    }
                }
            }
        }

        Ok(Type::wrap_exists(exist_ids, Type::Record(fields)))
    }

    /// Bind a function parameter in the environment based on its type.
    fn bind_param_in_env(&mut self, env: &mut Env, name: &str, ty: &Type) {
        let (_, inner) = ty.clone().open_exists();
        env.bind(name.to_string(), inner);
    }

    /// Apply a `where (type .field = T)` refinement to a type.
    fn apply_where(&self, base: Type, field: &str, refinement: Type) -> Result<Type> {
        let (exist_ids, inner) = base.open_exists();
        match inner {
            Type::Record(fields) => {
                // Find the field and check it's a type component
                let mut new_fields = Vec::new();
                let mut found = false;
                let mut subst = HashMap::new();

                for (name, ty) in &fields {
                    if name == field {
                        found = true;
                        // The field should be Transparent(Abstract(id))
                        if let Type::Transparent(inner_ty) = ty
                            && let Type::Abstract(id) = inner_ty.as_ref()
                        {
                            // Replace this abstract type with the refinement
                            subst.insert(*id, refinement.clone());
                            new_fields.push((
                                name.clone(),
                                Type::Transparent(Box::new(refinement.clone())),
                            ));
                            continue;
                        }
                        return Err(err(format!(
                            "where: field '{field}' is not an abstract type component"
                        )));
                    }
                    new_fields.push((name.clone(), ty.clone()));
                }

                if !found {
                    return Err(err(format!(
                        "where: field '{field}' not found in record type"
                    )));
                }

                // Apply substitution to remaining fields
                let new_fields: Vec<_> = new_fields
                    .into_iter()
                    .map(|(n, t)| (n, t.substitute(&subst)))
                    .collect();

                // Remove the refined abstract type from existentials
                let new_exists: Vec<_> = exist_ids
                    .into_iter()
                    .filter(|id| !subst.contains_key(id))
                    .collect();

                Ok(Type::wrap_exists(new_exists, Type::Record(new_fields)))
            }
            _ => Err(err("where clause requires a record type")),
        }
    }

    // =======================================================================
    // Expression type inference
    // =======================================================================

    fn infer_expr(&mut self, env: &Env, expr: &ast::Expr) -> Result<Type> {
        match expr {
            ast::Expr::Int(_) => Ok(Type::Int),
            ast::Expr::Bool(_) => Ok(Type::Bool),
            ast::Expr::Str(_) => Ok(Type::Text),

            ast::Expr::Var(name) => env
                .lookup(name)
                .cloned()
                .ok_or_else(|| err(format!("unbound variable: {name}"))),

            ast::Expr::Record(binds) => self.infer_record(env, binds),
            ast::Expr::Proj(expr, field) => self.infer_proj(env, expr, field),
            ast::Expr::Fun {
                param,
                param_ty,
                body,
                purity,
            } => self.infer_fun(env, param, param_ty, body, *purity),
            ast::Expr::App(func, arg) => self.infer_app(env, func, arg),

            ast::Expr::If {
                cond,
                then_br,
                else_br,
                ann,
            } => self.infer_if(env, cond, then_br, else_br, ann),

            ast::Expr::Let(binds, body) => self.infer_let(env, binds, body),

            ast::Expr::Type(typ) => {
                let elab = self.elaborate_type(env, typ)?;
                Ok(Type::Transparent(Box::new(elab)))
            }

            ast::Expr::Seal(expr, typ) => self.infer_seal(env, expr, typ),

            ast::Expr::Ascribe(expr, typ) => self.infer_ascribe(env, expr, typ),

            ast::Expr::BinOp(op, lhs, rhs) => self.infer_binop(env, *op, lhs, rhs),
            ast::Expr::UnOp(op, expr) => self.infer_unop(env, *op, expr),
        }
    }

    fn infer_record(&mut self, env: &Env, binds: &[ast::Bind]) -> Result<Type> {
        let mut fields = Vec::new();
        let mut exist_ids = Vec::new();
        let mut inner_env = env.clone();

        for bind in binds {
            match bind {
                ast::Bind::Expr { name, ann, body } => {
                    let ty = self.infer_expr(&inner_env, body)?;
                    let ty = if let Some(ann_ty) = ann {
                        let expected = self.elaborate_type(&inner_env, ann_ty)?;
                        self.check_subtype_transparent(&ty, &expected)?;
                        expected
                    } else {
                        ty
                    };
                    let (ids, inner) = ty.open_exists();
                    exist_ids.extend(ids);
                    fields.push((name.clone(), inner.clone()));
                    inner_env.bind(name.clone(), inner);
                }
                ast::Bind::Include(expr) => {
                    let ty = self.infer_expr(&inner_env, expr)?;
                    let (ids, inner) = ty.open_exists();
                    exist_ids.extend(ids);
                    if let Type::Record(inc_fields) = inner {
                        for (n, t) in &inc_fields {
                            inner_env.bind(n.clone(), t.clone());
                        }
                        fields.extend(inc_fields);
                    } else {
                        return Err(err("include requires a record expression"));
                    }
                }
            }
        }

        Ok(Type::wrap_exists(exist_ids, Type::Record(fields)))
    }

    fn infer_proj(&mut self, env: &Env, expr: &ast::Expr, field: &str) -> Result<Type> {
        let ty = self.infer_expr(env, expr)?;
        let (exist_ids, inner) = ty.open_exists();
        match inner.lookup_field(field) {
            Some(field_ty) => {
                let field_ty = field_ty.clone();
                // Propagate existentials
                Ok(Type::wrap_exists(exist_ids, field_ty))
            }
            None => Err(err(format!("field '{field}' not found in type {inner}"))),
        }
    }

    fn infer_fun(
        &mut self,
        env: &Env,
        param: &str,
        param_ty: &ast::Typ,
        body: &ast::Expr,
        purity: Purity,
    ) -> Result<Type> {
        let elab_param = self.elaborate_type(env, param_ty)?;
        let (param_exists, param_inner) = elab_param.open_exists();

        let mut body_env = env.clone();
        body_env.bind(param.to_string(), param_inner.clone());

        let body_ty = self.infer_expr(&body_env, body)?;

        if purity == Purity::Pure {
            // Pure: existentials from body are lifted
            let (body_exists, body_inner) = body_ty.open_exists();
            let fun_ty = Type::Fun {
                param: param.to_string(),
                param_ty: Box::new(param_inner),
                ret_ty: Box::new(body_inner),
                purity: Purity::Pure,
            };
            // For pure functions, body existentials are lifted, param existentials too
            let mut all = param_exists;
            all.extend(body_exists);
            Ok(Type::wrap_exists(all, fun_ty))
        } else {
            // Impure: existentials stay in the return type
            let fun_ty = Type::Fun {
                param: param.to_string(),
                param_ty: Box::new(param_inner),
                ret_ty: Box::new(body_ty),
                purity: Purity::Impure,
            };
            Ok(Type::wrap_exists(param_exists, fun_ty))
        }
    }

    fn infer_app(&mut self, env: &Env, func: &ast::Expr, arg: &ast::Expr) -> Result<Type> {
        let func_ty = self.infer_expr(env, func)?;
        let (func_exists, func_inner) = func_ty.open_exists();
        let arg_ty = self.infer_expr(env, arg)?;
        let (arg_exists, arg_inner) = arg_ty.open_exists();

        match func_inner {
            Type::Fun {
                param: _,
                param_ty,
                ret_ty,
                purity: _,
            } => {
                // Check argument against parameter type (with subtyping)
                let subst = self.check_subtype(&arg_inner, &param_ty)?;

                // Apply substitution to return type
                let ret = ret_ty.substitute(&subst);

                // Combine existentials
                let mut all_exists = func_exists;
                all_exists.extend(arg_exists);
                // Remove any existentials that were resolved by subtyping
                all_exists.retain(|id| !subst.contains_key(id));

                Ok(Type::wrap_exists(all_exists, ret))
            }
            _ => Err(err(format!(
                "application to non-function type: {func_inner}"
            ))),
        }
    }

    fn infer_if(
        &mut self,
        env: &Env,
        cond: &ast::Expr,
        then_br: &ast::Expr,
        else_br: &ast::Expr,
        ann: &ast::Typ,
    ) -> Result<Type> {
        let cond_ty = self.infer_expr(env, cond)?;
        let (_, cond_inner) = cond_ty.open_exists();
        match cond_inner {
            Type::Bool => {}
            _ => return Err(err(format!("if condition must be bool, got {cond_inner}"))),
        }

        let ann_ty = self.elaborate_type(env, ann)?;

        let then_ty = self.infer_expr(env, then_br)?;
        let (_, then_inner) = then_ty.open_exists();
        self.check_subtype(&then_inner, &ann_ty)?;

        let else_ty = self.infer_expr(env, else_br)?;
        let (_, else_inner) = else_ty.open_exists();
        self.check_subtype(&else_inner, &ann_ty)?;

        Ok(ann_ty)
    }

    fn infer_let(&mut self, env: &Env, binds: &[ast::Bind], body: &ast::Expr) -> Result<Type> {
        let mut inner_env = env.clone();
        let mut all_exists = Vec::new();

        for bind in binds {
            let (_, _, env_bindings) = self.check_bind(&inner_env, bind)?;
            for (name, ty) in env_bindings {
                let (ids, inner) = ty.open_exists();
                all_exists.extend(ids);
                inner_env.bind(name, inner);
            }
        }

        let body_ty = self.infer_expr(&inner_env, body)?;
        let (body_exists, body_inner) = body_ty.open_exists();
        all_exists.extend(body_exists);

        // Only propagate existentials that are free in the body type
        let free = body_inner.free_abstracts();
        all_exists.retain(|id| free.contains(id));

        Ok(Type::wrap_exists(all_exists, body_inner))
    }

    fn infer_seal(&mut self, env: &Env, expr: &ast::Expr, typ: &ast::Typ) -> Result<Type> {
        let expr_ty = self.infer_expr(env, expr)?;
        let (_, expr_inner) = expr_ty.open_exists();

        let seal_ty = self.elaborate_type(env, typ)?;
        let (seal_exists, seal_inner) = seal_ty.clone().open_exists();

        // Check that the expression's type matches the signature
        self.check_subtype(&expr_inner, &seal_inner)?;

        // Return the sealed type with fresh abstract types
        // The abstract types from the signature become truly abstract
        let mut fresh_map = HashMap::new();
        let mut new_exists = Vec::new();
        for id in &seal_exists {
            let new_id = self.fresh_id();
            fresh_map.insert(*id, Type::Abstract(new_id));
            new_exists.push(new_id);
        }

        let result = seal_inner.substitute(&fresh_map);
        Ok(Type::wrap_exists(new_exists, result))
    }

    fn infer_ascribe(&mut self, env: &Env, expr: &ast::Expr, typ: &ast::Typ) -> Result<Type> {
        let expr_ty = self.infer_expr(env, expr)?;
        let (_, expr_inner) = expr_ty.open_exists();

        let asc_ty = self.elaborate_type(env, typ)?;
        let (_, asc_inner) = asc_ty.open_exists();

        // Transparent ascription: check subtype but keep the ascribed type
        // with transparent type components refined from the expression
        self.check_subtype_transparent(&expr_inner, &asc_inner)?;

        Ok(asc_inner)
    }

    fn infer_binop(
        &mut self,
        env: &Env,
        op: BinOp,
        lhs: &ast::Expr,
        rhs: &ast::Expr,
    ) -> Result<Type> {
        let lhs_ty = self.infer_expr(env, lhs)?;
        let (_, lhs_inner) = lhs_ty.open_exists();
        let rhs_ty = self.infer_expr(env, rhs)?;
        let (_, rhs_inner) = rhs_ty.open_exists();

        match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div => {
                self.expect_type(&lhs_inner, &Type::Int, "arithmetic operand")?;
                self.expect_type(&rhs_inner, &Type::Int, "arithmetic operand")?;
                Ok(Type::Int)
            }
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Gt | BinOp::Le | BinOp::Ge => {
                self.expect_type(&lhs_inner, &Type::Int, "comparison operand")?;
                self.expect_type(&rhs_inner, &Type::Int, "comparison operand")?;
                Ok(Type::Bool)
            }
            BinOp::And | BinOp::Or => {
                self.expect_type(&lhs_inner, &Type::Bool, "logical operand")?;
                self.expect_type(&rhs_inner, &Type::Bool, "logical operand")?;
                Ok(Type::Bool)
            }
        }
    }

    fn infer_unop(&mut self, env: &Env, op: UnOp, expr: &ast::Expr) -> Result<Type> {
        let ty = self.infer_expr(env, expr)?;
        let (_, inner) = ty.open_exists();
        match op {
            UnOp::Neg => {
                self.expect_type(&inner, &Type::Int, "negation operand")?;
                Ok(Type::Int)
            }
            UnOp::Not => {
                self.expect_type(&inner, &Type::Bool, "not operand")?;
                Ok(Type::Bool)
            }
        }
    }

    fn expect_type(&self, got: &Type, expected: &Type, context: &str) -> Result<()> {
        if self.types_equal(got, expected) {
            Ok(())
        } else {
            Err(err(format!("{context}: expected {expected}, got {got}")))
        }
    }

    // =======================================================================
    // Subtyping
    // =======================================================================

    /// Check t1 <: t2, returning a substitution for abstract types in t2.
    fn check_subtype(&self, t1: &Type, t2: &Type) -> Result<HashMap<TypeId, Type>> {
        let mut subst = HashMap::new();
        self.subtype(t1, t2, &mut subst)?;
        Ok(subst)
    }

    /// Check t1 <: t2 for transparent ascription (allows width subtyping).
    fn check_subtype_transparent(&self, t1: &Type, t2: &Type) -> Result<()> {
        let mut subst = HashMap::new();
        self.subtype(t1, t2, &mut subst)?;
        Ok(())
    }

    fn subtype(&self, t1: &Type, t2: &Type, subst: &mut HashMap<TypeId, Type>) -> Result<()> {
        // Apply current substitution to both sides
        let t1 = t1.substitute(subst);
        let t2 = t2.substitute(subst);

        match (&t1, &t2) {
            // Base types
            (Type::Int, Type::Int) => Ok(()),
            (Type::Bool, Type::Bool) => Ok(()),
            (Type::Text, Type::Text) => Ok(()),

            // Same abstract type
            (Type::Abstract(id1), Type::Abstract(id2)) if id1 == id2 => Ok(()),

            // Abstract type on RHS: solve it (SFORGET rule)
            (_, Type::Abstract(id)) => {
                // Map the abstract type to the concrete type
                // Check that the concrete type is small (predicativity)
                if !t1.is_small() {
                    // Allow matching abstract against abstract
                    if matches!(&t1, Type::Abstract(_)) {
                        subst.insert(*id, t1.clone());
                        return Ok(());
                    }
                    // Allow transparent wrapping a small type
                    if let Type::Transparent(inner) = &t1
                        && inner.is_small()
                    {
                        subst.insert(*id, t1.clone());
                        return Ok(());
                    }
                    return Err(err(format!(
                        "cannot match large type {t1} against abstract type (predicativity)"
                    )));
                }
                subst.insert(*id, t1.clone());
                Ok(())
            }

            // Transparent types
            (Type::Transparent(inner1), Type::Transparent(inner2)) => {
                self.subtype(inner1, inner2, subst)
            }
            // Transparent <: non-transparent: unwrap
            (Type::Transparent(inner), _) => self.subtype(inner, &t2, subst),

            // Record subtyping (width + depth)
            (Type::Record(fields1), Type::Record(fields2)) => {
                // Every field in t2 must exist in t1 with a subtype
                for (name2, ty2) in fields2 {
                    let ty1 = fields1
                        .iter()
                        .find(|(n, _)| n == name2)
                        .map(|(_, t)| t)
                        .ok_or_else(|| {
                            err(format!("field '{name2}' missing in record subtyping"))
                        })?;
                    self.subtype(ty1, ty2, subst)?;
                }
                Ok(())
            }

            // Function subtyping
            (
                Type::Fun {
                    param_ty: p1,
                    ret_ty: r1,
                    purity: pur1,
                    ..
                },
                Type::Fun {
                    param_ty: p2,
                    ret_ty: r2,
                    purity: pur2,
                    ..
                },
            ) => {
                // Purity: pure <: impure (applicative <: generative)
                if *pur1 == Purity::Impure && *pur2 == Purity::Pure {
                    return Err(err("impure function is not a subtype of pure function"));
                }
                // Contravariant in parameter
                self.subtype(p2, p1, subst)?;
                // Covariant in return
                self.subtype(r1, r2, subst)?;
                Ok(())
            }

            // Existential on LHS: open it
            (Type::Exists(_, inner), _) => self.subtype(inner, &t2, subst),
            // Existential on RHS: open it and solve
            (_, Type::Exists(_, inner)) => self.subtype(&t1, inner, subst),

            _ => Err(err(format!("type mismatch: {t1} is not a subtype of {t2}"))),
        }
    }

    /// Check structural type equality (modulo substitution).
    fn types_equal(&self, t1: &Type, t2: &Type) -> bool {
        match (t1, t2) {
            (Type::Int, Type::Int) => true,
            (Type::Bool, Type::Bool) => true,
            (Type::Text, Type::Text) => true,
            (Type::Abstract(id1), Type::Abstract(id2)) => id1 == id2,
            (Type::Transparent(a), Type::Transparent(b)) => self.types_equal(a, b),
            (Type::Transparent(a), b) | (b, Type::Transparent(a)) => self.types_equal(a, b),
            (Type::Record(f1), Type::Record(f2)) => {
                f1.len() == f2.len()
                    && f1
                        .iter()
                        .zip(f2.iter())
                        .all(|((n1, t1), (n2, t2))| n1 == n2 && self.types_equal(t1, t2))
            }
            (
                Type::Fun {
                    param_ty: p1,
                    ret_ty: r1,
                    purity: pur1,
                    ..
                },
                Type::Fun {
                    param_ty: p2,
                    ret_ty: r2,
                    purity: pur2,
                    ..
                },
            ) => pur1 == pur2 && self.types_equal(p1, p2) && self.types_equal(r1, r2),
            (Type::Exists(_, a), b) | (b, Type::Exists(_, a)) => self.types_equal(a, b),
            _ => false,
        }
    }
}
