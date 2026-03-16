use std::collections::HashMap;
use std::fmt;

use crate::ast::Purity;

pub type TypeId = u32;

/// Semantic types for 1ML (Figure 6 of the paper, extended for full 1ML).
#[derive(Debug, Clone)]
pub enum Type {
    Int,
    Bool,
    Text,
    /// Record type: {l₁: Σ₁; ...; lₙ: Σₙ}
    Record(Vec<(String, Type)>),
    /// Function type: (param: T₁) →η T₂
    Fun {
        param: String,
        param_ty: Box<Type>,
        ret_ty: Box<Type>,
        purity: Purity,
    },
    /// Transparent/singleton type: [= τ] — the type is known to equal τ
    Transparent(Box<Type>),
    /// Abstract type variable: α
    Abstract(TypeId),
    /// Existentially quantified: ∃ᾱ.Σ
    Exists(Vec<TypeId>, Box<Type>),
    /// Inference variable: to be resolved via unification (small types only)
    InferVar(TypeId),
    /// Implicit (polymorphic) function: ∀α.{} →_A Σ
    /// Displayed as 'α => Σ
    Implicit(TypeId, Box<Type>),
}

impl Type {
    /// A type is small if it contains no existential quantifiers and
    /// all function types within it are impure. Abstract type variables
    /// (paths) are small — only the *quantifiers* make types large.
    pub fn is_small(&self) -> bool {
        match self {
            Type::Int | Type::Bool | Type::Text => true,
            Type::Abstract(_) => true,
            Type::InferVar(_) => true, // inference vars stand for small types
            Type::Transparent(t) => t.is_small(),
            Type::Record(fields) => fields.iter().all(|(_, t)| t.is_small()),
            Type::Fun {
                param_ty,
                ret_ty,
                purity,
                ..
            } => *purity == Purity::Impure && param_ty.is_small() && ret_ty.is_small(),
            Type::Exists(ids, inner) => ids.is_empty() && inner.is_small(),
            Type::Implicit(..) => false, // implicit functions are large
        }
    }

    pub fn substitute(&self, subst: &HashMap<TypeId, Type>) -> Type {
        if subst.is_empty() {
            return self.clone();
        }
        match self {
            Type::Int | Type::Bool | Type::Text => self.clone(),
            Type::Abstract(id) => subst.get(id).cloned().unwrap_or(Type::Abstract(*id)),
            Type::InferVar(id) => subst.get(id).cloned().unwrap_or(Type::InferVar(*id)),
            Type::Transparent(t) => Type::Transparent(Box::new(t.substitute(subst))),
            Type::Record(fields) => Type::Record(
                fields
                    .iter()
                    .map(|(n, t)| (n.clone(), t.substitute(subst)))
                    .collect(),
            ),
            Type::Fun {
                param,
                param_ty,
                ret_ty,
                purity,
            } => Type::Fun {
                param: param.clone(),
                param_ty: Box::new(param_ty.substitute(subst)),
                ret_ty: Box::new(ret_ty.substitute(subst)),
                purity: *purity,
            },
            Type::Exists(ids, body) => {
                let mut subst = subst.clone();
                for id in ids {
                    subst.remove(id);
                }
                Type::Exists(ids.clone(), Box::new(body.substitute(&subst)))
            }
            Type::Implicit(id, body) => {
                let mut subst = subst.clone();
                subst.remove(id);
                Type::Implicit(*id, Box::new(body.substitute(&subst)))
            }
        }
    }

    pub fn lookup_field(&self, name: &str) -> Option<&Type> {
        match self {
            Type::Record(fields) => fields.iter().find(|(n, _)| n == name).map(|(_, t)| t),
            _ => None,
        }
    }

    /// Collect abstract type IDs that are free in this type.
    pub fn free_abstracts(&self) -> Vec<TypeId> {
        let mut ids = Vec::new();
        self.collect_abstracts(&mut ids, &[]);
        ids
    }

    fn collect_abstracts(&self, ids: &mut Vec<TypeId>, bound: &[TypeId]) {
        match self {
            Type::Int | Type::Bool | Type::Text => {}
            Type::Abstract(id) => {
                if !bound.contains(id) && !ids.contains(id) {
                    ids.push(*id);
                }
            }
            Type::InferVar(_) => {} // inference vars are not abstract types
            Type::Transparent(t) => t.collect_abstracts(ids, bound),
            Type::Record(fields) => {
                for (_, t) in fields {
                    t.collect_abstracts(ids, bound);
                }
            }
            Type::Fun {
                param_ty, ret_ty, ..
            } => {
                param_ty.collect_abstracts(ids, bound);
                ret_ty.collect_abstracts(ids, bound);
            }
            Type::Exists(eids, body) => {
                let mut new_bound = bound.to_vec();
                new_bound.extend(eids);
                body.collect_abstracts(ids, &new_bound);
            }
            Type::Implicit(id, body) => {
                let mut new_bound = bound.to_vec();
                new_bound.push(*id);
                body.collect_abstracts(ids, &new_bound);
            }
        }
    }

    /// Collect inference variable IDs that are free in this type.
    pub fn free_infer_vars(&self) -> Vec<TypeId> {
        let mut ids = Vec::new();
        self.collect_infer_vars(&mut ids);
        ids
    }

    fn collect_infer_vars(&self, ids: &mut Vec<TypeId>) {
        match self {
            Type::Int | Type::Bool | Type::Text | Type::Abstract(_) => {}
            Type::InferVar(id) => {
                if !ids.contains(id) {
                    ids.push(*id);
                }
            }
            Type::Transparent(t) => t.collect_infer_vars(ids),
            Type::Record(fields) => {
                for (_, t) in fields {
                    t.collect_infer_vars(ids);
                }
            }
            Type::Fun {
                param_ty, ret_ty, ..
            } => {
                param_ty.collect_infer_vars(ids);
                ret_ty.collect_infer_vars(ids);
            }
            Type::Exists(_, body) => body.collect_infer_vars(ids),
            Type::Implicit(_, body) => body.collect_infer_vars(ids),
        }
    }

    /// Wrap in Exists if ids is non-empty.
    pub fn wrap_exists(ids: Vec<TypeId>, ty: Type) -> Type {
        if ids.is_empty() {
            ty
        } else {
            Type::Exists(ids, Box::new(ty))
        }
    }

    /// Unwrap an Exists, returning the bound IDs and inner type.
    pub fn open_exists(self) -> (Vec<TypeId>, Type) {
        match self {
            Type::Exists(ids, inner) => (ids, *inner),
            other => (vec![], other),
        }
    }

    /// Apply inference variable substitution (resolve inference vars).
    pub fn apply_infer(&self, subst: &HashMap<TypeId, Type>) -> Type {
        if subst.is_empty() {
            return self.clone();
        }
        match self {
            Type::Int | Type::Bool | Type::Text | Type::Abstract(_) => self.clone(),
            Type::InferVar(id) => {
                if let Some(resolved) = subst.get(id) {
                    // Recursively apply in case of chains
                    resolved.apply_infer(subst)
                } else {
                    self.clone()
                }
            }
            Type::Transparent(t) => Type::Transparent(Box::new(t.apply_infer(subst))),
            Type::Record(fields) => Type::Record(
                fields
                    .iter()
                    .map(|(n, t)| (n.clone(), t.apply_infer(subst)))
                    .collect(),
            ),
            Type::Fun {
                param,
                param_ty,
                ret_ty,
                purity,
            } => Type::Fun {
                param: param.clone(),
                param_ty: Box::new(param_ty.apply_infer(subst)),
                ret_ty: Box::new(ret_ty.apply_infer(subst)),
                purity: *purity,
            },
            Type::Exists(ids, body) => Type::Exists(ids.clone(), Box::new(body.apply_infer(subst))),
            Type::Implicit(id, body) => Type::Implicit(*id, Box::new(body.apply_infer(subst))),
        }
    }
}

// --- Display ---

impl Type {
    /// Build a map from bound TypeId → field name for nice display.
    fn type_id_names(bound: &[TypeId], body: &Type) -> HashMap<TypeId, String> {
        let mut names = HashMap::new();
        Self::collect_id_names(bound, body, &mut names);
        // For any bound ID without a name, generate one
        let mut counter = 0;
        for id in bound {
            if !names.contains_key(id) {
                loop {
                    let name = if counter == 0 {
                        "t".to_string()
                    } else {
                        format!("t{counter}")
                    };
                    counter += 1;
                    if !names.values().any(|v| v == &name) {
                        names.insert(*id, name);
                        break;
                    }
                }
            }
        }
        names
    }

    fn collect_id_names(bound: &[TypeId], body: &Type, names: &mut HashMap<TypeId, String>) {
        match body {
            Type::Record(fields) => {
                for (name, ty) in fields {
                    if let Type::Transparent(inner) = ty
                        && let Type::Abstract(id) = inner.as_ref()
                        && bound.contains(id)
                    {
                        names.insert(*id, name.clone());
                    }
                }
            }
            Type::Fun {
                param,
                param_ty,
                ret_ty,
                ..
            } => {
                if let Type::Transparent(inner) = param_ty.as_ref()
                    && let Type::Abstract(id) = inner.as_ref()
                    && bound.contains(id)
                {
                    names.insert(*id, param.clone());
                }
                Self::collect_id_names(bound, param_ty, names);
                Self::collect_id_names(bound, ret_ty, names);
            }
            _ => {}
        }
    }

    /// Generate implicit type param names: a, b, c, ...
    fn implicit_name(index: usize) -> String {
        let ch = (b'a' + (index % 26) as u8) as char;
        if index < 26 {
            format!("{ch}")
        } else {
            format!("{ch}{}", index / 26)
        }
    }

    fn fmt_with(&self, f: &mut fmt::Formatter<'_>, names: &HashMap<TypeId, String>) -> fmt::Result {
        match self {
            Type::Int => write!(f, "int"),
            Type::Bool => write!(f, "bool"),
            Type::Text => write!(f, "text"),
            Type::Abstract(id) => {
                if let Some(name) = names.get(id) {
                    write!(f, "{name}")
                } else {
                    write!(f, "?{id}")
                }
            }
            Type::InferVar(id) => {
                if let Some(name) = names.get(id) {
                    write!(f, "{name}")
                } else {
                    write!(f, "_{id}")
                }
            }
            Type::Transparent(t) => {
                write!(f, "(= ")?;
                t.fmt_with(f, names)?;
                write!(f, ")")
            }
            Type::Record(fields) => {
                write!(f, "{{")?;
                for (i, (name, ty)) in fields.iter().enumerate() {
                    if i > 0 {
                        write!(f, "; ")?;
                    }
                    if let Type::Transparent(inner) = ty {
                        if let Type::Abstract(id) = inner.as_ref()
                            && names.get(id).is_some_and(|n| n == name)
                        {
                            write!(f, "type {name}")?;
                            continue;
                        }
                        write!(f, "type {name} = ")?;
                        inner.fmt_with(f, names)?;
                    } else {
                        write!(f, "{name} : ")?;
                        ty.fmt_with(f, names)?;
                    }
                }
                write!(f, "}}")
            }
            Type::Fun {
                param,
                param_ty,
                ret_ty,
                purity,
            } => {
                let arrow = match purity {
                    Purity::Pure => "=>",
                    Purity::Impure => "->",
                    Purity::Implicit => "=>",
                };
                if param == "_" {
                    let needs_parens = matches!(param_ty.as_ref(), Type::Fun { .. });
                    if needs_parens {
                        write!(f, "(")?;
                        param_ty.fmt_with(f, names)?;
                        write!(f, ") {arrow} ")?;
                    } else {
                        param_ty.fmt_with(f, names)?;
                        write!(f, " {arrow} ")?;
                    }
                    ret_ty.fmt_with(f, names)
                } else {
                    write!(f, "({param} : ")?;
                    param_ty.fmt_with(f, names)?;
                    write!(f, ") {arrow} ")?;
                    ret_ty.fmt_with(f, names)
                }
            }
            Type::Exists(ids, body) => {
                let mut merged = names.clone();
                let new_names = Self::type_id_names(ids, body);
                merged.extend(new_names);
                body.fmt_with(f, &merged)
            }
            Type::Implicit(id, body) => {
                let mut merged = names.clone();
                // Generate a name for this implicit type param
                if !merged.contains_key(id) {
                    // Count existing implicit names to generate the next one
                    let idx = merged
                        .values()
                        .filter(|v| {
                            v.len() == 1 && v.as_bytes()[0] >= b'a' && v.as_bytes()[0] <= b'z'
                        })
                        .count();
                    merged.insert(*id, Self::implicit_name(idx));
                }
                let name = merged.get(id).unwrap().clone();
                write!(f, "'{name} => ")?;
                body.fmt_with(f, &merged)
            }
        }
    }
}

impl Type {
    /// Format with global name hints for abstract types.
    pub fn display_with_names(&self, global_names: &HashMap<TypeId, String>) -> String {
        struct WithNames<'a>(&'a Type, &'a HashMap<TypeId, String>);
        impl fmt::Display for WithNames<'_> {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                self.0.fmt_with(f, self.1)
            }
        }
        format!("{}", WithNames(self, global_names))
    }
}

impl fmt::Display for Type {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.fmt_with(f, &HashMap::new())
    }
}
