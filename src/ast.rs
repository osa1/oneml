use std::fmt;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Purity {
    Pure,
    Impure,
    Implicit,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Eq,
    Ne,
    Lt,
    Gt,
    Le,
    Ge,
    And,
    Or,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnOp {
    Neg,
    Not,
}

#[derive(Debug, Clone)]
pub enum Typ {
    Int,
    Bool,
    Text,
    TypeType,
    Path(Box<Expr>),
    Record(Vec<Decl>),
    Fun {
        param: String,
        param_ty: Box<Typ>,
        ret_ty: Box<Typ>,
        purity: Purity,
    },
    Singleton(Box<Expr>),
    Where {
        base: Box<Typ>,
        field: String,
        refinement: Box<Typ>,
    },
    /// Wildcard type `_` — to be inferred (must be small)
    Wildcard,
}

#[derive(Debug, Clone)]
pub enum Decl {
    Val { name: String, typ: Typ },
    Type { name: String, def: Option<Typ> },
    Include(Typ),
}

#[derive(Debug, Clone)]
pub enum Expr {
    Var(String),
    Int(i64),
    Bool(bool),
    Str(String),
    Record(Vec<Bind>),
    Proj(Box<Expr>, String),
    Fun {
        param: String,
        param_ty: Typ,
        body: Box<Expr>,
        purity: Purity,
    },
    App(Box<Expr>, Box<Expr>),
    If {
        cond: Box<Expr>,
        then_br: Box<Expr>,
        else_br: Box<Expr>,
        ann: Typ,
    },
    Let(Vec<Bind>, Box<Expr>),
    Type(Box<Typ>),
    Seal(Box<Expr>, Box<Typ>),
    Ascribe(Box<Expr>, Box<Typ>),
    BinOp(BinOp, Box<Expr>, Box<Expr>),
    UnOp(UnOp, Box<Expr>),
}

#[derive(Debug, Clone)]
pub enum Bind {
    Expr {
        name: String,
        ann: Option<Typ>,
        body: Expr,
    },
    Include(Expr),
}

#[derive(Debug, Clone)]
pub enum TopItem {
    Bind(Bind),
    Expr(Expr),
}

#[derive(Debug, Clone)]
pub struct Program {
    pub items: Vec<TopItem>,
}

// --- Display implementations ---

impl fmt::Display for Purity {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Purity::Pure => write!(f, "=>"),
            Purity::Impure => write!(f, "->"),
            Purity::Implicit => write!(f, "=>"),
        }
    }
}

impl fmt::Display for BinOp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            BinOp::Add => write!(f, "+"),
            BinOp::Sub => write!(f, "-"),
            BinOp::Mul => write!(f, "*"),
            BinOp::Div => write!(f, "/"),
            BinOp::Eq => write!(f, "=="),
            BinOp::Ne => write!(f, "!="),
            BinOp::Lt => write!(f, "<"),
            BinOp::Gt => write!(f, ">"),
            BinOp::Le => write!(f, "<="),
            BinOp::Ge => write!(f, ">="),
            BinOp::And => write!(f, "&&"),
            BinOp::Or => write!(f, "||"),
        }
    }
}

impl fmt::Display for UnOp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            UnOp::Neg => write!(f, "-"),
            UnOp::Not => write!(f, "!"),
        }
    }
}

impl Expr {
    fn is_atom(&self) -> bool {
        matches!(
            self,
            Expr::Var(_) | Expr::Int(_) | Expr::Bool(_) | Expr::Str(_) | Expr::Record(_)
        )
    }

    fn is_simple(&self) -> bool {
        self.is_atom() || matches!(self, Expr::Proj(_, _) | Expr::Type(_))
    }
}

impl fmt::Display for Expr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Expr::Var(name) => write!(f, "{name}"),
            Expr::Int(n) => write!(f, "{n}"),
            Expr::Bool(b) => write!(f, "{b}"),
            Expr::Str(s) => write!(f, "\"{s}\""),
            Expr::Record(binds) => {
                write!(f, "{{")?;
                for (i, b) in binds.iter().enumerate() {
                    if i > 0 {
                        write!(f, "; ")?;
                    }
                    write!(f, "{b}")?;
                }
                write!(f, "}}")
            }
            Expr::Proj(e, field) => {
                if e.is_atom() {
                    write!(f, "{e}.{field}")
                } else {
                    write!(f, "({e}).{field}")
                }
            }
            Expr::Fun {
                param,
                param_ty,
                body,
                purity,
            } => {
                write!(f, "fun ({param} : {param_ty}) {purity} {body}")
            }
            Expr::App(func, arg) => {
                if func.is_simple() || matches!(func.as_ref(), Expr::App(_, _)) {
                    write!(f, "{func}")?;
                } else {
                    write!(f, "({func})")?;
                }
                write!(f, " ")?;
                if arg.is_simple() {
                    write!(f, "{arg}")
                } else {
                    write!(f, "({arg})")
                }
            }
            Expr::If {
                cond,
                then_br,
                else_br,
                ann,
            } => {
                write!(f, "if {cond} then {then_br} else {else_br} : {ann}")
            }
            Expr::Let(binds, body) => {
                write!(f, "let ")?;
                for (i, b) in binds.iter().enumerate() {
                    if i > 0 {
                        write!(f, "; ")?;
                    }
                    write!(f, "{b}")?;
                }
                write!(f, " in {body}")
            }
            Expr::Type(t) => write!(f, "type {t}"),
            Expr::Seal(e, t) => {
                if e.is_simple() {
                    write!(f, "{e} :> {t}")
                } else {
                    write!(f, "({e}) :> {t}")
                }
            }
            Expr::Ascribe(e, t) => write!(f, "({e} : {t})"),
            Expr::BinOp(op, l, r) => {
                let needs_parens_l = matches!(l.as_ref(), Expr::BinOp(_, _, _));
                let needs_parens_r = matches!(r.as_ref(), Expr::BinOp(_, _, _));
                if needs_parens_l {
                    write!(f, "({l})")?;
                } else {
                    write!(f, "{l}")?;
                }
                write!(f, " {op} ")?;
                if needs_parens_r {
                    write!(f, "({r})")
                } else {
                    write!(f, "{r}")
                }
            }
            Expr::UnOp(op, e) => {
                if e.is_atom() {
                    write!(f, "{op}{e}")
                } else {
                    write!(f, "{op}({e})")
                }
            }
        }
    }
}

impl fmt::Display for Typ {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Typ::Int => write!(f, "int"),
            Typ::Bool => write!(f, "bool"),
            Typ::Text => write!(f, "text"),
            Typ::TypeType => write!(f, "type"),
            Typ::Path(e) => write!(f, "{e}"),
            Typ::Record(decls) => {
                write!(f, "{{")?;
                for (i, d) in decls.iter().enumerate() {
                    if i > 0 {
                        write!(f, "; ")?;
                    }
                    write!(f, "{d}")?;
                }
                write!(f, "}}")
            }
            Typ::Fun {
                param,
                param_ty,
                ret_ty,
                purity,
            } => {
                if *purity == Purity::Implicit {
                    write!(f, "'({param} : {param_ty}) => {ret_ty}")
                } else if param == "_" {
                    let needs_parens = matches!(param_ty.as_ref(), Typ::Fun { .. });
                    if needs_parens {
                        write!(f, "({param_ty}) {purity} {ret_ty}")
                    } else {
                        write!(f, "{param_ty} {purity} {ret_ty}")
                    }
                } else {
                    write!(f, "({param} : {param_ty}) {purity} {ret_ty}")
                }
            }
            Typ::Wildcard => write!(f, "_"),
            Typ::Singleton(e) => write!(f, "= {e}"),
            Typ::Where {
                base,
                field,
                refinement,
            } => {
                write!(f, "{base} where (type .{field} = {refinement})")
            }
        }
    }
}

impl fmt::Display for Decl {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Decl::Val { name, typ } => write!(f, "{name} : {typ}"),
            Decl::Type { name, def: None } => write!(f, "type {name}"),
            Decl::Type {
                name,
                def: Some(typ),
            } => write!(f, "type {name} = {typ}"),
            Decl::Include(t) => write!(f, "include {t}"),
        }
    }
}

impl fmt::Display for Bind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Bind::Expr {
                name,
                ann: None,
                body,
            } => write!(f, "{name} = {body}"),
            Bind::Expr {
                name,
                ann: Some(t),
                body,
            } => write!(f, "{name} : {t} = {body}"),
            Bind::Include(e) => write!(f, "include {e}"),
        }
    }
}

impl fmt::Display for TopItem {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TopItem::Bind(b) => write!(f, "let {b}"),
            TopItem::Expr(e) => write!(f, "{e}"),
        }
    }
}

impl fmt::Display for Program {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (i, item) in self.items.iter().enumerate() {
            if i > 0 {
                writeln!(f, ";")?;
            }
            write!(f, "{item}")?;
        }
        Ok(())
    }
}
