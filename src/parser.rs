use crate::ast::*;
use crate::lexer::{Spanned, Token};
use std::fmt;

pub struct Parser {
    tokens: Vec<Spanned>,
    pos: usize,
}

#[derive(Debug)]
pub struct ParseError {
    pub msg: String,
    pub line: usize,
    pub col: usize,
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}: parse error: {}", self.line, self.col, self.msg)
    }
}

type Result<T> = std::result::Result<T, ParseError>;

impl Parser {
    pub fn new(tokens: Vec<Spanned>) -> Self {
        Parser { tokens, pos: 0 }
    }

    // --- Token access ---

    fn peek(&self) -> &Token {
        &self.tokens[self.pos].token
    }

    fn peek_at(&self, offset: usize) -> &Token {
        let idx = self.pos + offset;
        if idx < self.tokens.len() {
            &self.tokens[idx].token
        } else {
            &Token::Eof
        }
    }

    fn span(&self) -> (usize, usize) {
        let s = &self.tokens[self.pos];
        (s.line, s.col)
    }

    fn advance(&mut self) -> &Token {
        let tok = &self.tokens[self.pos].token;
        if self.pos + 1 < self.tokens.len() {
            self.pos += 1;
        }
        tok
    }

    fn expect(&mut self, expected: &Token) -> Result<()> {
        if self.peek() == expected {
            self.advance();
            Ok(())
        } else {
            let (line, col) = self.span();
            Err(ParseError {
                msg: format!("expected '{expected}', got '{}'", self.peek()),
                line,
                col,
            })
        }
    }

    fn expect_ident(&mut self) -> Result<String> {
        match self.peek().clone() {
            Token::Ident(s) => {
                let s = s.clone();
                self.advance();
                Ok(s)
            }
            _ => {
                let (line, col) = self.span();
                Err(ParseError {
                    msg: format!("expected identifier, got '{}'", self.peek()),
                    line,
                    col,
                })
            }
        }
    }

    fn eat(&mut self, tok: &Token) -> bool {
        if self.peek() == tok {
            self.advance();
            true
        } else {
            false
        }
    }

    fn error(&self, msg: impl Into<String>) -> ParseError {
        let (line, col) = self.span();
        ParseError {
            msg: msg.into(),
            line,
            col,
        }
    }

    // --- Program ---

    pub fn parse_program(&mut self) -> Result<Program> {
        let mut items = Vec::new();
        while *self.peek() != Token::Eof {
            items.push(self.parse_top_item()?);
            self.eat(&Token::Semi); // optional trailing semicolon
        }
        Ok(Program { items })
    }

    fn parse_top_item(&mut self) -> Result<TopItem> {
        match self.peek() {
            Token::Let => {
                self.advance();
                Ok(TopItem::Bind(self.parse_let_bind()?))
            }
            Token::KwType => {
                // Disambiguate: `type ident ...` (type binding) vs `type <type>` (expression)
                if matches!(self.peek_at(1), Token::Ident(_)) {
                    self.advance();
                    Ok(TopItem::Bind(self.parse_type_bind()?))
                } else {
                    Ok(TopItem::Expr(self.parse_expr()?))
                }
            }
            _ => Ok(TopItem::Expr(self.parse_expr()?)),
        }
    }

    // --- Bindings ---

    /// Parse `ident params? (:type)? = expr` after `let`
    fn parse_let_bind(&mut self) -> Result<Bind> {
        let name = self.expect_ident()?;

        // Collect parameters: (x : T) ...
        let params = self.parse_params(Typ::Wildcard)?;

        // Optional return type annotation
        let ret_ann = if self.eat(&Token::Colon) {
            Some(self.parse_type()?)
        } else {
            None
        };

        // Optional sealing annotation
        let seal_ann = if self.eat(&Token::Seal) {
            Some(self.parse_type_no_arrow()?)
        } else {
            None
        };

        self.expect(&Token::Eq)?;
        let mut body = self.parse_expr()?;

        // Wrap body in fun for each parameter (right to left)
        for (pname, pty) in params.into_iter().rev() {
            body = Expr::Fun {
                param: pname,
                param_ty: pty,
                body: Box::new(body),
                purity: Purity::Pure,
            };
        }

        // Apply sealing if present
        if let Some(seal_ty) = seal_ann {
            body = Expr::Seal(Box::new(body), Box::new(seal_ty));
        }

        Ok(Bind::Expr {
            name,
            ann: ret_ann,
            body,
        })
    }

    /// Parse `ident params? = type` after `type` keyword at top level
    fn parse_type_bind(&mut self) -> Result<Bind> {
        let name = self.expect_ident()?;
        let params = self.parse_params(Typ::TypeType)?;
        self.expect(&Token::Eq)?;
        let typ_body = self.parse_type()?;

        // Build the expression: type T, wrapped in funs for params
        let mut body = Expr::Type(Box::new(typ_body));
        for (pname, pty) in params.into_iter().rev() {
            body = Expr::Fun {
                param: pname,
                param_ty: pty,
                body: Box::new(body),
                purity: Purity::Pure,
            };
        }

        Ok(Bind::Expr {
            name,
            ann: None,
            body,
        })
    }

    /// Parse zero or more parameters.
    /// Accepts `(ident : type)`, bare `ident`, or `'ident` (implicit type param).
    /// `bare_default` controls what bare idents default to:
    /// - `TypeType` in `type` bindings (bare param = type param)
    /// - `Wildcard` elsewhere (bare param = inferred)
    fn parse_params(&mut self, bare_default: Typ) -> Result<Vec<(String, Typ)>> {
        let mut params = Vec::new();
        loop {
            if *self.peek() == Token::LParen
                && matches!(self.peek_at(1), Token::Ident(_))
                && *self.peek_at(2) == Token::Colon
            {
                // (ident : type)
                self.expect(&Token::LParen)?;
                let name = self.expect_ident()?;
                self.expect(&Token::Colon)?;
                let ty = self.parse_type()?;
                self.expect(&Token::RParen)?;
                params.push((name, ty));
            } else if matches!(self.peek(), Token::Ident(_)) && self.bare_param_follows() {
                // bare ident — defaults to bare_default
                let name = self.expect_ident()?;
                params.push((name, bare_default.clone()));
            } else {
                break;
            }
        }
        Ok(params)
    }

    /// Check if a bare identifier should be treated as a parameter.
    /// It's a param if what follows is another param or `=` or `:` or `:>`.
    /// We look ahead to see if eventually there's a `=` with only idents and
    /// `(ident : type)` groups in between.
    fn bare_param_follows(&self) -> bool {
        // Scan ahead from current position to see if this ident is part of a param list
        // ending in `=`, `:`, or `:>`
        let mut i = 1; // skip the current ident
        loop {
            match self.peek_at(i) {
                Token::Eq | Token::Colon | Token::Seal | Token::FatArrow | Token::Arrow => {
                    return true;
                }
                Token::Ident(_) => i += 1,
                Token::LParen => {
                    // skip (ident : type) groups
                    let mut depth = 1;
                    i += 1;
                    while depth > 0 {
                        match self.peek_at(i) {
                            Token::LParen => depth += 1,
                            Token::RParen => depth -= 1,
                            Token::Eof => return false,
                            _ => {}
                        }
                        i += 1;
                    }
                }
                _ => return false,
            }
        }
    }

    /// Parse a binding inside a record `{ ... }`
    fn parse_record_bind(&mut self) -> Result<Bind> {
        if self.eat(&Token::Include) {
            let e = self.parse_expr()?;
            return Ok(Bind::Include(e));
        }

        if self.eat(&Token::KwType) {
            // type ident params? = type
            let name = self.expect_ident()?;
            let params = self.parse_params(Typ::TypeType)?;
            self.expect(&Token::Eq)?;
            let typ = self.parse_type()?;
            let mut body = Expr::Type(Box::new(typ));
            for (pname, pty) in params.into_iter().rev() {
                body = Expr::Fun {
                    param: pname,
                    param_ty: pty,
                    body: Box::new(body),
                    purity: Purity::Pure,
                };
            }
            return Ok(Bind::Expr {
                name,
                ann: None,
                body,
            });
        }

        let name = self.expect_ident()?;
        let params = self.parse_params(Typ::Wildcard)?;

        let ann = if self.eat(&Token::Colon) {
            Some(self.parse_type()?)
        } else {
            None
        };

        let seal_ann = if self.eat(&Token::Seal) {
            Some(self.parse_type_no_arrow()?)
        } else {
            None
        };

        self.expect(&Token::Eq)?;
        let mut body = self.parse_expr()?;

        for (pname, pty) in params.into_iter().rev() {
            body = Expr::Fun {
                param: pname,
                param_ty: pty,
                body: Box::new(body),
                purity: Purity::Pure,
            };
        }

        if let Some(seal_ty) = seal_ann {
            body = Expr::Seal(Box::new(body), Box::new(seal_ty));
        }

        Ok(Bind::Expr { name, ann, body })
    }

    // --- Types ---

    pub fn parse_type(&mut self) -> Result<Typ> {
        let t = self.parse_type_fun()?;
        // Handle `where` clauses
        self.parse_type_where(t)
    }

    /// Parse a type that doesn't consume top-level arrows.
    /// Used in contexts where `=>` / `->` belong to the enclosing expression.
    fn parse_type_no_arrow(&mut self) -> Result<Typ> {
        let t = self.parse_type_atom()?;
        self.parse_type_where(t)
    }

    fn parse_type_where(&mut self, mut base: Typ) -> Result<Typ> {
        while self.eat(&Token::Where) {
            self.expect(&Token::LParen)?;
            self.expect(&Token::KwType)?;
            self.expect(&Token::Dot)?;
            let field = self.expect_ident()?;
            self.expect(&Token::Eq)?;
            let refinement = self.parse_type()?;
            self.expect(&Token::RParen)?;
            base = Typ::Where {
                base: Box::new(base),
                field,
                refinement: Box::new(refinement),
            };
        }
        Ok(base)
    }

    fn parse_type_fun(&mut self) -> Result<Typ> {
        // Implicit function type: 'ident => T  or  '(ident : type) => T
        if *self.peek() == Token::Tick {
            return self.parse_implicit_fun_type();
        }

        // Try dependent function type: (ident : type) => type  or  (ident : type) -> type
        if *self.peek() == Token::LParen
            && matches!(self.peek_at(1), Token::Ident(_))
            && *self.peek_at(2) == Token::Colon
        {
            let save = self.pos;
            if let Ok(t) = self.try_parse_dep_fun_type() {
                return Ok(t);
            }
            self.pos = save;
        }

        let lhs = self.parse_type_atom()?;
        self.parse_type_arrow_rhs(lhs, "_".into())
    }

    /// Parse `'ident => T` or `'(ident : type) => T` as implicit function type.
    fn parse_implicit_fun_type(&mut self) -> Result<Typ> {
        self.expect(&Token::Tick)?;
        let (param, param_ty) = if self.eat(&Token::LParen) {
            // '(ident : type) => T
            let name = self.expect_ident()?;
            self.expect(&Token::Colon)?;
            let ty = self.parse_type()?;
            self.expect(&Token::RParen)?;
            (name, ty)
        } else {
            // 'ident => T — sugar for '(ident : type) => T
            let name = self.expect_ident()?;
            (name, Typ::TypeType)
        };
        self.expect(&Token::FatArrow)?;
        let ret = self.parse_type()?;
        Ok(Typ::Fun {
            param,
            param_ty: Box::new(param_ty),
            ret_ty: Box::new(ret),
            purity: Purity::Implicit,
        })
    }

    fn try_parse_dep_fun_type(&mut self) -> Result<Typ> {
        self.expect(&Token::LParen)?;
        let param = self.expect_ident()?;
        self.expect(&Token::Colon)?;
        let param_ty = self.parse_type()?;
        self.expect(&Token::RParen)?;

        // Must be followed by => or ->
        if *self.peek() != Token::FatArrow && *self.peek() != Token::Arrow {
            return Err(self.error("expected '=>' or '->' after parameter"));
        }

        self.parse_type_arrow_rhs(param_ty, param)
    }

    fn parse_type_arrow_rhs(&mut self, lhs: Typ, param: String) -> Result<Typ> {
        if self.eat(&Token::FatArrow) {
            let ret = self.parse_type()?;
            Ok(Typ::Fun {
                param,
                param_ty: Box::new(lhs),
                ret_ty: Box::new(ret),
                purity: Purity::Pure,
            })
        } else if self.eat(&Token::Arrow) {
            let ret = self.parse_type()?;
            Ok(Typ::Fun {
                param,
                param_ty: Box::new(lhs),
                ret_ty: Box::new(ret),
                purity: Purity::Impure,
            })
        } else {
            Ok(lhs)
        }
    }

    fn parse_type_atom(&mut self) -> Result<Typ> {
        match self.peek().clone() {
            Token::KwInt => {
                self.advance();
                Ok(Typ::Int)
            }
            Token::KwBool => {
                self.advance();
                Ok(Typ::Bool)
            }
            Token::KwText => {
                self.advance();
                Ok(Typ::Text)
            }
            Token::KwType => {
                self.advance();
                Ok(Typ::TypeType)
            }
            Token::Ident(ref s) if s == "_" => {
                self.advance();
                Ok(Typ::Wildcard)
            }
            Token::Ident(_) => {
                // Type path: ident.ident.ident...
                let mut expr = Expr::Var(self.expect_ident()?);
                while self.eat(&Token::Dot) {
                    let field = self.expect_ident()?;
                    expr = Expr::Proj(Box::new(expr), field);
                }
                Ok(Typ::Path(Box::new(expr)))
            }
            Token::LBrace => self.parse_record_type(),
            Token::LParen => {
                self.advance();
                let t = self.parse_type()?;
                self.expect(&Token::RParen)?;
                Ok(t)
            }
            Token::Eq => {
                self.advance();
                let e = self.parse_expr()?;
                Ok(Typ::Singleton(Box::new(e)))
            }
            _ => Err(self.error(format!("expected type, got '{}'", self.peek()))),
        }
    }

    fn parse_record_type(&mut self) -> Result<Typ> {
        self.expect(&Token::LBrace)?;
        let mut decls = Vec::new();
        while *self.peek() != Token::RBrace && *self.peek() != Token::Eof {
            decls.push(self.parse_decl()?);
            if !self.eat(&Token::Semi) && !self.eat(&Token::Comma) {
                break;
            }
        }
        self.expect(&Token::RBrace)?;
        Ok(Typ::Record(decls))
    }

    fn parse_decl(&mut self) -> Result<Decl> {
        if self.eat(&Token::Include) {
            let t = self.parse_type()?;
            return Ok(Decl::Include(t));
        }

        if self.eat(&Token::KwType) {
            let name = self.expect_ident()?;
            if self.eat(&Token::Eq) {
                let t = self.parse_type()?;
                Ok(Decl::Type { name, def: Some(t) })
            } else {
                Ok(Decl::Type { name, def: None })
            }
        } else {
            let name = self.expect_ident()?;
            // Collect implicit type params: f 'a 'b : T → f : '(a:type) => '(b:type) => T
            let mut implicit_params = Vec::new();
            while *self.peek() == Token::Tick && matches!(self.peek_at(1), Token::Ident(_)) {
                self.advance(); // consume '
                let pname = self.expect_ident()?;
                implicit_params.push(pname);
            }
            self.expect(&Token::Colon)?;
            let mut t = self.parse_type()?;
            // Wrap in implicit function types (right to left)
            for pname in implicit_params.into_iter().rev() {
                t = Typ::Fun {
                    param: pname,
                    param_ty: Box::new(Typ::TypeType),
                    ret_ty: Box::new(t),
                    purity: Purity::Implicit,
                };
            }
            Ok(Decl::Val { name, typ: t })
        }
    }

    // --- Expressions ---

    pub fn parse_expr(&mut self) -> Result<Expr> {
        match self.peek() {
            Token::Fun => self.parse_fun_expr(),
            Token::If => self.parse_if_expr(),
            Token::Let => self.parse_let_expr(),
            _ => self.parse_seal_expr(),
        }
    }

    fn parse_fun_expr(&mut self) -> Result<Expr> {
        self.expect(&Token::Fun)?;

        // Parse one or more parameters
        let params = self.parse_params(Typ::Wildcard)?;
        if params.is_empty() {
            return Err(self.error("expected at least one parameter after 'fun'"));
        }

        // Optional return type annotation with sealing
        let seal_ann = if self.eat(&Token::Seal) {
            Some(self.parse_type_no_arrow()?)
        } else {
            None
        };

        // Arrow determines purity
        let purity = if self.eat(&Token::FatArrow) {
            Purity::Pure
        } else if self.eat(&Token::Arrow) {
            Purity::Impure
        } else {
            return Err(self.error("expected '=>' or '->' after function parameters"));
        };

        let mut body = self.parse_expr()?;

        // Apply sealing to the body
        if let Some(seal_ty) = seal_ann {
            body = Expr::Seal(Box::new(body), Box::new(seal_ty));
        }

        // Build nested funs (all but the last parameter are pure)
        let mut result = body;
        let last_idx = params.len() - 1;
        for (i, (pname, pty)) in params.into_iter().enumerate().rev() {
            let p = if i == last_idx { purity } else { Purity::Pure };
            result = Expr::Fun {
                param: pname,
                param_ty: pty,
                body: Box::new(result),
                purity: p,
            };
        }

        Ok(result)
    }

    fn parse_if_expr(&mut self) -> Result<Expr> {
        self.expect(&Token::If)?;
        let cond = self.parse_expr()?;
        self.expect(&Token::Then)?;
        let then_br = self.parse_expr()?;
        self.expect(&Token::Else)?;
        let else_br = self.parse_seal_expr()?;
        // Type annotation is optional; defaults to wildcard (inferred)
        let ann = if self.eat(&Token::Colon) {
            self.parse_type()?
        } else {
            Typ::Wildcard
        };
        Ok(Expr::If {
            cond: Box::new(cond),
            then_br: Box::new(then_br),
            else_br: Box::new(else_br),
            ann,
        })
    }

    fn parse_let_expr(&mut self) -> Result<Expr> {
        self.expect(&Token::Let)?;
        let mut binds = Vec::new();
        loop {
            let bind = self.parse_let_or_type_bind()?;
            binds.push(bind);
            if !self.eat(&Token::Semi) {
                break;
            }
            // Check if next is `in` (trailing semicolon before `in`)
            if *self.peek() == Token::In {
                break;
            }
        }
        self.expect(&Token::In)?;
        let body = self.parse_expr()?;
        Ok(Expr::Let(binds, Box::new(body)))
    }

    /// Parse either a `let` binding or `type` binding inside a let-expression
    fn parse_let_or_type_bind(&mut self) -> Result<Bind> {
        if *self.peek() == Token::KwType && matches!(self.peek_at(1), Token::Ident(_)) {
            self.advance(); // consume `type`
            self.parse_type_bind()
        } else {
            self.parse_let_bind()
        }
    }

    fn parse_seal_expr(&mut self) -> Result<Expr> {
        let e = self.parse_or_expr()?;
        if self.eat(&Token::Seal) {
            let t = self.parse_type()?;
            Ok(Expr::Seal(Box::new(e), Box::new(t)))
        } else {
            Ok(e)
        }
    }

    fn parse_or_expr(&mut self) -> Result<Expr> {
        let mut left = self.parse_and_expr()?;
        while self.eat(&Token::OrOr) {
            let right = self.parse_and_expr()?;
            left = Expr::BinOp(BinOp::Or, Box::new(left), Box::new(right));
        }
        Ok(left)
    }

    fn parse_and_expr(&mut self) -> Result<Expr> {
        let mut left = self.parse_cmp_expr()?;
        while self.eat(&Token::AndAnd) {
            let right = self.parse_cmp_expr()?;
            left = Expr::BinOp(BinOp::And, Box::new(left), Box::new(right));
        }
        Ok(left)
    }

    fn parse_cmp_expr(&mut self) -> Result<Expr> {
        let left = self.parse_add_expr()?;
        let op = match self.peek() {
            Token::EqEq => BinOp::Eq,
            Token::Ne => BinOp::Ne,
            Token::Lt => BinOp::Lt,
            Token::Gt => BinOp::Gt,
            Token::Le => BinOp::Le,
            Token::Ge => BinOp::Ge,
            _ => return Ok(left),
        };
        self.advance();
        let right = self.parse_add_expr()?;
        Ok(Expr::BinOp(op, Box::new(left), Box::new(right)))
    }

    fn parse_add_expr(&mut self) -> Result<Expr> {
        let mut left = self.parse_mul_expr()?;
        loop {
            let op = match self.peek() {
                Token::Plus => BinOp::Add,
                Token::Minus => BinOp::Sub,
                _ => break,
            };
            self.advance();
            let right = self.parse_mul_expr()?;
            left = Expr::BinOp(op, Box::new(left), Box::new(right));
        }
        Ok(left)
    }

    fn parse_mul_expr(&mut self) -> Result<Expr> {
        let mut left = self.parse_unary_expr()?;
        loop {
            let op = match self.peek() {
                Token::Star => BinOp::Mul,
                Token::Slash => BinOp::Div,
                _ => break,
            };
            self.advance();
            let right = self.parse_unary_expr()?;
            left = Expr::BinOp(op, Box::new(left), Box::new(right));
        }
        Ok(left)
    }

    fn parse_unary_expr(&mut self) -> Result<Expr> {
        if self.eat(&Token::Minus) {
            let e = self.parse_unary_expr()?;
            return Ok(Expr::UnOp(UnOp::Neg, Box::new(e)));
        }
        if self.eat(&Token::Bang) {
            let e = self.parse_unary_expr()?;
            return Ok(Expr::UnOp(UnOp::Not, Box::new(e)));
        }
        self.parse_app_expr()
    }

    fn parse_app_expr(&mut self) -> Result<Expr> {
        let mut func = self.parse_proj_expr()?;
        while self.can_start_atom_expr() {
            let arg = self.parse_proj_expr()?;
            func = Expr::App(Box::new(func), Box::new(arg));
        }
        Ok(func)
    }

    fn parse_proj_expr(&mut self) -> Result<Expr> {
        let mut e = self.parse_atom_expr()?;
        while self.eat(&Token::Dot) {
            let field = self.expect_ident()?;
            e = Expr::Proj(Box::new(e), field);
        }
        Ok(e)
    }

    /// Check if the current token can start an atomic expression
    /// (used to determine when to stop parsing application arguments)
    fn can_start_atom_expr(&self) -> bool {
        match self.peek() {
            Token::Ident(_)
            | Token::IntLit(_)
            | Token::StrLit(_)
            | Token::True
            | Token::False
            | Token::LBrace
            | Token::LParen
            | Token::KwInt
            | Token::KwBool
            | Token::KwText => true,
            // `type` starts an atom expr unless it looks like a type binding (`type Ident =`)
            Token::KwType => {
                !(matches!(self.peek_at(1), Token::Ident(_)) && *self.peek_at(2) == Token::Eq)
            }
            _ => false,
        }
    }

    /// Check if the current token can start a type_atom
    fn can_start_type_atom(&self) -> bool {
        matches!(
            self.peek(),
            Token::KwInt
                | Token::KwBool
                | Token::KwText
                | Token::KwType
                | Token::Ident(_)
                | Token::LBrace
                | Token::LParen
                | Token::Eq
        )
    }

    fn parse_atom_expr(&mut self) -> Result<Expr> {
        match self.peek().clone() {
            Token::Ident(s) => {
                let s = s.clone();
                self.advance();
                Ok(Expr::Var(s))
            }
            Token::IntLit(n) => {
                self.advance();
                Ok(Expr::Int(n))
            }
            Token::StrLit(s) => {
                let s = s.clone();
                self.advance();
                Ok(Expr::Str(s))
            }
            Token::True => {
                self.advance();
                Ok(Expr::Bool(true))
            }
            Token::False => {
                self.advance();
                Ok(Expr::Bool(false))
            }
            Token::KwInt => {
                self.advance();
                Ok(Expr::Type(Box::new(Typ::Int)))
            }
            Token::KwBool => {
                self.advance();
                Ok(Expr::Type(Box::new(Typ::Bool)))
            }
            Token::KwText => {
                self.advance();
                Ok(Expr::Type(Box::new(Typ::Text)))
            }
            Token::KwType => {
                self.advance();
                if self.can_start_type_atom() {
                    let t = self.parse_type_atom()?;
                    Ok(Expr::Type(Box::new(t)))
                } else {
                    Ok(Expr::Type(Box::new(Typ::TypeType)))
                }
            }
            Token::LBrace => self.parse_record_expr(),
            Token::LParen => {
                self.advance();
                let e = self.parse_expr()?;
                // Check for ascription (e : T) or sealing (e :> T)
                if self.eat(&Token::Colon) {
                    let t = self.parse_type()?;
                    self.expect(&Token::RParen)?;
                    Ok(Expr::Ascribe(Box::new(e), Box::new(t)))
                } else if self.eat(&Token::Seal) {
                    let t = self.parse_type()?;
                    self.expect(&Token::RParen)?;
                    Ok(Expr::Seal(Box::new(e), Box::new(t)))
                } else {
                    self.expect(&Token::RParen)?;
                    Ok(e)
                }
            }
            _ => Err(self.error(format!("expected expression, got '{}'", self.peek()))),
        }
    }

    fn parse_record_expr(&mut self) -> Result<Expr> {
        self.expect(&Token::LBrace)?;
        let mut binds = Vec::new();
        while *self.peek() != Token::RBrace && *self.peek() != Token::Eof {
            binds.push(self.parse_record_bind()?);
            if !self.eat(&Token::Semi) && !self.eat(&Token::Comma) {
                break;
            }
        }
        self.expect(&Token::RBrace)?;
        Ok(Expr::Record(binds))
    }
}
