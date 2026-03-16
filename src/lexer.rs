use std::fmt;

#[derive(Debug, Clone, PartialEq)]
pub enum Token {
    // Literals
    IntLit(i64),
    StrLit(String),

    // Identifiers
    Ident(String),

    // Keywords
    Let,
    In,
    Fun,
    If,
    Then,
    Else,
    KwType,
    True,
    False,
    Include,
    Where,
    Rec,
    KwInt,
    KwBool,
    KwText,

    // Symbols
    Eq,       // =
    Colon,    // :
    Semi,     // ;
    Dot,      // .
    LParen,   // (
    RParen,   // )
    LBrace,   // {
    RBrace,   // }
    FatArrow, // =>
    Arrow,    // ->
    Seal,     // :>
    Plus,     // +
    Minus,    // -
    Star,     // *
    Slash,    // /
    Lt,       // <
    Gt,       // >
    EqEq,     // ==
    Ne,       // !=
    Le,       // <=
    Ge,       // >=
    AndAnd,   // &&
    OrOr,     // ||
    Bang,     // !
    Comma,    // ,
    Tick,     // '

    Eof,
}

impl fmt::Display for Token {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Token::IntLit(n) => write!(f, "{n}"),
            Token::StrLit(s) => write!(f, "\"{s}\""),
            Token::Ident(s) => write!(f, "{s}"),
            Token::Let => write!(f, "let"),
            Token::In => write!(f, "in"),
            Token::Fun => write!(f, "fun"),
            Token::If => write!(f, "if"),
            Token::Then => write!(f, "then"),
            Token::Else => write!(f, "else"),
            Token::KwType => write!(f, "type"),
            Token::True => write!(f, "true"),
            Token::False => write!(f, "false"),
            Token::Include => write!(f, "include"),
            Token::Where => write!(f, "where"),
            Token::Rec => write!(f, "rec"),
            Token::KwInt => write!(f, "int"),
            Token::KwBool => write!(f, "bool"),
            Token::KwText => write!(f, "text"),
            Token::Eq => write!(f, "="),
            Token::Colon => write!(f, ":"),
            Token::Semi => write!(f, ";"),
            Token::Dot => write!(f, "."),
            Token::LParen => write!(f, "("),
            Token::RParen => write!(f, ")"),
            Token::LBrace => write!(f, "{{"),
            Token::RBrace => write!(f, "}}"),
            Token::FatArrow => write!(f, "=>"),
            Token::Arrow => write!(f, "->"),
            Token::Seal => write!(f, ":>"),
            Token::Plus => write!(f, "+"),
            Token::Minus => write!(f, "-"),
            Token::Star => write!(f, "*"),
            Token::Slash => write!(f, "/"),
            Token::Lt => write!(f, "<"),
            Token::Gt => write!(f, ">"),
            Token::EqEq => write!(f, "=="),
            Token::Ne => write!(f, "!="),
            Token::Le => write!(f, "<="),
            Token::Ge => write!(f, ">="),
            Token::AndAnd => write!(f, "&&"),
            Token::OrOr => write!(f, "||"),
            Token::Bang => write!(f, "!"),
            Token::Comma => write!(f, ","),
            Token::Tick => write!(f, "'"),
            Token::Eof => write!(f, "<eof>"),
        }
    }
}

#[derive(Debug, Clone)]
pub struct Spanned {
    pub token: Token,
    #[allow(dead_code)]
    pub offset: usize,
    pub line: usize,
    pub col: usize,
}

pub struct Lexer {
    src: Vec<char>,
    pos: usize,
    line: usize,
    col: usize,
}

impl Lexer {
    pub fn new(src: &str) -> Self {
        Lexer {
            src: src.chars().collect(),
            pos: 0,
            line: 1,
            col: 1,
        }
    }

    pub fn tokenize(&mut self) -> Result<Vec<Spanned>, LexError> {
        let mut tokens = Vec::new();
        loop {
            let tok = self.next_token()?;
            let is_eof = tok.token == Token::Eof;
            tokens.push(tok);
            if is_eof {
                break;
            }
        }
        Ok(tokens)
    }

    fn peek(&self) -> Option<char> {
        self.src.get(self.pos).copied()
    }

    fn peek_at(&self, offset: usize) -> Option<char> {
        self.src.get(self.pos + offset).copied()
    }

    fn advance(&mut self) -> Option<char> {
        let ch = self.src.get(self.pos).copied()?;
        self.pos += 1;
        if ch == '\n' {
            self.line += 1;
            self.col = 1;
        } else {
            self.col += 1;
        }
        Some(ch)
    }

    fn skip_whitespace_and_comments(&mut self) {
        loop {
            // Skip whitespace
            while self.peek().is_some_and(|c| c.is_whitespace()) {
                self.advance();
            }
            // Skip line comments (-- or //)
            if self.peek() == Some('-') && self.peek_at(1) == Some('-') {
                while self.peek().is_some_and(|c| c != '\n') {
                    self.advance();
                }
                continue;
            }
            if self.peek() == Some('/') && self.peek_at(1) == Some('/') {
                while self.peek().is_some_and(|c| c != '\n') {
                    self.advance();
                }
                continue;
            }
            break;
        }
    }

    fn next_token(&mut self) -> Result<Spanned, LexError> {
        self.skip_whitespace_and_comments();

        let offset = self.pos;
        let line = self.line;
        let col = self.col;
        let span = |token| Spanned {
            token,
            offset,
            line,
            col,
        };

        let Some(ch) = self.peek() else {
            return Ok(span(Token::Eof));
        };

        // Integer literals
        if ch.is_ascii_digit() {
            return Ok(span(self.lex_number()));
        }

        // String literals
        if ch == '"' {
            return self.lex_string().map(span);
        }

        // Identifiers and keywords
        if ch.is_alphabetic() || ch == '_' {
            return Ok(span(self.lex_ident()));
        }

        // Multi-char symbols (check longest match first)
        if let Some(tok) = self.try_two_char() {
            return Ok(span(tok));
        }

        // Single-char symbols
        self.advance();
        let tok = match ch {
            '=' => Token::Eq,
            ':' => Token::Colon,
            ';' => Token::Semi,
            '.' => Token::Dot,
            '(' => Token::LParen,
            ')' => Token::RParen,
            '{' => Token::LBrace,
            '}' => Token::RBrace,
            '+' => Token::Plus,
            '-' => Token::Minus,
            '*' => Token::Star,
            '/' => Token::Slash,
            '<' => Token::Lt,
            '>' => Token::Gt,
            '!' => Token::Bang,
            ',' => Token::Comma,
            '\'' => Token::Tick,
            _ => {
                return Err(LexError {
                    msg: format!("unexpected character: '{ch}'"),
                    line,
                    col,
                });
            }
        };
        Ok(span(tok))
    }

    fn try_two_char(&mut self) -> Option<Token> {
        let c1 = self.peek()?;
        let c2 = self.peek_at(1)?;
        let tok = match (c1, c2) {
            ('=', '>') => Token::FatArrow,
            ('=', '=') => Token::EqEq,
            ('-', '>') => Token::Arrow,
            (':', '>') => Token::Seal,
            ('!', '=') => Token::Ne,
            ('<', '=') => Token::Le,
            ('>', '=') => Token::Ge,
            ('&', '&') => Token::AndAnd,
            ('|', '|') => Token::OrOr,
            _ => return None,
        };
        self.advance();
        self.advance();
        Some(tok)
    }

    fn lex_number(&mut self) -> Token {
        let mut n: i64 = 0;
        while let Some(ch) = self.peek() {
            if ch.is_ascii_digit() {
                n = n * 10 + (ch as i64 - '0' as i64);
                self.advance();
            } else {
                break;
            }
        }
        Token::IntLit(n)
    }

    fn lex_string(&mut self) -> Result<Token, LexError> {
        let line = self.line;
        let col = self.col;
        self.advance(); // skip opening "
        let mut s = String::new();
        loop {
            match self.advance() {
                None => {
                    return Err(LexError {
                        msg: "unterminated string literal".into(),
                        line,
                        col,
                    });
                }
                Some('"') => break,
                Some('\\') => match self.advance() {
                    Some('n') => s.push('\n'),
                    Some('t') => s.push('\t'),
                    Some('\\') => s.push('\\'),
                    Some('"') => s.push('"'),
                    Some(c) => {
                        return Err(LexError {
                            msg: format!("unknown escape: '\\{c}'"),
                            line: self.line,
                            col: self.col,
                        });
                    }
                    None => {
                        return Err(LexError {
                            msg: "unterminated string literal".into(),
                            line,
                            col,
                        });
                    }
                },
                Some(c) => s.push(c),
            }
        }
        Ok(Token::StrLit(s))
    }

    fn lex_ident(&mut self) -> Token {
        let mut s = String::new();
        while let Some(ch) = self.peek() {
            if ch.is_alphanumeric() || ch == '_' {
                s.push(ch);
                self.advance();
            } else {
                break;
            }
        }
        match s.as_str() {
            "let" => Token::Let,
            "in" => Token::In,
            "fun" => Token::Fun,
            "if" => Token::If,
            "then" => Token::Then,
            "else" => Token::Else,
            "type" => Token::KwType,
            "true" => Token::True,
            "false" => Token::False,
            "include" => Token::Include,
            "where" => Token::Where,
            "rec" => Token::Rec,
            "int" => Token::KwInt,
            "bool" => Token::KwBool,
            "text" => Token::KwText,
            _ => Token::Ident(s),
        }
    }
}

#[derive(Debug)]
pub struct LexError {
    pub msg: String,
    pub line: usize,
    pub col: usize,
}

impl fmt::Display for LexError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}: lex error: {}", self.line, self.col, self.msg)
    }
}
