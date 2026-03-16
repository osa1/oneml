mod ast;
mod lexer;
mod parser;
mod typecheck;
mod types;

use std::io::{self, BufRead, Write};

fn run_source(src: &str, filename: &str) -> bool {
    let mut lex = lexer::Lexer::new(src);
    let tokens = match lex.tokenize() {
        Ok(t) => t,
        Err(e) => {
            eprintln!("{filename}: {e}");
            return false;
        }
    };

    let mut parser = parser::Parser::new(tokens);
    let program = match parser.parse_program() {
        Ok(p) => p,
        Err(e) => {
            eprintln!("{filename}: {e}");
            return false;
        }
    };

    let mut checker = typecheck::Checker::new();
    match checker.check_program(&program) {
        Ok(results) => {
            for (name, ty) in &results {
                let displayed = ty.display_with_names(&checker.type_names);
                if name == "_" {
                    println!("{displayed}");
                } else if !name.starts_with("_include_") {
                    println!("{name} : {displayed}");
                }
            }
            true
        }
        Err(e) => {
            eprintln!("{filename}: {e}");
            false
        }
    }
}

fn run_file(path: &str) {
    let src = match std::fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("error reading '{path}': {e}");
            std::process::exit(1);
        }
    };
    if !run_source(&src, path) {
        std::process::exit(1);
    }
}

fn run_repl() {
    let stdin = io::stdin();
    let mut stdout = io::stdout();

    println!("1ML REPL. Type :q to quit.");
    let mut checker = typecheck::Checker::new();
    let mut env = typecheck::Env::new_public();
    loop {
        print!("1ml> ");
        stdout.flush().unwrap();

        let mut line = String::new();
        if stdin.lock().read_line(&mut line).unwrap() == 0 {
            break;
        }
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        if line == ":q" || line == ":quit" {
            break;
        }

        let mut lex = lexer::Lexer::new(line);
        let tokens = match lex.tokenize() {
            Ok(t) => t,
            Err(e) => {
                eprintln!("<repl>: {e}");
                continue;
            }
        };

        let mut parser = parser::Parser::new(tokens);
        let program = match parser.parse_program() {
            Ok(p) => p,
            Err(e) => {
                eprintln!("<repl>: {e}");
                continue;
            }
        };

        match checker.check_program_with_env(&mut env, &program) {
            Ok(results) => {
                for (name, ty) in &results {
                    let displayed = ty.display_with_names(&checker.type_names);
                    if name == "_" {
                        println!("{displayed}");
                    } else if !name.starts_with("_include_") {
                        println!("{name} : {displayed}");
                    }
                }
            }
            Err(e) => {
                eprintln!("<repl>: {e}");
            }
        }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    match args.len() {
        1 => run_repl(),
        2 => run_file(&args[1]),
        _ => {
            eprintln!("Usage: oneml [file.1ml]");
            std::process::exit(1);
        }
    }
}
