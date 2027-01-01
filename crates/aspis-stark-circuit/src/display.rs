//! Printing expressions with the circuit's column and public-input names.

use crate::circuit::Circuit;
use crate::expr::{Equation, Expr, Node, Selector};

fn prec(e: &Expr) -> u8 {
    match &*e.0 {
        Node::Add(..) | Node::Sub(..) => 1,
        Node::Mul(..) => 2,
        Node::Neg(..) => 3,
        _ => 4,
    }
}

/// Printed names stop after this many bytes, so that printing an
/// expression with heavy sharing never walks the whole unfolded tree.
const MAX_LEN: usize = 200;

fn go(c: &Circuit, e: &Expr, out: &mut String) {
    if out.len() > MAX_LEN {
        return;
    }
    let wrap = |c: &Circuit, x: &Expr, min: u8, out: &mut String| {
        if prec(x) < min {
            out.push('(');
            go(c, x, out);
            out.push(')');
        } else {
            go(c, x, out);
        }
    };
    match &*e.0 {
        Node::Const(k) => out.push_str(&k.to_string()),
        Node::Cell { col, next } => {
            out.push_str(&c.columns[*col as usize]);
            if *next {
                out.push_str(".next");
            }
        }
        Node::Public(p) => out.push_str(&c.publics[*p as usize]),
        Node::Sel(s) => out.push_str(&match s {
            Selector::First => "first_row".to_string(),
            Selector::Last => "last_row".to_string(),
            Selector::Transition => "transition".to_string(),
            Selector::Row(r) => format!("row({r})"),
            Selector::Periodic { log_period, residue } => format!("periodic({}, {residue})", 1u32 << log_period),
        }),
        Node::Add(a, b) => {
            wrap(c, a, 1, out);
            out.push_str(" + ");
            wrap(c, b, 2, out);
        }
        Node::Sub(a, b) => {
            wrap(c, a, 1, out);
            out.push_str(" - ");
            wrap(c, b, 2, out);
        }
        Node::Mul(a, b) => {
            wrap(c, a, 2, out);
            out.push_str(" * ");
            wrap(c, b, 3, out);
        }
        Node::Neg(a) => {
            out.push('-');
            wrap(c, a, 3, out);
        }
    }
}

/// `e` printed with the circuit's names.
pub fn expr(c: &Circuit, e: &Expr) -> String {
    let mut s = String::new();
    go(c, e, &mut s);
    if s.len() > MAX_LEN {
        let mut k = MAX_LEN;
        while !s.is_char_boundary(k) {
            k -= 1;
        }
        s.truncate(k);
        s.push_str(" ...");
    }
    s
}

/// `lhs = rhs` printed with the circuit's names.
pub fn equation(c: &Circuit, eq: &Equation) -> String {
    format!("{} = {}", expr(c, &eq.lhs), expr(c, &eq.rhs))
}
