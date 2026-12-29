// Adapted by the Shikaku developers from Paul Tristan Wagner's SMT-Rex.
// See README.md for the upstream revision and changes.

//! Which clauses will a proof checker number? In `p cnf 2 1` followed
//! by `-1 2 0`, the zero ends clause 1. Newlines can split a clause.
//! Preserve input order, including empty clauses and repeated literals.

use crate::Lit;
use alloc::{format, string::String, vec::Vec};

#[derive(Clone, Debug)]
pub struct Cnf {
    pub num_vars: usize,
    pub clauses: Vec<Vec<Lit>>,
}

/// Parse a single DIMACS problem. Check the declared dimensions before
/// passing a formula to the solver. Callers must enforce their own memory
/// limits on the input size and variable count.
pub fn parse(input: &str) -> Result<Cnf, String> {
    let mut num_vars = 0usize;
    let mut count = None;
    let mut clauses: Vec<Vec<Lit>> = Vec::new();
    let mut cur: Vec<Lit> = Vec::new();

    for line in input.lines() {
        let t = line.trim();
        if t.is_empty() || t.starts_with('c') {
            continue;
        }
        if t.starts_with('%') {
            break;
        }
        if t.starts_with('p') {
            let mut it = t.split_whitespace();
            if count.is_some() || it.next() != Some("p") || it.next() != Some("cnf") {
                return Err(format!("expected 'p cnf ...' header, got: {t}"));
            }
            num_vars = it
                .next()
                .ok_or("missing variable count in header")?
                .parse()
                .map_err(|_| "bad variable count in header")?;
            count = Some(
                it.next()
                    .ok_or("missing clause count")?
                    .parse::<usize>()
                    .map_err(|_| "bad clause count")?,
            );
            if it.next().is_some() || i32::try_from(num_vars).is_err() {
                return Err("invalid DIMACS header".into());
            }
            continue;
        }
        if count.is_none() {
            return Err("clause data before 'p cnf' header".into());
        }
        for tok in t.split_whitespace() {
            let n: i32 = tok
                .parse()
                .map_err(|_| format!("non-integer token: {tok}"))?;
            if n == 0 {
                clauses.push(core::mem::take(&mut cur));
            } else {
                // Both signs must fit. Narrowing a larger token could
                // alias another variable and change the SAT question.
                let v = usize::try_from(n.unsigned_abs()).map_err(|_| "variable too large")?;
                if v > num_vars {
                    return Err(format!("literal {n} outside the declared range"));
                }
                cur.push(Lit::from_dimacs(n));
            }
        }
    }
    if !cur.is_empty() {
        return Err("missing final zero".into());
    }
    if count.ok_or("missing 'p cnf' header")? != clauses.len() {
        return Err("wrong number of clauses".into());
    }
    Ok(Cnf { num_vars, clauses })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_comments_and_multiline() {
        let c = parse("c hi\nc yo\np cnf 3 2\n1 -3 0\n2\n3 -1 0\n").unwrap();
        assert_eq!(c.num_vars, 3);
        assert_eq!(c.clauses.len(), 2);
        assert_eq!(c.clauses[1].len(), 3);
    }

    #[test]
    fn missing_header_errors() {
        assert!(parse("1 2 0").is_err());
    }
}
