#[path = "../order-thirteen-degree-six/cnf_base.rs"]
mod cnf_base;

use cnf_base::{Formula, Literal};
use std::env;
use std::io;
const N: usize = 14;

fn main() -> io::Result<()> {
    let mut formula = Formula::new();
    let mut absent: [[Literal; N]; N] = [[Formula::FALSE; N]; N];
    let mut arcs = [[Formula::FALSE; N]; N];
    for a in 0..N {
        for b in a + 1..N {
            let forward = formula.variable();
            let backward = formula.variable();
            let missing = formula.variable();
            arcs[a][b] = forward;
            arcs[b][a] = backward;
            absent[a][b] = missing;
            absent[b][a] = missing;
            formula.clause([forward, backward, missing]);
            formula.clause([-forward, -backward]);
            formula.clause([-forward, -missing]);
            formula.clause([-backward, -missing]);
        }
    }
    let pattern = env::args().nth(1).unwrap().parse::<u8>().unwrap();
    for a in 1..N {
        let relation = match a {
            1..=3 => absent[0][a],
            4..=8 => arcs[a][0],
            _ => arcs[0][a],
        };
        formula.clause([relation]);
    }
    for (i, (a, b)) in [(1, 2), (1, 3), (2, 3)].into_iter().enumerate() {
        formula.clause([if pattern & (1 << i) != 0 {
            absent[a][b]
        } else {
            -absent[a][b]
        }]);
    }
    normalize_stars(&mut formula, &arcs, &absent, pattern);
    for center in 0..N {
        let neighbors: Vec<_> = (0..N)
            .filter(|&point| arcs[center][point] != Formula::FALSE)
            .collect();
        let outgoing: Vec<_> = neighbors.iter().map(|&point| arcs[center][point]).collect();
        formula.exactly(&outgoing, 5);
        let incoming: Vec<_> = neighbors.iter().map(|&point| arcs[point][center]).collect();
        formula.exactly(&incoming, 5);
        let missing: Vec<_> = neighbors
            .iter()
            .map(|&point| absent[center][point])
            .collect();
        formula.exactly(&missing, 3);
        let in_side: Vec<_> = (0..neighbors.len()).map(|_| formula.variable()).collect();
        let out_side: Vec<_> = (0..neighbors.len()).map(|_| formula.variable()).collect();
        let selected: Vec<_> = in_side.iter().chain(&out_side).copied().collect();
        formula.exactly(&selected, 6);
        for (i, &from) in neighbors.iter().enumerate() {
            formula.clause([-in_side[i], arcs[from][center]]);
            formula.clause([-out_side[i], arcs[center][from]]);
            for (j, &to) in neighbors.iter().enumerate() {
                formula.clause([-in_side[i], -out_side[j], arcs[from][to]]);
            }
        }
    }
    formula.write(io::BufWriter::new(io::stdout().lock()))
}

fn lex_at_most(formula: &mut Formula, positions: impl IntoIterator<Item = (i32, i32)>) {
    let mut prefix_equal = Formula::TRUE;
    for (left, right) in positions {
        if left == right {
            continue;
        }
        formula.clause([-prefix_equal, -left, right]);
        if left == -right {
            return;
        }
        let equal = formula.variable();
        formula.clause([-equal, prefix_equal]);
        formula.clause([-equal, -left, right]);
        formula.clause([-equal, left, -right]);
        formula.clause([-prefix_equal, -left, -right, equal]);
        formula.clause([-prefix_equal, left, right, equal]);
        prefix_equal = equal;
    }
}

fn normalize_stars(
    formula: &mut Formula,
    arcs: &[[Literal; N]; N],
    absent: &[[Literal; N]; N],
    pattern: u8,
) {
    let edges: Vec<_> = (0..N)
        .flat_map(|a| (a + 1..N).map(move |b| (a, b)))
        .collect();
    let colors = |a: usize, b: usize| [arcs[a][b], arcs[b][a], absent[a][b]];
    let missing_mask = |a: usize, b: usize| {
        [(1, 2), (1, 3), (2, 3)]
            .iter()
            .position(|&(x, y)| (a, b) == (x, y) || (b, a) == (x, y))
            .is_some_and(|i| pattern & (1 << i) != 0)
    };
    let identity: [usize; N] = std::array::from_fn(|i| i);
    let constrain = |formula: &mut Formula, perm: [usize; N]| {
        if (1..=3)
            .all(|a| (a + 1..=3).all(|b| missing_mask(a, b) == missing_mask(perm[a], perm[b])))
        {
            lex_at_most(
                formula,
                edges
                    .iter()
                    .flat_map(|&(a, b)| colors(a, b).into_iter().zip(colors(perm[a], perm[b]))),
            );
        }
    };
    let shores = [1..4, 4..9, 9..14];
    let mut transpositions = Vec::new();
    for shore in shores {
        for a in shore.clone() {
            for b in a + 1..shore.end {
                let mut perm = identity;
                perm.swap(a, b);
                constrain(formula, perm);
                transpositions.push((a, b));
            }
        }
    }
    for (index, &(a, b)) in transpositions.iter().enumerate() {
        for &(c, d) in &transpositions[index + 1..] {
            if [a, b].contains(&c) || [a, b].contains(&d) {
                continue;
            }
            let mut perm = identity;
            perm.swap(a, b);
            perm.swap(c, d);
            constrain(formula, perm);
        }
    }
}
