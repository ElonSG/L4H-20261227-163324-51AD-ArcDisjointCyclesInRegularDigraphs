mod cnf_base;

use cnf_base::{Formula, Literal};
use std::{env, io};

const N: usize = 14;
type Matrix = [[Literal; N]; N];

fn candidate(case: &str) -> (Vec<(usize, usize)>, [usize; N]) {
    let mut labels = [0; N];
    match case {
        "one" => {
            labels[2..6].fill(1);
            labels[6..10].fill(2);
            labels[10..14].fill(3);
            (vec![(0, 1)], labels)
        }
        "adjacent" => {
            labels[3..6].fill(1);
            labels[6..9].fill(2);
            labels[9..14].fill(3);
            (vec![(0, 1), (0, 2)], labels)
        }
        pair => {
            (labels[2], labels[3]) = match pair {
                "00" => (3, 3),
                "0i" => (3, 1),
                "ii" => (1, 1),
                "io" => (1, 2),
                _ => panic!("unknown case"),
            };
            let mut fixed = 4;
            for category in 1..=3 {
                let next = fixed + 4
                    - usize::from(labels[2] == category)
                    - usize::from(labels[3] == category);
                labels[fixed..next].fill(category);
                fixed = next;
            }
            assert_eq!(fixed, N);
            (vec![(0, 1), (2, 3)], labels)
        }
    }
}

fn lex_at_most(formula: &mut Formula, positions: impl IntoIterator<Item = (Literal, Literal)>) {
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

fn normalize(formula: &mut Formula, arcs: &Matrix, fixed: usize, labels: [usize; N]) {
    let edges: Vec<_> = (0..N)
        .flat_map(|a| (a + 1..N).map(move |b| (a, b)))
        .collect();
    let colors = |a: usize, b: usize| [arcs[a][b], arcs[b][a]];
    let identity: [usize; N] = std::array::from_fn(|i| i);
    let constrain = |formula: &mut Formula, perm: [usize; N]| {
        lex_at_most(
            formula,
            edges
                .iter()
                .flat_map(|&(a, b)| colors(a, b).into_iter().zip(colors(perm[a], perm[b]))),
        );
    };
    let mut swaps = Vec::new();
    for a in fixed..N {
        for b in a + 1..N {
            if labels[a] != labels[b] {
                continue;
            }
            swaps.push((a, b));
        }
    }
    for &(a, b) in &swaps {
        let mut perm = identity;
        perm.swap(a, b);
        constrain(formula, perm);
    }
    for (i, &(a, b)) in swaps.iter().enumerate() {
        for &(c, d) in &swaps[i + 1..] {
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

fn main() -> io::Result<()> {
    let case = env::args().nth(1).unwrap();
    let (digons, labels) = candidate(&case);
    let mut formula = Formula::new();
    let mut arcs = [[Formula::FALSE; N]; N];
    for a in 0..N {
        for b in a + 1..N {
            if digons.contains(&(a, b)) {
                arcs[a][b] = Formula::TRUE;
                arcs[b][a] = Formula::TRUE;
            } else {
                arcs[a][b] = formula.variable();
                arcs[b][a] = formula.variable();
                formula.clause([-arcs[a][b], -arcs[b][a]]);
            }
        }
    }
    for x in 1..N {
        match labels[x] {
            1 => formula.clause([arcs[x][0]]),
            2 => formula.clause([arcs[0][x]]),
            3 => {
                formula.clause([-arcs[x][0]]);
                formula.clause([-arcs[0][x]]);
            }
            _ => {}
        }
    }
    let fixed = match case.as_str() {
        "one" => 2,
        "adjacent" => 3,
        _ => 4,
    };
    normalize(&mut formula, &arcs, fixed, labels);
    for v in 0..N {
        let neighbors: Vec<_> = (0..N).filter(|&u| u != v).collect();
        let outgoing: Vec<_> = neighbors.iter().map(|&u| arcs[v][u]).collect();
        let incoming: Vec<_> = neighbors.iter().map(|&u| arcs[u][v]).collect();
        formula.exactly(&outgoing, 5);
        formula.exactly(&incoming, 5);
        let ins: Vec<_> = neighbors.iter().map(|_| formula.variable()).collect();
        let outs: Vec<_> = neighbors.iter().map(|_| formula.variable()).collect();
        formula.exactly(&ins.iter().chain(&outs).copied().collect::<Vec<_>>(), 6);
        for (i, &a) in neighbors.iter().enumerate() {
            formula.clause([-ins[i], arcs[a][v]]);
            formula.clause([-outs[i], arcs[v][a]]);
            for (j, &b) in neighbors.iter().enumerate() {
                if a != b {
                    formula.clause([-ins[i], -outs[j], arcs[a][b]]);
                }
            }
        }
    }
    formula.write(io::BufWriter::new(io::stdout().lock()))
}
