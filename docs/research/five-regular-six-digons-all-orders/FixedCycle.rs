mod cnf_base;

use cnf_base::{Formula, Literal};
use std::{env, io};

fn variable<const N: usize>(
    formula: &mut Formula,
    arcs: &mut [[Literal; N]; N],
    a: usize,
    b: usize,
) {
    arcs[a][b] = formula.variable();
    arcs[b][a] = formula.variable();
    formula.clause([-arcs[a][b], -arcs[b][a]]);
}

fn exact_count(formula: &mut Formula, row: &[Literal], wanted: usize) {
    let count = formula.prefix_counts(row, wanted + 1);
    formula.clause([count[wanted]]);
    formula.clause([-count[wanted + 1]]);
}

fn path_layers<const N: usize>(formula: &mut Formula, arcs: &[[Literal; N]; N], cycle: usize) {
    let mut layers = vec![*arcs];
    for _ in 2..=cycle.div_ceil(2) {
        let previous = layers.last().unwrap();
        let mut next = [[Formula::FALSE; N]; N];
        for u in 0..N {
            for v in 0..N {
                if u == v {
                    continue;
                }
                next[u][v] = formula.variable();
                for w in 0..N {
                    if w == u || w == v {
                        continue;
                    }
                    formula.clause([-previous[u][w], -arcs[w][v], next[u][v]]);
                }
            }
        }
        layers.push(next);
    }
    for k in 3..cycle {
        let a = &layers[k / 2 - 1];
        let b = &layers[k.div_ceil(2) - 1];
        for u in 0..N {
            for v in 0..N {
                if u != v {
                    formula.clause([-a[u][v], -b[v][u]]);
                }
            }
        }
    }
}

fn lex_at_most(formula: &mut Formula, positions: impl IntoIterator<Item = (Literal, Literal)>) {
    let mut prefix = Formula::TRUE;
    for (a, b) in positions {
        if a == b {
            continue;
        }
        formula.clause([-prefix, -a, b]);
        if a == -b {
            break;
        }
        let next = formula.variable();
        formula.clause([-next, prefix]);
        formula.clause([-next, -a, b]);
        formula.clause([-next, a, -b]);
        formula.clause([-prefix, -a, -b, next]);
        formula.clause([-prefix, a, b, next]);
        prefix = next;
    }
}

fn enumerate_cycle<const N: usize>(
    girth: usize,
    m: usize,
    exterior_regular: bool,
) -> io::Result<()> {
    let mut formula = Formula::new();
    let mut arcs = [[Formula::FALSE; N]; N];
    for a in 0..girth {
        arcs[a][(a + 1) % girth] = Formula::TRUE;
    }
    for a in 0..N {
        for b in a.max(girth - 1) + 1..N {
            variable(&mut formula, &mut arcs, a, b);
        }
    }
    for u in girth..N - 1 {
        let v = u + 1;
        lex_at_most(
            &mut formula,
            (0..girth).flat_map(|i| [(arcs[i][u], arcs[i][v]), (arcs[u][i], arcs[v][i])]),
        );
    }
    path_layers(&mut formula, &arcs, girth);
    let mut all = Vec::new();
    for v in 0..N {
        let out: Vec<_> = arcs[v]
            .iter()
            .copied()
            .filter(|&x| x != Formula::FALSE)
            .collect();
        let into: Vec<_> = arcs
            .iter()
            .map(|row| row[v])
            .filter(|&x| x != Formula::FALSE)
            .collect();
        if exterior_regular && v >= girth {
            exact_count(&mut formula, &out, 5);
            exact_count(&mut formula, &into, 5);
            all.extend([Formula::TRUE; 5]);
        } else {
            let out = formula.prefix_counts(&out, 6);
            let into = formula.prefix_counts(&into, 6);
            formula.clause([-out[6]]);
            formula.clause([-into[6]]);
            for i in 1..=5 {
                formula.clause([-out[i], into[i]]);
                formula.clause([-into[i], out[i]]);
                all.push(out[i]);
            }
        }
    }
    let count = formula.prefix_counts(&all, m);
    formula.clause([count[m]]);
    formula.write(io::BufWriter::new(io::stdout().lock()))
}

fn main() -> io::Result<()> {
    let args: Vec<_> = env::args()
        .skip(1)
        .map(|s| s.parse::<usize>().unwrap())
        .collect();
    let [n, g, m, regular] = args.try_into().unwrap();
    match n {
        21 => enumerate_cycle::<21>(g, m, regular == 1),
        22 => enumerate_cycle::<22>(g, m, regular == 1),
        _ => panic!("unsupported order"),
    }
}
