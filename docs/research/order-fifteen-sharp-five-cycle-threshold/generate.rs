mod cnf_base;

use cnf_base::{Formula, Literal};
use std::io;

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

fn enumerate() -> io::Result<()> {
    const N: usize = 15;
    let girth = 6;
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
    let mut residual = arcs;
    for a in 0..girth {
        residual[a][(a + 1) % girth] = Formula::FALSE;
    }
    path_layers(&mut formula, &residual, girth + 1);
    forbid_additional_six(&mut formula, &arcs);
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
        let degree = if v < girth { 3 } else { 2 };
        exact_count(&mut formula, &out, degree);
        exact_count(&mut formula, &into, degree);
    }
    formula.write(io::BufWriter::new(io::stdout().lock()))
}

fn forbid_additional_six<const N: usize>(formula: &mut Formula, arcs: &[[Literal; N]; N]) {
    fn extend<const N: usize>(
        formula: &mut Formula,
        arcs: &[[Literal; N]; N],
        path: &mut Vec<usize>,
        unavailable: u16,
    ) {
        let root = path[0];
        let last = *path.last().unwrap();
        if path.len() == 6 {
            if arcs[last][root] == Formula::FALSE || path.iter().all(|&v| v < 6) {
                return;
            }
            let preceding = path.windows(2).map(|edge| -arcs[edge[0]][edge[1]]);
            formula.clause(preceding.chain([-arcs[last][root]]));
            return;
        }
        for next in root + 1..N {
            if unavailable & (1 << next) != 0 || arcs[last][next] == Formula::FALSE {
                continue;
            }
            path.push(next);
            extend(formula, arcs, path, unavailable | 1 << next);
            path.pop();
        }
    }
    for root in 0..N {
        extend(formula, arcs, &mut vec![root], 1 << root);
    }
}

fn main() -> io::Result<()> {
    enumerate()
}
