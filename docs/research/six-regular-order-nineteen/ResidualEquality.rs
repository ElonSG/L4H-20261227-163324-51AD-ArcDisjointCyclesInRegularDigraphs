mod cnf_base;

use cnf_base::{Formula, Literal};
use std::io;

fn order_blocks<const N: usize>(
    formula: &mut Formula,
    arcs: &[[Literal; N]; N],
    blocks: &[std::ops::Range<usize>],
) {
    for block in blocks {
        for a in block.clone().take(block.len().saturating_sub(1)) {
            let b = a + 1;
            let mut perm: [usize; N] = std::array::from_fn(|i| i);
            perm.swap(a, b);
            let mut equal_prefix = Formula::TRUE;
            'positions: for i in 0..N {
                for j in 0..N {
                    let left = arcs[i][j];
                    let right = arcs[perm[i]][perm[j]];
                    if left == right {
                        continue;
                    }
                    formula.clause([-equal_prefix, -left, right]);
                    if left == -right {
                        break 'positions;
                    }
                    let equal = formula.variable();
                    formula.clause([-equal, equal_prefix]);
                    formula.clause([-equal, -left, right]);
                    formula.clause([-equal, left, -right]);
                    formula.clause([-equal_prefix, -left, -right, equal]);
                    formula.clause([-equal_prefix, left, right, equal]);
                    equal_prefix = equal;
                }
            }
        }
    }
}

fn absence_of_short_cycles<const N: usize>(
    formula: &mut Formula,
    arcs: &[[Literal; N]; N],
    length: usize,
) {
    let mut layers = vec![*arcs];
    for _ in 2..=length.div_ceil(2) {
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
    for k in 3..=length {
        let left = &layers[k / 2 - 1];
        let right = &layers[k.div_ceil(2) - 1];
        for u in 0..N {
            for v in 0..N {
                if u != v {
                    formula.clause([-left[u][v], -right[v][u]]);
                }
            }
        }
    }
}

fn forbidden_short_cycles<const N: usize>(
    formula: &mut Formula,
    arcs: &[[Literal; N]; N],
    length: usize,
    first: usize,
) {
    let mut layers = vec![*arcs];
    for _ in 2..=length.div_ceil(2) {
        let previous = layers.last().unwrap();
        let mut next = [[Formula::FALSE; N]; N];
        for u in 0..N {
            for v in 0..N {
                if u == v {
                    continue;
                }
                next[u][v] = formula.variable();
                for w in 0..N {
                    if w != u && w != v {
                        formula.clause([-previous[u][w], -arcs[w][v], next[u][v]]);
                    }
                }
            }
        }
        layers.push(next);
    }
    for k in 3..=length {
        let left = &layers[k / 2 - 1];
        let right = &layers[k.div_ceil(2) - 1];
        for u in first..N {
            for v in 0..N {
                if u != v {
                    formula.clause([-left[u][v], -right[v][u]]);
                }
            }
        }
    }
}

fn main() -> io::Result<()> {
    const N: usize = 19;
    const C: usize = 7;
    let mut formula = Formula::new();
    let mut base = [[Formula::FALSE; N]; N];
    let mut union = [[Formula::FALSE; N]; N];
    for u in 0..N {
        for v in u + 1..N {
            if u < C && v < C && (u + 1 == v || (u == 0 && v == C - 1)) {
                if u + 1 == v {
                    union[u][v] = Formula::TRUE;
                } else {
                    union[v][u] = Formula::TRUE;
                }
            } else {
                base[u][v] = formula.variable();
                base[v][u] = formula.variable();
                union[u][v] = base[u][v];
                union[v][u] = base[v][u];
                formula.clause([-base[u][v], -base[v][u]]);
            }
        }
    }
    for v in 0..N {
        let incoming: Vec<_> = (0..N).map(|u| base[u][v]).collect();
        for neighborhood in [&base[v][..], &incoming[..]] {
            let counts = formula.prefix_counts(neighborhood, 3);
            formula.clause([counts[2]]);
            formula.clause([-counts[3]]);
        }
    }
    absence_of_short_cycles(&mut formula, &base, 9);
    absence_of_short_cycles(&mut formula, &union, 6);
    forbidden_short_cycles(&mut formula, &union, 7, C);
    order_blocks(&mut formula, &base, &[C..N]);
    formula.write(io::BufWriter::new(io::stdout().lock()))
}
