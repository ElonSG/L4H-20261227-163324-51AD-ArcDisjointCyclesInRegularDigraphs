mod cnf_base;

use cnf_base::{Formula, Literal};
use std::{env, io};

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

fn generate<const N: usize>(
    degree: usize,
    count: usize,
    length: usize,
    near: usize,
    use_common_counts: bool,
) -> io::Result<()> {
    assert!(2 * degree < N);
    let mut formula = Formula::new();
    let mut arcs = [[Formula::FALSE; N]; N];
    for u in 0..N {
        for v in u + 1..N {
            if u == 0 {
                if v <= degree {
                    arcs[v][0] = Formula::TRUE;
                } else if v <= 2 * degree {
                    arcs[0][v] = Formula::TRUE;
                }
                continue;
            }
            let second = degree + 1;
            let designated = (second + 1 <= v && v < second + 1 + near)
                || (2 * degree + 1 <= v && v < 2 * degree + 1 + degree - near);
            if u == second {
                arcs[u][v] = if designated {
                    Formula::TRUE
                } else {
                    Formula::FALSE
                };
                if !designated {
                    arcs[v][u] = formula.variable();
                }
            } else {
                arcs[u][v] = formula.variable();
                if v != second || u > degree {
                    arcs[v][u] = formula.variable();
                }
            }
            formula.clause([-arcs[u][v], -arcs[v][u]]);
        }
    }
    let second = degree + 1;
    let neutral = 2 * degree + 1;
    order_blocks(
        &mut formula,
        &arcs,
        &[
            1..second,
            second + 1..second + 1 + near,
            second + 1 + near..neutral,
            neutral..neutral + degree - near,
            neutral + degree - near..N,
        ],
    );
    absence_of_short_cycles(&mut formula, &arcs, length);
    assert!(N == 18 && count == 99 && degree == 6 && length == 3);
    let mut all = vec![Formula::TRUE; degree];
    let mut full_degree = vec![Formula::TRUE; N];
    for v in 1..N {
        let out: Vec<_> = arcs[v]
            .iter()
            .copied()
            .filter(|&lit| lit != Formula::FALSE)
            .collect();
        let into: Vec<_> = arcs
            .iter()
            .map(|row| row[v])
            .filter(|&lit| lit != Formula::FALSE)
            .collect();
        let out = formula.prefix_counts(&out, degree + 1);
        let into = formula.prefix_counts(&into, degree + 1);
        full_degree[v] = out[degree];
        formula.clause([-out[degree + 1]]);
        formula.clause([-into[degree + 1]]);
        for k in 1..=degree {
            all.push(out[k]);
            formula.clause([-out[k], into[k]]);
            formula.clause([-into[k], out[k]]);
        }
    }
    if use_common_counts {
        for u in 0..N {
            for v in u + 1..N {
                let possible_arc = (arcs[u][v], arcs[v][u]);
                if possible_arc.0 == Formula::FALSE && possible_arc.1 == Formula::FALSE {
                    continue;
                }
                let adjacent = formula.variable();
                formula.clause([-adjacent, possible_arc.0, possible_arc.1]);
                formula.clause([-possible_arc.0, adjacent]);
                formula.clause([-possible_arc.1, adjacent]);
                for incoming in [false, true] {
                    let mut common = Vec::new();
                    for w in 0..N {
                        let (a, b) = if incoming {
                            (arcs[w][u], arcs[w][v])
                        } else {
                            (arcs[u][w], arcs[v][w])
                        };
                        if a == Formula::FALSE || b == Formula::FALSE {
                            continue;
                        }
                        let both = formula.variable();
                        formula.clause([-both, a]);
                        formula.clause([-both, b]);
                        formula.clause([-a, -b, both]);
                        common.push(both);
                    }
                    let bits = formula.prefix_counts(&common, 5);
                    let guards = [-full_degree[u], -full_degree[v], -adjacent];
                    formula.clause(guards.into_iter().chain([bits[3]]));
                    formula.clause(guards.into_iter().chain([-bits[4], bits[5]]));
                }
            }
        }
    }
    let count_bits = formula.prefix_counts(&all, count);
    formula.clause([count_bits[count]]);
    formula.write(io::BufWriter::new(io::stdout().lock()))
}

fn main() -> io::Result<()> {
    let args: Vec<_> = env::args()
        .skip(1)
        .map(|n| n.parse::<usize>().unwrap())
        .collect();
    let [n, m, d, g, near, use_common_counts] = args.try_into().unwrap();
    assert!(use_common_counts <= 1);
    let use_common_counts = use_common_counts == 1;
    match n {
        16 => generate::<16>(d, m, g, near, use_common_counts),
        17 => generate::<17>(d, m, g, near, use_common_counts),
        18 => generate::<18>(d, m, g, near, use_common_counts),
        19 => generate::<19>(d, m, g, near, use_common_counts),
        20 => generate::<20>(d, m, g, near, use_common_counts),
        21 => generate::<21>(d, m, g, near, use_common_counts),
        22 => generate::<22>(d, m, g, near, use_common_counts),
        _ => panic!("unsupported order"),
    }
}
