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

fn generate<const N: usize>(degree: usize, count: usize, length: usize, exact: bool) -> io::Result<()> {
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
            arcs[u][v] = formula.variable();
            arcs[v][u] = formula.variable();
            formula.clause([-arcs[u][v], -arcs[v][u]]);
        }
    }
    order_blocks(&mut formula, &arcs, &[1..degree + 1, degree + 1..2 * degree + 1, 2 * degree + 1..N]);
    absence_of_short_cycles(&mut formula, &arcs, length);
    let mut all = vec![Formula::TRUE; degree];
    for v in 1..N {
        let out: Vec<_> = arcs[v].iter().copied().filter(|&lit| lit != Formula::FALSE).collect();
        let into: Vec<_> = arcs.iter().map(|row| row[v]).filter(|&lit| lit != Formula::FALSE).collect();
        let out = formula.prefix_counts(&out, degree + 1);
        let into = formula.prefix_counts(&into, degree + 1);
        formula.clause([-out[degree + 1]]);
        formula.clause([-into[degree + 1]]);
        for k in 1..=degree {
            all.push(out[k]);
            formula.clause([-out[k], into[k]]);
            formula.clause([-into[k], out[k]]);
        }
    }
    let count_bits = formula.prefix_counts(&all, count + usize::from(exact));
    formula.clause([count_bits[count]]);
    if exact {
        formula.clause([-count_bits[count + 1]]);
    }
    formula.write(io::BufWriter::new(io::stdout().lock()))
}

fn main() -> io::Result<()> {
    let args: Vec<_> = env::args().skip(1).map(|n| n.parse::<usize>().unwrap()).collect();
    let [n, m, d, g, exact] = args.try_into().unwrap();
    assert!(exact <= 1);
    let exact = exact == 1;
    match n {
        16 => generate::<16>(d, m, g, exact),
        17 => generate::<17>(d, m, g, exact),
        18 => generate::<18>(d, m, g, exact),
        19 => generate::<19>(d, m, g, exact),
        20 => generate::<20>(d, m, g, exact),
        21 => generate::<21>(d, m, g, exact),
        22 => generate::<22>(d, m, g, exact),
        _ => panic!("unsupported order"),
    }
}
