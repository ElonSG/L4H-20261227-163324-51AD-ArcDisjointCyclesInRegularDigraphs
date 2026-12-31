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
    forbidden: &[[usize; N]; N],
) {
    let mut layers = vec![*arcs];
    for path_length in 2..=length.div_ceil(2) {
        let previous = layers.last().unwrap();
        let mut next = [[Formula::FALSE; N]; N];
        for u in 0..N {
            for v in 0..N {
                if u == v {
                    continue;
                }
                if path_length > forbidden[u][v] {
                    next[u][v] = formula.variable();
                }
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

fn generate<const N: usize>(degree: usize, count: usize, length: usize, early_count: usize, late_count: usize) -> io::Result<()> {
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
            let early_end = 2 * degree + 1 + early_count;
            let root_outgoing = degree < u && u <= 2 * degree;
            let late_start = N - late_count;
            let early_vertex = 2 * degree < u && u < early_end;
            let late_vertex = v >= late_start;
            if !(root_outgoing && v >= early_end ||
                length >= 5 && early_vertex && late_vertex) {
                arcs[u][v] = formula.variable();
            }
            let root_incoming = u <= degree;

            if !root_incoming || (N - late_count..N).contains(&v) || v <= degree {
                arcs[v][u] = formula.variable();
            }
            formula.clause([-arcs[u][v], -arcs[v][u]]);
        }
    }
    let early_start = 2 * degree + 1;
    let early_end = early_start + early_count;
    order_blocks(&mut formula, &arcs, &[2..degree + 1, early_end..N - late_count, N - late_count + 1..N]);
    if early_count > 0 {
        formula.clause([arcs[degree + 1][early_start]]);
        for v in early_start..early_end {
            formula.clause((degree + 1..early_start).map(|u| arcs[u][v]));
        }
        order_blocks(&mut formula, &arcs, &[degree + 2..early_start, early_start + 1..early_end]);
    }
    formula.clause([arcs[N - late_count][1]]);
    for v in N - late_count..N {
        formula.clause((1..=degree).map(|u| arcs[v][u]));
    }
    let crossing: Vec<_> = (1..=degree).flat_map(|a| (degree + 1..early_start).map(move |b| arcs[a][b])).collect();
    let crossing_limit = degree * early_count.saturating_sub(1);
    let bits = formula.prefix_counts(&crossing, crossing_limit + 1);
    formula.clause([-bits[crossing_limit + 1]]);
    for u in 1..N {
        let entry = if degree < u && u <= 2 * degree {
            1
        } else if early_start <= u && u < early_end {
            2
        } else {
            continue;
        };
        for v in 1..N {
            let exit = if v <= degree {
                1
            } else if N - late_count <= v {
                2
            } else {
                continue;
            };
            if entry + exit + 2 <= length {
                for middle in 1..N {
                    formula.clause([-arcs[u][middle], -arcs[middle][v]]);
                }
            }
        }
    }
    for (begin, end) in [(1, degree + 1), (degree + 1, early_start),
                         (early_start, early_end), (N - late_count, N)] {
        let mut entering = vec![];
        let mut leaving = vec![];
        for v in begin..end {
            for u in 0..N {
                if (begin..end).contains(&u) {
                    continue;
                }
                if arcs[v][u] != Formula::FALSE { leaving.push(arcs[v][u]); }
                if arcs[u][v] != Formula::FALSE { entering.push(arcs[u][v]); }
            }
        }
        let count = entering.len().min(leaving.len()) + 1;
        let incoming = formula.prefix_counts(&entering, count);
        let outgoing = formula.prefix_counts(&leaving, count);
        for k in 1..=count {
            formula.clause([-incoming[k], outgoing[k]]);
            formula.clause([-outgoing[k], incoming[k]]);
        }
    }
    let entering: Vec<_> = (1..N).flat_map(|u| {
        (N - late_count..N).map(move |v| (u, v))
    }).filter(|&(u, v)| u < N - late_count && u != v)
        .map(|(u, v)| arcs[u][v])
        .filter(|&lit| lit != Formula::FALSE)
        .collect();
    let leaving: Vec<_> = (N - late_count..N).flat_map(|u| {
        (0..N - late_count).map(move |v| (u, v))
    }).map(|(u, v)| arcs[u][v])
        .filter(|&lit| lit != Formula::FALSE)
        .collect();
    let max_cut = degree * late_count;
    let into = formula.prefix_counts(&entering, max_cut + 1);
    let out = formula.prefix_counts(&leaving, max_cut + 1);
    formula.clause([-into[max_cut + 1]]);
    formula.clause([-out[max_cut + 1]]);
    let mut forbidden = [[0; N]; N];
    for u in 1..N {
        let out_distance = if degree < u && u <= 2 * degree {
            1
        } else if early_start <= u && u < early_end {
            2
        } else {
            continue;
        };
        for v in 1..N {
            let into_distance = if v <= degree {
                1
            } else if N - late_count <= v {
                2
            } else {
                continue;
            };
            forbidden[u][v] = length.saturating_sub(out_distance + into_distance);
        }
    }
    absence_of_short_cycles(&mut formula, &arcs, length, &forbidden);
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
    let count_bits = formula.prefix_counts(&all, count);
    formula.clause([count_bits[count]]);
    formula.write(io::BufWriter::new(io::stdout().lock()))
}

fn main() -> io::Result<()> {
    let args: Vec<_> = env::args().skip(1).map(|n| n.parse::<usize>().unwrap()).collect();
    let [n, m, d, g, early_count, late_count] = args.try_into().unwrap();
    match n {
        16 => generate::<16>(d, m, g, early_count, late_count),
        17 => generate::<17>(d, m, g, early_count, late_count),
        18 => generate::<18>(d, m, g, early_count, late_count),
        19 => generate::<19>(d, m, g, early_count, late_count),
        20 => generate::<20>(d, m, g, early_count, late_count),
        21 => generate::<21>(d, m, g, early_count, late_count),
        22 => generate::<22>(d, m, g, early_count, late_count),
        _ => panic!("unsupported order"),
    }
}
