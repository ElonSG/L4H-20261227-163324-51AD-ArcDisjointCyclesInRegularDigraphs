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


fn generate<const ORDER: usize>(degree: usize, threshold: usize, length: usize, widths: &[usize]) -> io::Result<()> {
    assert_eq!(widths.len(), length + 1);
    assert_eq!(widths.iter().sum::<usize>(), ORDER);
    assert_eq!(widths[0], 1);
    assert_eq!(widths[1], degree);
    assert!(widths[length] >= degree);
    let mut formula = Formula::new();
    let mut layers = [0; ORDER];
    let mut blocks = Vec::new();
    let mut start = 0;
    for (layer, &width) in widths.iter().enumerate() {
        let end = start + width;
        layers[start..end].fill(layer);
        if layer == length {
            blocks.push(start..ORDER - degree);
            blocks.push(ORDER - degree..ORDER);
        } else {
            blocks.push(start..end);
        }
        start = end;
    }
    let mut arcs = [[Formula::FALSE; ORDER]; ORDER];
    for u in 0..ORDER {
        for v in u + 1..ORDER {
            if u == 0 {
                if v <= degree {
                    arcs[u][v] = Formula::TRUE;
                }
                if v >= ORDER - degree {
                    arcs[v][u] = Formula::TRUE;
                }
                continue;
            }
            if layers[v] <= layers[u] + 1 {
                arcs[u][v] = formula.variable();
            }
            arcs[v][u] = formula.variable();
            formula.clause([-arcs[u][v], -arcs[v][u]]);
        }
    }
    order_blocks(&mut formula, &arcs, &blocks);
    for v in 1..ORDER {
        let layer = layers[v];
        if layer >= 2 && layer < length {
            formula.clause((0..ORDER).filter(|&u| layers[u] + 1 == layer).map(|u| arcs[u][v]));
        }
    }

    for layer in 1..length {
        let mut forward = Vec::new();
        for u in 0..ORDER {
            if layers[u] == layer {
                for v in 0..ORDER {
                    if layers[v] == layer + 1 {
                        forward.push(arcs[u][v]);
                    }
                }
            }
        }
        let totals = formula.prefix_counts(&forward, degree);
        formula.clause([totals[degree]]);
    }

    absence_of_short_cycles(&mut formula, &arcs, length);
    for boundary in 1..length {
        let mut entering = Vec::new();
        let mut leaving = Vec::new();
        for u in 0..ORDER {
            for v in 0..ORDER {
                if arcs[u][v] == Formula::FALSE {
                    continue;
                }
                if layers[u] <= boundary && boundary < layers[v] {
                    leaving.push(arcs[u][v]);
                } else if layers[v] <= boundary && boundary < layers[u] {
                    entering.push(arcs[u][v]);
                }
            }
        }
        let count = leaving.len().min(entering.len()) + 1;
        let enter_counts = formula.prefix_counts(&entering, count);
        let leave_counts = formula.prefix_counts(&leaving, count);
        for k in 1..=count {
            formula.clause([-enter_counts[k], leave_counts[k]]);
            formula.clause([-leave_counts[k], enter_counts[k]]);
        }
    }


    let mut deficits = Vec::new();
    for v in 1..ORDER {
        let out: Vec<_> = arcs[v].iter().copied().filter(|&lit| lit != Formula::FALSE).collect();
        let into: Vec<_> = arcs.iter().map(|row| row[v]).filter(|&lit| lit != Formula::FALSE).collect();
        let out = formula.prefix_counts(&out, degree + 1);
        let into = formula.prefix_counts(&into, degree + 1);
        formula.clause([-out[degree + 1]]);
        formula.clause([-into[degree + 1]]);
        for k in 1..=degree {
            deficits.push(-out[k]);
            formula.clause([-out[k], into[k]]);
            formula.clause([-into[k], out[k]]);
        }
    }
    let max_deficit = ORDER * degree - threshold;
    let deficit_counts = formula.prefix_counts(&deficits, max_deficit + 1);
    formula.clause([-deficit_counts[max_deficit + 1]]);
    formula.write(io::BufWriter::new(io::stdout().lock()))
}

fn main() -> io::Result<()> {
    let args: Vec<_> = env::args().skip(1).map(|n| n.parse::<usize>().unwrap()).collect();
    let [order, threshold, degree, length, widths @ ..] = args.as_slice() else {
        panic!("usage: distance-layers ORDER THRESHOLD MAX_DEGREE FORBIDDEN_LENGTH LAYER_WIDTHS...")
    };
    match order {
        28 => generate::<28>(*degree, *threshold, *length, widths),
        29 => generate::<29>(*degree, *threshold, *length, widths),
        30 => generate::<30>(*degree, *threshold, *length, widths),
        _ => panic!("unsupported order"),
    }
}
