mod cnf_base;

use cnf_base::{Formula, Literal};
use std::io;
use std::env;
const ORDER: usize = 15;
type Matrix = [[Literal; ORDER]; ORDER];

fn order_blocks(formula: &mut Formula, arcs: &Matrix, blocks: &[std::ops::Range<usize>]) {
    for block in blocks {
        for a in block.clone() {
            if a + 1 == block.end {
                break;
            }
            let b = a + 1;
            let mut p: [usize; ORDER] = std::array::from_fn(|i| i);
            p.swap(a,b);
            let mut equal_prefix = Formula::TRUE;
            'outer: for i in 0..ORDER {
                for j in 0..ORDER {
                    let left = arcs[i][j];
                    let right = arcs[p[i]][p[j]];
                    if left == right {
                        continue;
                    }
                    formula.clause([-equal_prefix, -left, right]);
                    if left == -right {
                        break 'outer;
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

fn main() -> io::Result<()> {
    let mut args = env::args().skip(1);
    let mode = args.next().unwrap();
    let girth_limit = match mode.as_str() {
        "three" => 3,
        "four" => 4,
        "five" => 5,
        "six" => 6,
        _ => panic!("expected four or five"),
    };
    let args: Vec<_> = args.map(|s| s.parse::<usize>().unwrap()).collect();
    let [d, threshold]: [usize;2] = args.try_into().unwrap();
    assert!((3..=7).contains(&d));
    let mut formula = Formula::new();
    let mut arcs = [[Formula::FALSE; ORDER]; ORDER];
    for a in 0..ORDER {
        for b in a+1..ORDER {
            if a == 0 {
                if b <= d {
                    arcs[b][a] = Formula::TRUE;
                } else if b <= 2*d {
                    arcs[a][b] = Formula::TRUE;
                }
                continue;
            }
            arcs[a][b] = formula.variable();
            arcs[b][a] = formula.variable();
            formula.clause([-arcs[a][b],-arcs[b][a]]);
        }
    }
    order_blocks(&mut formula,&arcs,&[1..d+1,d+1..2*d+1,2*d+1..ORDER]);
    for a in 0..ORDER {
        for b in a+1..ORDER {
            for c in a+1..ORDER {
                if c==b {
                    continue;
                }
                formula.clause([-arcs[a][b],-arcs[b][c],-arcs[c][a]]);
                if girth_limit < 4 { continue; }
                for e in a+1..ORDER {
                    if e != b && e != c {
                        formula.clause([-arcs[a][b],-arcs[b][c],-arcs[c][e],-arcs[e][a]]);
                    }
                }
            }
        }
    }
    if girth_limit >= 5 {
        for a in 0..ORDER {
            for b in a + 1..ORDER {
                for c in a + 1..ORDER {
                    if c == b {
                        continue;
                    }
                    for e in a + 1..ORDER {
                        if e == b || e == c {
                            continue;
                        }
                        for f in a + 1..ORDER {
                            if f != b && f != c && f != e {
                                formula.clause([-arcs[a][b], -arcs[b][c], -arcs[c][e], -arcs[e][f], -arcs[f][a]]);
                            }
                        }
                    }
                }
            }
        }
    }
    if girth_limit >= 6 {
        for a in 0..ORDER {
            for b in a + 1..ORDER {
                for c in a + 1..ORDER {
                    if c == b {
                        continue;
                    }
                    for e in a + 1..ORDER {
                        if e == b || e == c {
                            continue;
                        }
                        for f in a + 1..ORDER {
                            if f == b || f == c || f == e {
                                continue;
                            }
                            for g in a + 1..ORDER {
                                if g != b && g != c && g != e && g != f {
                                    formula.clause([-arcs[a][b], -arcs[b][c], -arcs[c][e], -arcs[e][f], -arcs[f][g], -arcs[g][a]]);
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    for v in 1..ORDER {
        let outgoing: Vec<_> = arcs[v].iter().copied().filter(|&l| l != Formula::FALSE).collect();
        let incoming: Vec<_> = arcs.iter().map(|row| row[v]).filter(|&l| l != Formula::FALSE).collect();
        let out = formula.prefix_counts(&outgoing, d + 1);
        let into = formula.prefix_counts(&incoming, d + 1);
        formula.clause([-out[d+1]]);
        formula.clause([-into[d+1]]);
        for k in 1..=d {
            formula.clause([-out[k], into[k]]);
            formula.clause([-into[k], out[k]]);
        }
    }
    let all: Vec<_> = arcs.into_iter().flatten().filter(|&l| l != Formula::FALSE).collect();
    let count = formula.prefix_counts(&all, threshold);
    formula.clause([count[threshold]]);
    formula.write(io::BufWriter::new(io::stdout().lock()))
}
