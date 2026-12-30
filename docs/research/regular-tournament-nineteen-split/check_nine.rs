const VERTICES: usize = 19;
const DEGREE: usize = 9;
const CENTER: usize = VERTICES - 1;
const OUTSIDE: usize = 10;
type Digraph = [[bool; VERTICES]; VERTICES];

fn add(graph: &mut Digraph, from: usize, to: usize) {
    assert!(from != to && !graph[from][to] && !graph[to][from]);
    graph[from][to] = true;
}

fn finish_orientation(
    graph: &mut Digraph,
    pairs: &[(usize, usize)],
    degree: &mut [usize; VERTICES],
) -> bool {
    let Some((&(a, b), rest)) = pairs.split_first() else {
        return degree.iter().all(|&d| d == DEGREE);
    };
    for (from, to) in [(a, b), (b, a)] {
        if degree[from] < DEGREE {
            graph[from][to] = true;
            degree[from] += 1;
            if finish_orientation(graph, rest, degree) {
                return true;
            }
            degree[from] -= 1;
            graph[from][to] = false;
        }
    }
    false
}

fn orient_cyclic_shore(graph: &mut Digraph, start: usize, size: usize) {
    for a in start..start + size {
        for b in a + 1..start + size {
            let step = b - a;
            let forward = 2 * step < size || (2 * step == size && a % 2 == 0);
            let (from, to) = if forward { (a, b) } else { (b, a) };
            add(graph, from, to);
        }
    }
}

#[derive(Clone, Copy)]
enum Shape {
    ThreeSeven,
    FourSix { row_precedes_center: bool },
    FiveFive { internal_source: bool },
}

impl Shape {
    fn incoming(self) -> usize {
        match self {
            Self::ThreeSeven => 3,
            Self::FourSix { .. } => 4,
            Self::FiveFive { .. } => 5,
        }
    }
}

fn build(shape: Shape) -> Digraph {
    let mut graph = [[false; VERTICES]; VERTICES];
    let s = shape.incoming();
    match shape {
        Shape::FourSix { .. } => {
            for (a, b) in [(0, 1), (1, 2), (2, 0), (0, 3), (1, 3), (3, 2)] {
                add(&mut graph, a, b);
            }
        }
        _ => orient_cyclic_shore(&mut graph, 0, s),
    }
    match shape {
        Shape::FiveFive {
            internal_source: true,
        } => {
            for b in 6..10 {
                add(&mut graph, 5, b);
            }
            for (a, b) in [(6, 7), (7, 8), (8, 9), (9, 6), (6, 8), (7, 9)] {
                add(&mut graph, a, b);
            }
        }
        _ => orient_cyclic_shore(&mut graph, s, OUTSIDE - s),
    }
    for a in 0..s {
        add(&mut graph, a, CENTER);
        for b in s..OUTSIDE {
            add(&mut graph, a, b);
        }
        for b in OUTSIDE..CENTER {
            let points_outside = match shape {
                Shape::ThreeSeven => false,
                Shape::FourSix {
                    row_precedes_center,
                } => {
                    (a == 2 && b == OUTSIDE)
                        || (a == 3 && b == OUTSIDE + usize::from(!row_precedes_center))
                }
                Shape::FiveFive { .. } => b == OUTSIDE + a,
            };
            let (from, to) = if points_outside { (a, b) } else { (b, a) };
            add(&mut graph, from, to);
        }
    }
    for t in s..OUTSIDE {
        add(&mut graph, CENTER, t);
        let internal = graph[t][s..OUTSIDE].iter().filter(|&&arc| arc).count();
        let needed = internal + (CENTER - OUTSIDE) - DEGREE;
        let slot = t - s;
        for a in OUTSIDE..CENTER {
            let points_to_t = match shape {
                Shape::FourSix { .. } => a == OUTSIDE || (needed == 2 && a == OUTSIDE + 1 + slot),
                _ => (0..needed).any(|i| a == OUTSIDE + (slot + i) % (CENTER - OUTSIDE)),
            };
            let (from, to) = if points_to_t { (a, t) } else { (t, a) };
            add(&mut graph, from, to);
        }
    }
    let shift = usize::from(matches!(
        shape,
        Shape::FourSix {
            row_precedes_center: false
        }
    ));
    let first = OUTSIDE + shift;
    for a in OUTSIDE..CENTER {
        let (from, to) = if (first..first + DEGREE - s).contains(&a) {
            (a, CENTER)
        } else {
            (CENTER, a)
        };
        add(&mut graph, from, to);
    }
    let mut degree = std::array::from_fn(|a| graph[a].iter().filter(|&&arc| arc).count());
    let pairs = (OUTSIDE..CENTER)
        .flat_map(|a| (a + 1..CENTER).map(move |b| (a, b)))
        .collect::<Vec<_>>();
    assert!(finish_orientation(&mut graph, &pairs, &mut degree));
    assert!((0..VERTICES).all(|a| (a + 1..VERTICES).all(|b| graph[a][b] ^ graph[b][a])));
    check_degrees(&graph, None);
    graph
}

fn check_degrees(graph: &Digraph, removed: Option<usize>) {
    for a in 0..VERTICES {
        let expected = if Some(a) == removed { 0 } else { DEGREE };
        assert_eq!((0..VERTICES).filter(|&b| graph[a][b]).count(), expected);
        assert_eq!((0..VERTICES).filter(|&b| graph[b][a]).count(), expected);
        assert!(!graph[a][a]);
    }
}

fn finish_matching(
    graph: &Digraph,
    sources: &[usize],
    targets: &[usize],
    pairs: &mut Vec<(usize, usize)>,
) -> bool {
    let Some((&from, rest)) = sources.split_first() else {
        return true;
    };
    for &to in targets {
        if !graph[from][to] && !pairs.iter().any(|&(_, prior)| prior == to) {
            pairs.push((from, to));
            if finish_matching(graph, rest, targets, pairs) {
                return true;
            }
            pairs.pop();
        }
    }
    false
}

fn check_split(graph: &Digraph, x: usize, pairs: &[(usize, usize)]) {
    let mut reduced = *graph;
    for a in 0..VERTICES {
        reduced[a][x] = false;
        reduced[x][a] = false;
    }
    let mut used = [[false; VERTICES]; VERTICES];
    for &(a, b) in pairs {
        assert!(!graph[a][b] && graph[a][x] && graph[x][b]);
        assert!(!used[a][x] && !used[x][b]);
        used[a][x] = true;
        used[x][b] = true;
        reduced[a][b] = true;
    }
    assert_eq!(pairs.len(), DEGREE);
    assert_eq!(
        used.iter().flatten().filter(|&&arc| arc).count(),
        2 * DEGREE
    );
    check_degrees(&reduced, Some(x));
}

fn check_example(shape: Shape) {
    let graph = build(shape);
    let s = shape.incoming();
    let target_shore = (s..OUTSIDE).collect::<Vec<_>>();
    let allowed = (0..VERTICES)
        .filter(|&b| graph[CENTER][b] && (0..s).any(|a| !graph[a][b]))
        .collect::<Vec<_>>();
    assert!(allowed.len() < s);
    assert!((0..s).all(|a| graph[a][CENTER] && target_shore.iter().all(|&b| graph[a][b])));
    assert!(target_shore.iter().all(|&b| graph[CENTER][b]));
    println!(
        "Hall failure at {CENTER} with shores ({s}, {}) and allowed targets {allowed:?}",
        OUTSIDE - s
    );
    let x = 0;
    let sources = (0..VERTICES).filter(|&a| graph[a][x]).collect::<Vec<_>>();
    let targets = (0..VERTICES).filter(|&b| graph[x][b]).collect::<Vec<_>>();
    let mut pairs = Vec::new();
    match shape {
        Shape::ThreeSeven => {
            let w = (OUTSIDE..CENTER).find(|&a| graph[CENTER][a]).unwrap();
            pairs.extend([(2, 1), (w, CENTER)]);
        }
        Shape::FourSix {
            row_precedes_center,
        } => {
            let row = OUTSIDE;
            assert!(target_shore.iter().all(|&b| graph[row][b]));
            let a = (OUTSIDE..CENTER).find(|&a| graph[3][a]).unwrap();
            let w = if row_precedes_center {
                assert_eq!(a, row);
                (OUTSIDE..CENTER).find(|&w| graph[CENTER][w]).unwrap()
            } else {
                assert_ne!(a, row);
                row
            };
            assert_eq!(graph[row][CENTER], row_precedes_center);
            pairs.extend([(2, 1), (a, 3), (w, CENTER)]);
            println!("full forbidden row {row}, source for k {a}, source for v {w}");
        }
        Shape::FiveFive { internal_source } => {
            let inside_out = (0..s).filter(|&b| graph[x][b]).count();
            assert_eq!(inside_out, 2);
            let cap = target_shore
                .iter()
                .map(|&b| (OUTSIDE..CENTER).filter(|&a| graph[a][b]).count())
                .collect::<Vec<_>>();
            assert_eq!(cap.iter().sum::<usize>(), 5);
            assert_eq!(
                cap.iter().copied().max(),
                Some(if internal_source { 3 } else { 1 })
            );
            if internal_source {
                let internal_in = target_shore
                    .iter()
                    .map(|&b| target_shore.iter().filter(|&&a| graph[a][b]).count())
                    .collect::<Vec<_>>();
                assert_eq!(internal_in, vec![0, 2, 2, 3, 3]);
                println!("T internal indegrees {internal_in:?}");
            }
            println!("T external indegrees {cap:?}");
        }
    }
    let remaining = sources
        .iter()
        .copied()
        .filter(|&a| !pairs.iter().any(|&(used, _)| used == a))
        .collect::<Vec<_>>();
    assert!(finish_matching(&graph, &remaining, &targets, &mut pairs));
    check_split(&graph, x, &pairs);
    println!(
        "split at {x} checks all pairs, restored degrees and eighteen original arcs {pairs:?}"
    );
}

fn main() {
    check_example(Shape::ThreeSeven);
    check_example(Shape::FourSix {
        row_precedes_center: false,
    });
    check_example(Shape::FourSix {
        row_precedes_center: true,
    });
    check_example(Shape::FiveFive {
        internal_source: false,
    });
    check_example(Shape::FiveFive {
        internal_source: true,
    });
}
