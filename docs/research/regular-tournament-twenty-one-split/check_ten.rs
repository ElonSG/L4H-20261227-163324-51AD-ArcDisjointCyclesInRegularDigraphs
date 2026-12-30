const VERTICES: usize = 21;
const DEGREE: usize = 10;
const CENTER: usize = VERTICES - 1;
const OUTSIDE: usize = 11;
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
    ThreeEight,
    FourSeven { full: bool },
    FiveSix,
}

impl Shape {
    fn incoming(self) -> usize {
        match self {
            Self::ThreeEight => 3,
            Self::FourSeven { .. } => 4,
            Self::FiveSix => 5,
        }
    }
}

fn build(shape: Shape) -> Digraph {
    let mut graph = [[false; VERTICES]; VERTICES];
    let s = shape.incoming();
    match shape {
        Shape::FourSeven { .. } => {
            for (a, b) in [(0, 1), (1, 2), (2, 0), (0, 3), (1, 3), (3, 2)] {
                add(&mut graph, a, b);
            }
        }
        _ => orient_cyclic_shore(&mut graph, 0, s),
    }
    match shape {
        Shape::ThreeEight => {
            orient_cyclic_shore(&mut graph, 3, 5);
            orient_cyclic_shore(&mut graph, 8, 3);
            for a in 3..8 {
                for b in 8..11 {
                    add(&mut graph, a, b);
                }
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
                Shape::ThreeEight => false,
                Shape::FourSeven { full } => {
                    (a == 2 && b == OUTSIDE + usize::from(!full)) || (a == 3 && b == OUTSIDE)
                }
                Shape::FiveSix => b == OUTSIDE + a,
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
                Shape::ThreeEight => t < 8 && a < OUTSIDE + 4,
                Shape::FourSeven { full: true } => a == OUTSIDE || a == OUTSIDE + 1 + slot,
                Shape::FourSeven { full: false } => {
                    if t < OUTSIDE - 1 {
                        a == OUTSIDE || a == OUTSIDE + 1
                    } else {
                        a == OUTSIDE + 2 || a == OUTSIDE + 3
                    }
                }
                Shape::FiveSix => {
                    (0..needed).any(|i| a == OUTSIDE + (slot + i) % (CENTER - OUTSIDE))
                }
            };
            let (from, to) = if points_to_t { (a, t) } else { (t, a) };
            add(&mut graph, from, to);
        }
    }
    for a in OUTSIDE..CENTER {
        let from_center = match shape {
            Shape::ThreeEight => a == OUTSIDE || a == OUTSIDE + 1,
            Shape::FourSeven { full: true } => a >= CENTER - 3,
            Shape::FourSeven { full: false } => a == OUTSIDE + 1 || a >= CENTER - 2,
            Shape::FiveSix => a >= CENTER - 4,
        };
        let (from, to) = if from_center {
            (CENTER, a)
        } else {
            (a, CENTER)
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
        Shape::ThreeEight => {
            let w = (OUTSIDE..CENTER).find(|&a| graph[CENTER][a]).unwrap();
            let bad_sources = OUTSIDE..OUTSIDE + 4;
            assert!(bad_sources.clone().all(|a| (3..8).all(|b| graph[a][b])));
            assert!(bad_sources.contains(&w));
            pairs.extend([(2, 1), (w, CENTER)]);
            println!("four-by-five forbidden rectangle is hit by the source {w} for v");
        }
        Shape::FourSeven { full } => {
            let row = OUTSIDE;
            assert_eq!(target_shore.iter().all(|&b| graph[row][b]), full);
            let a = (OUTSIDE..CENTER).find(|&a| graph[3][a]).unwrap();
            assert_eq!(a, row);
            let w = (OUTSIDE..CENTER).find(|&w| graph[CENTER][w]).unwrap();
            if full {
                println!("full forbidden row {row} is paired to k");
            } else {
                assert!(target_shore[..6]
                    .iter()
                    .all(|&b| graph[row][b] && graph[row + 1][b]));
                println!("two-by-six forbidden rectangle is hit by the sources {a} and {w}");
            }
            pairs.extend([(2, 1), (a, 3), (w, CENTER)]);
        }
        Shape::FiveSix => {
            let inside_out = (0..s).filter(|&b| graph[x][b]).count();
            assert_eq!(inside_out, 2);
            let cap = target_shore
                .iter()
                .map(|&b| (OUTSIDE..CENTER).filter(|&a| graph[a][b]).count())
                .collect::<Vec<_>>();
            assert_eq!(cap.iter().sum::<usize>(), 9);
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
    println!("split at {x} checks all pairs, restored degrees and twenty original arcs {pairs:?}");
}

fn main() {
    check_example(Shape::ThreeEight);
    check_example(Shape::FourSeven { full: false });
    check_example(Shape::FourSeven { full: true });
    check_example(Shape::FiveSix);
}
