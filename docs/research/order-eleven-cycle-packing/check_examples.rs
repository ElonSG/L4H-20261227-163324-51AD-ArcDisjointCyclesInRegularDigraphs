use std::collections::{BTreeSet, VecDeque};

const N: usize = 11;
const DEGREE: usize = 5;
type Graph = [[bool; N]; N];

fn cycle_arcs(vertices: &[usize]) -> Vec<(usize, usize)> {
    vertices
        .iter()
        .copied()
        .zip(vertices.iter().copied().cycle().skip(1))
        .take(vertices.len())
        .collect()
}

fn shortest_cycle(graph: &Graph) -> Option<Vec<usize>> {
    let mut best: Option<Vec<usize>> = None;
    for start in 0..N {
        let mut queue = VecDeque::from([start]);
        let mut parent = [None; N];
        parent[start] = Some(start);
        while let Some(tail) = queue.pop_front() {
            if graph[tail][start] {
                let mut path = vec![tail];
                while *path.last().unwrap() != start {
                    path.push(parent[*path.last().unwrap()].unwrap());
                }
                path.reverse();
                if best.as_ref().is_none_or(|known| path.len() < known.len()) {
                    best = Some(path);
                }
                break;
            }
            for head in 0..N {
                if graph[tail][head] && parent[head].is_none() {
                    parent[head] = Some(tail);
                    queue.push_back(head);
                }
            }
        }
    }
    best
}

fn verify_pack(graph: &Graph, cycles: &[Vec<usize>]) {
    let mut seen = BTreeSet::new();
    for cycle in cycles {
        assert!(cycle.len() >= 2);
        assert_eq!(cycle.len(), cycle.iter().collect::<BTreeSet<_>>().len());
        for (tail, head) in cycle_arcs(cycle) {
            assert!(graph[tail][head]);
            assert!(seen.insert((tail, head)));
        }
    }
    assert_eq!(seen.len(), N * DEGREE);
}

fn next_vertex(state: &mut u64) -> usize {
    *state ^= *state << 13;
    *state ^= *state >> 7;
    *state ^= *state << 17;
    (*state % N as u64) as usize
}

fn verify_regular(graph: &Graph) {
    for v in 0..N {
        assert!(!graph[v][v]);
        assert_eq!((0..N).filter(|&w| graph[v][w]).count(), DEGREE);
        assert_eq!((0..N).filter(|&w| graph[w][v]).count(), DEGREE);
    }
}

fn delete_triangle_preserving_degree_five(graph: &mut Graph, required: usize) -> Vec<usize> {
    let full = (0..N)
        .filter(|&v| graph[v].iter().filter(|&&arc| arc).count() == DEGREE)
        .collect::<Vec<_>>();
    for a in 0..N {
        for b in a + 1..N {
            for c in b + 1..N {
                if full.iter().filter(|v| ![a, b, c].contains(v)).count() < required {
                    continue;
                }
                let triangle = if graph[a][b] && graph[b][c] && graph[c][a] {
                    vec![a, b, c]
                } else if graph[a][c] && graph[c][b] && graph[b][a] {
                    vec![a, c, b]
                } else {
                    continue;
                };
                for (tail, head) in cycle_arcs(&triangle) {
                    graph[tail][head] = false;
                }
                return triangle;
            }
        }
    }
    panic!("no triangle preserving {required} degree-five vertices");
}

fn verify_triangle_schedule(
    graph: Graph,
    digons: usize,
    schedule: &[(usize, usize)],
) -> Vec<usize> {
    verify_regular(&graph);
    let mut residual = graph;
    let mut cycles = Vec::new();
    for a in 0..N {
        for b in a + 1..N {
            if graph[a][b] && graph[b][a] {
                cycles.push(vec![a, b]);
                residual[a][b] = false;
                residual[b][a] = false;
            }
        }
    }
    assert_eq!(cycles.len(), digons);
    for &(arcs, preserve) in schedule {
        assert_eq!(residual.iter().flatten().filter(|&&arc| arc).count(), arcs);
        let before = residual
            .iter()
            .filter(|row| row.iter().filter(|&&arc| arc).count() == DEGREE)
            .count();
        let triangle = delete_triangle_preserving_degree_five(&mut residual, preserve);
        let after = residual
            .iter()
            .filter(|row| row.iter().filter(|&&arc| arc).count() == DEGREE)
            .count();
        println!("arcs={arcs}, triangle={triangle:?}, degree-five vertices={before}->{after}");
        cycles.push(triangle);
    }
    while let Some(cycle) = shortest_cycle(&residual) {
        for (tail, head) in cycle_arcs(&cycle) {
            residual[tail][head] = false;
        }
        cycles.push(cycle);
    }
    assert!(!residual.iter().flatten().any(|&arc| arc));
    verify_pack(&graph, &cycles);
    assert!(cycles.len() >= 15);
    cycles.iter().map(Vec::len).collect()
}

fn make_three_digons(mut graph: Graph) -> Graph {
    for a in 0..N {
        for b in a + 1..N {
            for c in b + 1..N {
                let tails = [a, b, c];
                for x in 0..N {
                    for y in 0..N {
                        for z in 0..N {
                            if x == y || x == z || y == z {
                                continue;
                            }
                            let heads = [x, y, z];
                            if heads.iter().any(|v| tails.contains(v)) {
                                continue;
                            }
                            if (0..3).all(|i| {
                                graph[tails[i]][heads[i]] && !graph[tails[i]][heads[(i + 1) % 3]]
                            }) {
                                for i in 0..3 {
                                    graph[tails[i]][heads[i]] = false;
                                    graph[tails[i]][heads[(i + 1) % 3]] = true;
                                }
                                return graph;
                            }
                        }
                    }
                }
            }
        }
    }
    panic!("no alternating matching in example tournament");
}

fn main() {
    let mut graph: Graph =
        std::array::from_fn(|u| std::array::from_fn(|v| (1..=DEGREE).contains(&((v + N - u) % N))));
    let schedules: [(usize, &[(usize, usize)]); 4] = [
        (
            2,
            &[
                (51, 6),
                (48, 5),
                (45, 4),
                (42, 3),
                (39, 2),
                (36, 1),
                (33, 0),
            ],
        ),
        (3, &[(49, 4), (46, 3), (43, 2), (40, 1), (37, 0)]),
        (4, &[(47, 2), (44, 1), (41, 0)]),
        (5, &[(45, 0)]),
    ];
    let three = make_three_digons(graph);
    println!("digons=3, matching replacement");
    let lengths = verify_triangle_schedule(three, 3, schedules[1].1);
    println!("packing lengths={lengths:?}");
    let mut seen = BTreeSet::from([3]);
    let mut rng = 0x51AD_0011;
    for step in 1..=100_000 {
        let [a, b, c, d] = std::array::from_fn(|_| next_vertex(&mut rng));
        if a == b
            || c == d
            || a == d
            || b == c
            || !graph[a][c]
            || !graph[b][d]
            || graph[a][d]
            || graph[b][c]
        {
            continue;
        }
        graph[a][c] = false;
        graph[b][d] = false;
        graph[a][d] = true;
        graph[b][c] = true;
        let digons: usize = (0..N)
            .map(|u| (u + 1..N).filter(|&v| graph[u][v] && graph[v][u]).count())
            .sum();
        if let Some((_, schedule)) = schedules.iter().find(|&&(b, _)| b == digons) {
            if seen.insert(digons) {
                println!("digons={digons}, switch step={step}");
                let lengths = verify_triangle_schedule(graph, digons, schedule);
                println!("packing lengths={lengths:?}");
            }
        }
        if seen.len() == schedules.len() {
            break;
        }
    }
    assert_eq!(seen.len(), schedules.len());
}
