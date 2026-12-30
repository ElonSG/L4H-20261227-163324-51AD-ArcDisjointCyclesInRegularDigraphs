use std::collections::{BTreeMap, BTreeSet, VecDeque};

const N: usize = 12;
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

fn check_short_cycle_count() {
    for girth in 7..=12 {
        let all = (1u16 << girth) - 1;
        for incoming in 1..=all {
            let available = all ^ incoming;
            let mut outgoing = available;
            while outgoing != 0 {
                let no_short_cycle = (0..girth).filter(|&i| incoming & (1 << i) != 0).all(|i| {
                    (0..girth)
                        .filter(|&j| outgoing & (1 << j) != 0)
                        .all(|j| (1..=2).contains(&((j + girth - i) % girth)))
                });
                if no_short_cycle {
                    assert!(incoming.count_ones() + outgoing.count_ones() <= 3);
                }
                outgoing = (outgoing - 1) & available;
            }
        }
    }
    let bound = |girth: usize| {
        let outside = N - girth;
        girth + outside * 3.max(outside.saturating_sub(1)) + outside * outside.saturating_sub(1) / 2
    };
    assert_eq!((7..=12).map(bound).max(), Some(37));
    assert_eq!((8..=12).map(bound).max(), Some(26));
    println!("mixed crossing bound checked exhaustively for cycle lengths 7 through 12");
}

fn check_local_reconnection() {
    for t in 2..=6 {
        let v = 0;
        let successors = (1..=t).collect::<Vec<_>>();
        let original = (0..t)
            .map(|i| {
                let previous = (i + t - 1) % t;
                vec![
                    v,
                    successors[i],
                    1 + t + i,
                    successors[previous],
                    1 + 2 * t + i,
                ]
            })
            .collect::<Vec<_>>();
        let mut switched = (0..t)
            .map(|i| {
                let previous = (i + t - 1) % t;
                vec![v, successors[previous], 1 + 2 * t + i]
            })
            .collect::<Vec<_>>();
        let crossing = (0..t)
            .rev()
            .flat_map(|i| [successors[i], 1 + t + i])
            .collect::<Vec<_>>();
        switched.push(crossing);
        let arcs = |cycles: &[Vec<usize>]| {
            let mut edges = BTreeSet::new();
            for cycle in cycles {
                assert_eq!(cycle.len(), cycle.iter().collect::<BTreeSet<_>>().len());
                for edge in cycle_arcs(cycle) {
                    assert!(edges.insert(edge));
                }
            }
            edges
        };
        assert_eq!(arcs(&original), arcs(&switched));
        assert_eq!(switched.len(), original.len() + 1);
    }
    println!("cyclic local reconnection checked on explicit families of lengths 2 through 6");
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

fn pack_snapshot(graph: &Graph) -> Vec<Vec<usize>> {
    let mut left = *graph;
    let mut cycles = Vec::new();
    for a in 0..N {
        for b in a + 1..N {
            if graph[a][b] && graph[b][a] {
                cycles.push(vec![a, b]);
                left[a][b] = false;
                left[b][a] = false;
            }
        }
    }
    while let Some(cycle) = shortest_cycle(&left) {
        for (tail, head) in cycle_arcs(&cycle) {
            assert!(left[tail][head]);
            left[tail][head] = false;
        }
        cycles.push(cycle);
    }
    assert!(!left.iter().flatten().any(|&arc| arc));
    verify_pack(graph, &cycles);
    cycles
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

fn check_triangle_bound_at_fifty_arcs(graph: &Graph) {
    let mut degrees = [0usize; N];
    let mut arcs = 0;
    let mut missing_pairs = 0;
    for a in 0..N {
        for b in a + 1..N {
            assert!(!(graph[a][b] && graph[b][a]));
            if graph[a][b] || graph[b][a] {
                arcs += 1;
            } else {
                missing_pairs += 1;
                degrees[a] += 1;
                degrees[b] += 1;
            }
        }
    }
    assert_eq!((arcs, missing_pairs), (50, 16));
    let mut complete_triples = 0;
    let mut missing_triangles = 0;
    let mut directed_triangles = 0;
    for a in 0..N {
        for b in a + 1..N {
            for c in b + 1..N {
                let present = [(a, b), (a, c), (b, c)]
                    .iter()
                    .filter(|&&(u, v)| graph[u][v] || graph[v][u])
                    .count();
                complete_triples += usize::from(present == 3);
                missing_triangles += usize::from(present == 0);
                if (graph[a][b] && graph[b][c] && graph[c][a])
                    || (graph[b][a] && graph[c][b] && graph[a][c])
                {
                    directed_triangles += 1;
                }
            }
        }
    }
    let q: usize = degrees.iter().map(|&d| d * d).sum();
    let wedges: usize = degrees.iter().map(|&d| d * (d - 1) / 2).sum();
    let outgoing_pairs: usize = degrees
        .iter()
        .map(|&d| {
            let out = (11 - d) / 2;
            out * out.saturating_sub(1) / 2
        })
        .sum();
    assert!(degrees.iter().all(|&d| d >= 1 && d % 2 == 1));
    assert_eq!(
        complete_triples + 10 * missing_pairs + missing_triangles,
        220 + wedges
    );
    assert!(directed_triangles + outgoing_pairs >= complete_triples);
    assert!(3 * missing_triangles <= wedges);
    assert!(q + 36 >= 8 * missing_pairs);
    assert!(24 * directed_triangles + 136 * missing_pairs >= 1716 + 5 * q);
    assert!(directed_triangles > 0);
    println!(
        "fifty arcs, missing squares={q}, missing triangles={missing_triangles}, complete triples={complete_triples}, directed triangles={directed_triangles}"
    );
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

fn verify_regular_examples() {
    let mut graph = [[false; N]; N];
    for a in 0..N {
        for shift in [1, 2, 3, 4, 6] {
            graph[a][(a + shift) % N] = true;
        }
    }
    graph[0][6] = false;
    graph[1][5] = false;
    graph[0][5] = true;
    graph[1][6] = true;
    verify_regular(&graph);
    let residual = std::array::from_fn(|a| std::array::from_fn(|b| graph[a][b] && !graph[b][a]));
    let residual_arcs = residual.iter().flatten().filter(|&&arc| arc).count();
    assert_eq!(residual_arcs, N * DEGREE - 10);
    check_triangle_bound_at_fifty_arcs(&residual);
    let cycles = pack_snapshot(&graph);
    assert!(cycles.len() >= 15);
    let mut snapshots = BTreeMap::from([(5, (0, cycles.iter().map(Vec::len).collect::<Vec<_>>()))]);
    let mut few_digons = graph;
    for (digons, a) in [(4, 2), (3, 4), (2, 7)] {
        few_digons[a][(a + 6) % N] = false;
        few_digons[a + 1][(a + 5) % N] = false;
        few_digons[a][(a + 5) % N] = true;
        few_digons[a + 1][(a + 6) % N] = true;
        let schedule: &[(usize, usize)] = match digons {
            4 => &[(52, 2), (49, 1), (46, 0)],
            3 => &[(54, 3), (51, 1), (48, 0)],
            2 => &[(56, 6), (53, 4), (50, 2), (47, 1), (44, 0)],
            _ => unreachable!(),
        };
        snapshots.insert(
            digons,
            (0, verify_triangle_schedule(few_digons, digons, schedule)),
        );
    }
    let mut random = 0x51AD_0012_u64;
    let mut switches = 0;
    while snapshots.len() < 13 && switches < 100_000 {
        switches += 1;
        let [a, b, c, d] = std::array::from_fn(|_| next_vertex(&mut random));
        if a != b
            && c != d
            && a != d
            && b != c
            && graph[a][c]
            && graph[b][d]
            && !graph[a][d]
            && !graph[b][c]
        {
            graph[a][c] = false;
            graph[b][d] = false;
            graph[a][d] = true;
            graph[b][c] = true;
            let digons = (0..N)
                .map(|a| (a + 1..N).filter(|&b| graph[a][b] && graph[b][a]).count())
                .sum::<usize>();
            if (6..=14).contains(&digons) && !snapshots.contains_key(&digons) {
                verify_regular(&graph);
                let cycles = pack_snapshot(&graph);
                assert!(cycles.len() >= 15);
                let lengths = cycles.iter().map(Vec::len).collect::<Vec<_>>();
                snapshots.insert(digons, (switches, lengths));
            }
        }
    }
    assert_eq!(snapshots.len(), 13);
    for (digons, (step, lengths)) in snapshots {
        println!("digons={digons}, first step={step}, packing lengths={lengths:?}");
    }
}

fn main() {
    check_short_cycle_count();
    check_local_reconnection();
    verify_regular_examples();
}
