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

fn verify_regular_examples() {
    let mut graph = [[false; N]; N];
    for a in 0..N {
        for shift in 1..=DEGREE {
            graph[a][(a + shift) % N] = true;
        }
    }
    let mut random = 0x51AD_0012_u64;
    let mut snapshots = BTreeMap::new();
    let mut switches = 0;
    while snapshots.len() < 9 && switches < 100_000 {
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
    assert_eq!(snapshots.len(), 9);
    for (digons, (step, lengths)) in snapshots {
        println!("digons={digons}, first step={step}, packing lengths={lengths:?}");
    }
}

fn main() {
    check_short_cycle_count();
    check_local_reconnection();
    verify_regular_examples();
}
