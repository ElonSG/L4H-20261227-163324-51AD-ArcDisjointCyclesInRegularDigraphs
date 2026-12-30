use std::collections::BTreeSet;
use std::time::Instant;

const N: usize = 12;
const PAIRS: usize = N / 2;
const DEGREE: u8 = 5;
type Graph = [u16; N];
type Quotas = [u8; N];
type Signatures = [u32; PAIRS];

fn flip_columns(block: u8) -> u8 {
    ((block & 0b0101) << 1) | ((block & 0b1010) >> 1)
}

fn flip_rows(block: u8) -> u8 {
    ((block & 0b0011) << 2) | (block >> 2)
}

fn root_stars() -> BTreeSet<[u8; PAIRS - 1]> {
    let rows = (0u16..1 << (N - 2))
        .filter(|row| row.count_ones() == 4)
        .collect::<Vec<_>>();
    let mut stars = BTreeSet::new();
    for first in rows.iter().filter(|&&row| row & 3 == 0) {
        for second in rows.iter().filter(|&&row| row & 12 == 0) {
            let mut star = std::array::from_fn(|j| {
                let block = ((first >> (2 * j)) & 3) | (((second >> (2 * j)) & 3) << 2);
                let block = block as u8;
                if j >= 2 {
                    block.min(flip_columns(block))
                } else {
                    block
                }
            });
            star[2..].sort_unstable();
            let mut flipped = std::array::from_fn(|j| {
                let block = flip_rows(star[if j < 2 { j ^ 1 } else { j }]);
                if j >= 2 {
                    block.min(flip_columns(block))
                } else {
                    block
                }
            });
            flipped[2..].sort_unstable();
            stars.insert(star.min(flipped));
        }
    }
    stars
}

fn add_block(graph: &mut Graph, i: usize, j: usize, block: u8) {
    for x in 0..2 {
        for y in 0..2 {
            if block & (1 << (2 * x + y)) != 0 {
                graph[2 * i + x] |= 1 << (2 * j + y);
            } else {
                graph[2 * j + y] |= 1 << (2 * i + x);
            }
        }
    }
}

fn root_graph(star: [u8; PAIRS - 1]) -> (Graph, Quotas, Signatures) {
    let mut graph = [0u16; N];
    let mut signatures = [0; PAIRS];
    for (j, block) in star.into_iter().enumerate() {
        add_block(&mut graph, 0, j + 1, block);
        signatures[j + 1] = u32::from(block);
    }
    graph[2] |= 1 << 3;
    graph[4] |= 1 << 5;
    for (v, row) in graph.iter_mut().enumerate().take(6).skip(2) {
        let a = usize::from(v >= 4);
        *row &= !(1 << a);
    }
    let quotas = std::array::from_fn(|v| expected_degree(v) - graph[v].count_ones() as u8);
    (graph, quotas, signatures)
}

fn shortest(graph: &Graph) -> Option<Vec<usize>> {
    let mut best = None;
    for start in 0..N {
        let mut queue = [0; N];
        let mut seen = 1 << start;
        let mut parents = [0; N];
        queue[0] = start;
        let mut used = 1;
        let mut read = 0;
        while read < used {
            let v = queue[read];
            read += 1;
            if graph[v] & (1 << start) != 0 {
                let mut path = vec![v];
                while *path.last().unwrap() != start {
                    path.push(parents[*path.last().unwrap()]);
                }
                path.reverse();
                if best
                    .as_ref()
                    .is_none_or(|known: &Vec<usize>| known.len() > path.len())
                {
                    best = Some(path);
                }
                break;
            }
            let mut successors = graph[v] & !seen;
            while successors != 0 {
                let u = successors.trailing_zeros() as usize;
                successors ^= 1 << u;
                seen |= 1 << u;
                parents[u] = v;
                queue[used] = u;
                used += 1;
            }
        }
        if best.as_ref().is_some_and(|cycle| cycle.len() == 3) {
            break;
        }
    }
    best
}

fn delete_cycle(graph: &mut Graph, cycle: &[usize]) {
    let mut vertices = 0;
    for (i, &v) in cycle.iter().enumerate() {
        assert_eq!(vertices & (1 << v), 0);
        vertices |= 1 << v;
        let u = cycle[(i + 1) % cycle.len()];
        assert_ne!(graph[v] & (1 << u), 0);
        graph[v] ^= 1 << u;
    }
}

fn greedy(graph: &Graph) -> usize {
    let mut remaining = *graph;
    let mut count = 0;
    while let Some(cycle) = shortest(&remaining) {
        delete_cycle(&mut remaining, &cycle);
        count += 1;
    }
    assert_eq!(remaining, [0; N]);
    count
}

fn expected_degree(v: usize) -> u8 {
    DEGREE - u8::from(v < 2)
}

fn checks_input(graph: &Graph) -> bool {
    for v in 0..N {
        if graph[v].count_ones() != u32::from(expected_degree(v))
            || graph.iter().filter(|row| *row & (1 << v) != 0).count()
                != usize::from(expected_degree(v))
            || graph[v] & (1 << v) != 0
        {
            return false;
        }
        for u in 0..v {
            let missing = (u == 0 && matches!(v, 1..=3))
                || (u == 1 && matches!(v, 4..=5))
                || (u >= 6 && v == (u ^ 1));
            let arcs = (graph[v] >> u & 1) + (graph[u] >> v & 1);
            if arcs != u16::from(!missing) {
                return false;
            }
        }
    }
    true
}

#[derive(Default)]
struct Counts {
    verified: usize,
    unresolved: usize,
    first_unresolved: Option<Graph>,
}

fn visit(graph: &Graph, counts: &mut Counts) {
    assert!(checks_input(graph));
    if greedy(graph) >= 14 {
        counts.verified += 1;
    } else {
        counts.unresolved += 1;
        counts.first_unresolved.get_or_insert(*graph);
    }
}

fn search(
    graph: Graph,
    quotas: Quotas,
    signatures: Signatures,
    i: usize,
    j: usize,
    previous_block: u8,
    counts: &mut Counts,
    limit: usize,
) {
    if counts.verified + counts.unresolved >= limit {
        return;
    }
    if j == PAIRS {
        assert_eq!((quotas[2 * i], quotas[2 * i + 1]), (0, 0));
        if i == PAIRS - 2 {
            assert_eq!(quotas, [0; N]);
            visit(&graph, counts);
        } else {
            search(graph, quotas, signatures, i + 1, i + 2, 0, counts, limit);
        }
        return;
    }
    let previous_signatures = if j > i + 1 && j >= 4 {
        signatures[j - 1] / 16
    } else {
        u32::MAX
    };
    let lower = if previous_signatures == signatures[j] {
        previous_block
    } else {
        0
    };
    let previous_pairs_allow_flip = j >= 3
        && (0..i).all(|k| {
            let block = (signatures[j] >> (4 * k)) as u8 & 15;
            block == flip_columns(block)
        });
    for block in lower..16 {
        if previous_pairs_allow_flip && block > flip_columns(block) {
            continue;
        }
        let out = [
            (block & 3).count_ones() as u8,
            (block >> 2).count_ones() as u8,
            2 - (block & 5).count_ones() as u8,
            2 - (block & 10).count_ones() as u8,
        ];
        let vertices = [2 * i, 2 * i + 1, 2 * j, 2 * j + 1];
        let remaining_i = 2 * (PAIRS - j - 1) as u8;
        let remaining_j = 2 * (PAIRS - i - 2) as u8;
        let limits = [remaining_i, remaining_i, remaining_j, remaining_j];
        let mut next_quotas = quotas;
        let mut fits = true;
        for k in 0..4 {
            let v = vertices[k];
            let left = i16::from(quotas[v]) - i16::from(out[k]);
            if left < 0 || left > i16::from(limits[k]) {
                fits = false;
                break;
            }
            next_quotas[v] = left as u8;
        }
        if fits {
            let mut next_graph = graph;
            add_block(&mut next_graph, i, j, block);
            let mut next_signatures = signatures;
            next_signatures[j] = 16 * signatures[j] + u32::from(block);
            search(
                next_graph,
                next_quotas,
                next_signatures,
                i,
                j + 1,
                block,
                counts,
                limit,
            );
        }
    }
}

fn main() {
    let start = Instant::now();
    let args = std::env::args().skip(1).collect::<Vec<_>>();
    let star: Option<usize> = args
        .first()
        .filter(|&s| s != "all")
        .map(|s| s.parse().unwrap());
    let limit: usize = args.get(1).map_or(1000, |s| s.parse().unwrap());
    let worker_index: usize = args.get(2).map_or(0, |s| s.parse().unwrap());
    let workers: usize = args.get(3).map_or(1, |s| s.parse().unwrap());
    assert!(workers > 0 && worker_index < workers);
    let stars = root_stars();
    println!("normalized root stars={}", stars.len());
    for (index, blocks) in stars.into_iter().enumerate() {
        if star.is_some_and(|id| id != index) {
            continue;
        }
        if index % workers != worker_index {
            continue;
        }
        let case_start = Instant::now();
        let (graph, quotas, signatures) = root_graph(blocks);
        let mut counts = Counts::default();
        search(graph, quotas, signatures, 1, 2, 0, &mut counts, limit);
        let limited = counts.verified + counts.unresolved == limit;
        println!(
            "star={index}, blocks={blocks:?}, verified={}, unresolved={}, limit_reached={limited}, first_unresolved={:?}, seconds={:.3}",
            counts.verified,
            counts.unresolved,
            counts.first_unresolved,
            case_start.elapsed().as_secs_f64()
        );
    }
    println!("total_seconds={:.3}", start.elapsed().as_secs_f64());
}
