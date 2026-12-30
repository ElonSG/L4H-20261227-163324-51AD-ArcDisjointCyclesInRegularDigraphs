use std::{
    env,
    io::{self, BufRead},
};

const MAX: usize = 10;
type Adjacency = [u16; MAX];

fn factorial(n: usize) -> u64 {
    (1..=n as u64).product()
}

fn realizations(
    degrees: &mut [usize],
    excluded: &Adjacency,
    graph: &mut Adjacency,
    start: usize,
    next: usize,
    on_realization: &mut impl FnMut(&Adjacency),
) {
    if start == degrees.len() {
        on_realization(graph);
        return;
    }
    if degrees[start] == 0 {
        realizations(
            degrees,
            excluded,
            graph,
            start + 1,
            start + 2,
            on_realization,
        );
        return;
    }
    for target in next..degrees.len() {
        if degrees[target] == 0 || excluded[start] & (1 << target) != 0 {
            continue;
        }
        degrees[start] -= 1;
        degrees[target] -= 1;
        graph[start] ^= 1 << target;
        graph[target] ^= 1 << start;
        realizations(degrees, excluded, graph, start, target + 1, on_realization);
        graph[start] ^= 1 << target;
        graph[target] ^= 1 << start;
        degrees[start] += 1;
        degrees[target] += 1;
    }
}

fn fixed_degree_count(degrees: &[usize]) -> u64 {
    let mut digon_degrees = degrees.to_vec();
    let mut missing_degrees = degrees.to_vec();
    let mut count = 0;
    realizations(
        &mut digon_degrees,
        &[0; MAX],
        &mut [0; MAX],
        0,
        1,
        &mut |digons| {
            realizations(
                &mut missing_degrees,
                digons,
                &mut [0; MAX],
                0,
                1,
                &mut |_| count += 1,
            );
        },
    );
    count
}

fn weighted_count(support: usize, remaining: usize, max: usize, degrees: &mut Vec<usize>) -> u64 {
    if degrees.len() == support {
        if remaining != 0 {
            return 0;
        }
        let mut multiplicities = [0; MAX];
        for &degree in degrees.iter() {
            multiplicities[degree] += 1;
        }
        let assignments =
            factorial(support) / multiplicities.into_iter().map(factorial).product::<u64>();
        return assignments * fixed_degree_count(degrees);
    }
    let other_vertices = support - degrees.len() - 1;
    if remaining <= other_vertices {
        return 0;
    }
    let mut total = 0;
    for degree in 1..=max.min(remaining - other_vertices) {
        degrees.push(degree);
        total += weighted_count(support, remaining - degree, degree, degrees);
        degrees.pop();
    }
    total
}

fn parse(list: &str) -> Adjacency {
    let mut graph = [0; MAX];
    for pair in list.split(',') {
        let (a, b) = pair.split_once('-').unwrap();
        let a = a.parse::<usize>().unwrap();
        let b = b.parse::<usize>().unwrap();
        graph[a] |= 1 << b;
        graph[b] |= 1 << a;
    }
    graph
}

fn automorphisms(
    size: usize,
    graphs: &[Adjacency; 2],
    depth: usize,
    used: u16,
    map: &mut [usize; MAX],
) -> u64 {
    if depth == size {
        return 1;
    }
    let mut total = 0;
    for target in 0..size {
        if used & (1 << target) == 0
            && graphs.iter().all(|graph| {
                graph[depth].count_ones() == graph[target].count_ones()
                    && (0..depth).all(|i| (graph[depth] >> i & 1) == (graph[target] >> map[i] & 1))
            })
        {
            map[depth] = target;
            total += automorphisms(size, graphs, depth + 1, used | (1 << target), map);
        }
    }
    total
}

fn main() {
    let digon_count = env::args().nth(1).unwrap().parse::<usize>().unwrap();
    let mut orbit_count = [0; MAX + 1];
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let fields: Vec<_> = line.split('\t').collect();
        let support = fields[1].parse::<usize>().unwrap();
        let graphs = [parse(fields[2]), parse(fields[3])];
        orbit_count[support] +=
            factorial(support) / automorphisms(support, &graphs, 0, 0, &mut [0; MAX]);
    }
    for (support, orbit_size) in orbit_count
        .iter()
        .enumerate()
        .take(2 * digon_count + 1)
        .skip(2)
    {
        let direct = weighted_count(support, 2 * digon_count, (support - 1) / 2, &mut Vec::new());
        assert_eq!(*orbit_size, direct);
        println!("{digon_count}\t{support}\t{direct}");
    }
}
