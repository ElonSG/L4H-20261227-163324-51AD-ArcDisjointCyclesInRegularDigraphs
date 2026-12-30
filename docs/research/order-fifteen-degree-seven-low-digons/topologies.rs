use std::collections::HashSet;
use std::env;

type Edge = (usize, usize);

fn pairs(size: usize) -> Vec<Edge> {
    (0..size).flat_map(|a| (a + 1..size).map(move |b| (a, b))).collect()
}

fn incidence(vertex: usize, pattern: &[Edge]) -> usize {
    pattern.iter().filter(|&&(a, b)| a == vertex || b == vertex).count()
}

fn same_digons(left: &[Edge], right: &[Edge]) -> bool {
    let size = left.iter().map(|e| e.1).max().map_or(0, |b| b + 1);
    if size != right.iter().map(|e| e.1).max().map_or(0, |b| b + 1) {
        return false;
    }
    let mut matched = false;
    maps(left, right, size, &mut |_| matched = true);
    matched
}

fn maps(left: &[Edge], right: &[Edge], support: usize, visit: &mut impl FnMut(&[usize])) {
    let left_degree: Vec<_> = (0..support).map(|a| incidence(a, left)).collect();
    let right_degree: Vec<_> = (0..support).map(|a| incidence(a, right)).collect();
    let mut domains: Vec<_> = left_degree.iter().map(|degree| {
        (0..support).filter(|&a| right_degree[a] == *degree).collect::<Vec<_>>()
    }).collect();
    for a in 0..support {
        let mut left_neighbors: Vec<_> = (0..support)
            .filter(|&b| left.contains(&(a.min(b), a.max(b))))
            .map(|b| left_degree[b]).collect();
        left_neighbors.sort_unstable();
        domains[a].retain(|&x| {
            let mut right_neighbors: Vec<_> = (0..support)
                .filter(|&y| right.contains(&(x.min(y), x.max(y))))
                .map(|y| right_degree[y]).collect();
            right_neighbors.sort_unstable();
            left_neighbors == right_neighbors
        });
    }

    fn extend(
        left: &[Edge], right: &[Edge], domains: &[Vec<usize>], mapped: &mut Vec<usize>,
        used: u16, visit: &mut impl FnMut(&[usize])
    ) {
        let a = mapped.len();
        if a == domains.len() {
            visit(mapped);
            return;
        }
        for &x in &domains[a] {
            if used & (1 << x) != 0 {
                continue;
            }
            if mapped.iter().enumerate().all(|(b, &y)| {
                left.contains(&(b, a)) == right.contains(&(x.min(y), x.max(y)))
            }) {
                mapped.push(x);
                extend(left, right, domains, mapped, used | (1 << x), visit);
                mapped.pop();
            }
        }
    }
    extend(left, right, &domains, &mut Vec::new(), 0, visit);
}

fn digon_classes(number: usize) -> Vec<Vec<Edge>> {
    let mut current = vec![Vec::new()];
    for _ in 0..number {
        let mut next: Vec<Vec<Edge>> = Vec::new();
        for pattern in current {
            let support = pattern.iter().map(|e: &Edge| e.1).max().map_or(0, |b| b + 1);
            for (a, b) in pairs(support + 2) {
                if (b > support && a != support) || pattern.contains(&(a, b)) {
                    continue;
                }
                let mut extended = pattern.clone();
                extended.push((a, b));
                if !next.iter().any(|previous| same_digons(previous, &extended)) {
                    next.push(extended);
                }
            }
        }
        current = next;
    }
    current
}

fn transformed(mask: u64, permutation: &[usize]) -> u64 {
    let mut remaining = mask;
    let mut result = 0;
    while remaining != 0 {
        let i = remaining.trailing_zeros() as usize;
        result |= 1 << permutation[i];
        remaining &= remaining - 1;
    }
    result
}

fn classify_missing(
    available: &[Edge],
    capacity: &mut [usize],
    start: usize,
    mask: u64,
    uncatalogued: &mut impl FnMut(u64),
) {
    if capacity.iter().all(|&d| d == 0) {
        uncatalogued(mask);
    }
    for i in start..available.len() {
        let (a, b) = available[i];
        if capacity[a] != 0 && capacity[b] != 0 {
            capacity[a] -= 1;
            capacity[b] -= 1;
            classify_missing(available, capacity, i + 1, mask | (1 << i), uncatalogued);
            capacity[a] += 1;
            capacity[b] += 1;
        }
    }
}

fn main() {
    let number = env::args().nth(1).unwrap().parse::<usize>().unwrap();
    assert!((1..=5).contains(&number));
    let mut index = 0;
    for pattern in digon_classes(number) {
        let support = pattern.iter().map(|&(_, b)| b).max().unwrap() + 1;
        let available: Vec<_> = pairs(support)
            .into_iter().filter(|e| !pattern.contains(e)).collect();
        let mut automorphisms = Vec::new();
        maps(&pattern, &pattern, support, &mut |mapping| {
            automorphisms.push(available.iter().map(|&(a, b)| {
                let pair = (mapping[a].min(mapping[b]), mapping[a].max(mapping[b]));
                available.iter().position(|&edge| edge == pair).unwrap()
            }).collect::<Vec<_>>());
        });
        let mut capacity: Vec<_> = (0..support).map(|a| incidence(a, &pattern)).collect();
        let mut seen = HashSet::new();
        let mut labeled = 0;
        classify_missing(&available, &mut capacity, 0, 0, &mut |mask| {
            labeled += 1;
            if seen.contains(&mask) {
                return;
            }
            for automorphism in &automorphisms {
                seen.insert(transformed(mask, automorphism));
            }
            let selected: Vec<_> = available.iter().enumerate().filter_map(|(i, &edge)| {
                (mask & (1 << i) != 0).then_some(edge)
            }).collect();
            index += 1;
            let show = |edges: &[Edge]| edges.iter()
                .map(|&(a, b)| format!("{a}-{b}")).collect::<Vec<_>>().join(",");
            println!("{index}\t{support}\t{}\t{}", show(&pattern), show(&selected));
        });
        assert_eq!(labeled, seen.len());
    }
}
