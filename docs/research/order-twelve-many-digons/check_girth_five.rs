const OUT: usize = 7;
const IN: usize = 5;
const TARGET: usize = 37;
type Outside = [u8; OUT];

fn verify_crossing_inequality() {
    let all = (1u8 << IN) - 1;
    for limit in 2..=4 {
        for incoming in 1..=all {
            let available = all ^ incoming;
            let mut outgoing = available;
            while outgoing != 0 {
                let compatible = (0..IN).filter(|&a| incoming & (1 << a) != 0).all(|a| {
                    (0..IN)
                        .filter(|&b| outgoing & (1 << b) != 0)
                        .all(|b| (1..=limit).contains(&((b + IN - a) % IN)))
                });
                if compatible {
                    assert!(incoming.count_ones() + outgoing.count_ones() <= (limit + 1) as u32);
                }
                outgoing = (outgoing - 1) & available;
            }
        }
    }
}

fn difference_data(graph: &Outside) -> ([isize; OUT], usize) {
    let mut diff = [0; OUT];
    let mut arcs = 0;
    for (a, &row) in graph.iter().enumerate() {
        for b in 0..OUT {
            if row & (1 << b) != 0 {
                diff[a] += 1;
                diff[b] -= 1;
                arcs += 1;
            }
        }
    }
    (diff, arcs)
}

fn crossing_options(diff: isize) -> Vec<(usize, usize)> {
    let into = diff.max(0) as usize;
    let out = (-diff).max(0) as usize;
    if diff.abs() > IN as isize {
        return Vec::new();
    }
    if diff.abs() <= 1 {
        vec![(into + 1, out + 1), (into, out)]
    } else {
        vec![(into, out)]
    }
}

fn constraints(graph: &Outside) -> [[usize; OUT]; OUT] {
    let mut result = [[OUT; OUT]; OUT];
    for a in 0..OUT {
        result[a][a] = 0;
        for b in 0..OUT {
            if graph[a] & (1 << b) != 0 {
                result[a][b] = 1;
            } else if a != b
                && (0..OUT).any(|c| graph[a] & (1 << c) != 0 && graph[c] & (1 << b) != 0)
            {
                result[a][b] = 2;
            }
        }
    }
    result
}

fn crossing_at_least(graph: &Outside, diff: [isize; OUT], goal: usize) -> bool {
    let options = diff.map(crossing_options);
    if options.iter().any(Vec::is_empty) {
        return false;
    }
    let mut remaining = [0; OUT + 1];
    for i in (0..OUT).rev() {
        remaining[i] = remaining[i + 1] + options[i][0].0 + options[i][0].1;
    }
    let distance = constraints(graph);
    fn allowed(a: usize, b: usize, distance: usize) -> bool {
        distance >= 3 || a == 0 || b == 0 || a + b <= distance + 3
    }
    fn search(
        chosen: &mut Vec<(usize, usize)>,
        options: &[Vec<(usize, usize)>; OUT],
        remaining: &[usize; OUT + 1],
        distance: &[[usize; OUT]; OUT],
        count: usize,
        goal: usize,
    ) -> bool {
        let i = chosen.len();
        if count + remaining[i] < goal {
            return false;
        }
        if i == OUT {
            return true;
        }
        for &(into, out) in &options[i] {
            if chosen.iter().enumerate().all(|(j, &(p, q))| {
                allowed(into, q, distance[i][j]) && allowed(p, out, distance[j][i])
            }) {
                chosen.push((into, out));
                if search(
                    chosen,
                    options,
                    remaining,
                    distance,
                    count + into + out,
                    goal,
                ) {
                    return true;
                }
                chosen.pop();
            }
        }
        false
    }
    search(&mut Vec::new(), &options, &remaining, &distance, 0, goal)
}

fn count_candidate(graph: &Outside) -> bool {
    let (diff, arcs) = difference_data(graph);
    let cheap = diff
        .iter()
        .map(|&d| {
            if d.abs() <= 1 {
                d.unsigned_abs() + 2
            } else {
                d.unsigned_abs()
            }
        })
        .sum::<usize>();
    if arcs + IN + cheap < TARGET {
        return false;
    }
    crossing_at_least(graph, diff, TARGET - IN - arcs)
}

fn has_short_cycle(graph: &Outside) -> bool {
    for a in 0..OUT {
        let mut reach = 1 << a;
        for _ in 0..4 {
            let mut next = 0;
            for b in 0..OUT {
                if reach & (1 << b) != 0 {
                    next |= graph[b];
                }
            }
            if next & (1 << a) != 0 {
                return true;
            }
            reach = next;
        }
    }
    false
}

fn main() {
    verify_crossing_inequality();
    let pairs = (0..OUT)
        .flat_map(|a| (a + 1..OUT).map(move |b| (a, b)))
        .collect::<Vec<_>>();
    let mut dag_candidates = 0;
    for mask in 0u32..1 << pairs.len() {
        let mut graph = [0; OUT];
        for (i, &(a, b)) in pairs.iter().enumerate() {
            if mask & (1 << i) != 0 {
                graph[a] |= 1 << b;
            }
        }
        if count_candidate(&graph) {
            dag_candidates += 1;
        }
    }
    println!(
        "acyclic graphs checked={}, count-bound survivors={dag_candidates}",
        1 << pairs.len()
    );

    let cycle_pairs = (0..5)
        .flat_map(|v| [(v, 5), (v, 6)])
        .chain([(5, 6)])
        .collect::<Vec<_>>();
    let mut cycle_candidates = 0;
    for mut orientation in 0usize..3usize.pow(cycle_pairs.len() as u32) {
        let mut graph = [0; OUT];
        for (a, row) in graph.iter_mut().enumerate().take(5) {
            *row |= 1 << ((a + 1) % 5);
        }
        for &(a, b) in &cycle_pairs {
            match orientation % 3 {
                1 => graph[a] |= 1 << b,
                2 => graph[b] |= 1 << a,
                _ => {}
            }
            orientation /= 3;
        }
        if !has_short_cycle(&graph) && count_candidate(&graph) {
            cycle_candidates += 1;
        }
    }
    println!(
        "five-cycle graphs checked={}, count-bound survivors={cycle_candidates}",
        3usize.pow(cycle_pairs.len() as u32)
    );
    let cycle_pairs_six = (0..6).map(|v| (v, 6)).collect::<Vec<_>>();
    let mut six_candidates = 0;
    for mut orientation in 0usize..3usize.pow(cycle_pairs_six.len() as u32) {
        let mut graph = [0; OUT];
        for (a, row) in graph.iter_mut().enumerate().take(6) {
            *row |= 1 << ((a + 1) % 6);
        }
        for &(a, b) in &cycle_pairs_six {
            match orientation % 3 {
                1 => graph[a] |= 1 << b,
                2 => graph[b] |= 1 << a,
                _ => {}
            }
            orientation /= 3;
        }
        if !has_short_cycle(&graph) && count_candidate(&graph) {
            six_candidates += 1;
        }
    }
    let mut seven = [0; OUT];
    for (a, row) in seven.iter_mut().enumerate() {
        *row |= 1 << ((a + 1) % OUT);
    }
    let seven_candidate = count_candidate(&seven);
    println!("six-cycle graphs checked={}, survivors={six_candidates}, bare seven-cycle survivor={seven_candidate}",
        3usize.pow(cycle_pairs_six.len() as u32));
    assert_eq!(six_candidates, 0);
    assert!(!seven_candidate);
    assert_eq!(dag_candidates, 0);
    assert_eq!(cycle_candidates, 0);
}
