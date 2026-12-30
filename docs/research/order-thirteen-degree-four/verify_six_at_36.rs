const OUT: usize = 8;
const IN: usize = 5;
const TARGET: usize = 36;
type Outside = [u8; OUT];
const N: usize = IN + OUT;

#[derive(Default)]
struct Results {
    realizations: usize,
    min_packing: usize,
}

fn pack_cycles(arcs: &[u16; N], count: usize, needed: usize) -> bool {
    if needed <= 1 {
        return count > 0;
    }
    if count < 5 * needed {
        return false;
    }
    let start = arcs.iter().position(|&row| row != 0).unwrap();
    let head = arcs[start].trailing_zeros() as usize;
    let mut left = *arcs;
    left[start] ^= 1 << head;
    fn visit(
        graph: &mut [u16; N],
        start: usize,
        tail: usize,
        seen: u16,
        count: usize,
        needed: usize,
    ) -> bool {
        let length = seen.count_ones() as usize;
        if length > count - 5 * (needed - 1) {
            return false;
        }
        if graph[tail] & (1 << start) != 0 {
            graph[tail] ^= 1 << start;
            let success = pack_cycles(graph, count - length, needed - 1);
            graph[tail] ^= 1 << start;
            if success {
                return true;
            }
        }
        let mut heads = graph[tail] & !seen;
        while heads != 0 {
            let head = heads.trailing_zeros() as usize;
            heads ^= 1 << head;
            graph[tail] ^= 1 << head;
            let success = visit(graph, start, head, seen | (1 << head), count, needed);
            graph[tail] ^= 1 << head;
            if success {
                return true;
            }
        }
        false
    }
    visit(
        &mut left,
        start,
        head,
        (1 << start) | (1 << head),
        count,
        needed,
    )
}

fn verify_realization(outside: &Outside, chosen: &[(u8, u8)], results: &mut Results) {
    let mut arcs = [0u16; N];
    for (a, row) in arcs.iter_mut().enumerate().take(IN) {
        *row = 1 << ((a + 1) % IN);
    }
    for (v, &(into, out)) in chosen.iter().enumerate() {
        arcs[IN + v] = (u16::from(outside[v]) << IN) | u16::from(out);
        for (x, row) in arcs.iter_mut().enumerate().take(IN) {
            if into & (1 << x) != 0 {
                *row |= 1 << (IN + v);
            }
        }
    }
    for x in 0..N {
        let mut reach = 1 << x;
        for _ in 0..4 {
            let mut next = 0;
            for (y, row) in arcs.iter().enumerate() {
                if reach & (1 << y) != 0 {
                    next |= row;
                }
            }
            if next & (1 << x) != 0 {
                return;
            }
            reach = next;
        }
    }
    let count = arcs
        .iter()
        .map(|row| row.count_ones() as usize)
        .sum::<usize>();
    assert!(count >= TARGET);
    for (v, row) in arcs.iter().enumerate() {
        assert_eq!(
            row.count_ones() as usize,
            arcs.iter().filter(|&&other| other & (1 << v) != 0).count()
        );
    }
    results.realizations += 1;
    let required = 6;
    if !pack_cycles(&arcs, count, required) {
        panic!("balanced girth-five graph with {count} arcs but fewer than {required} cycles: {arcs:?}");
    }
    if results.min_packing == 0 || results.min_packing > required {
        results.min_packing = required;
    }
}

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

fn check_crossing_at_least(
    graph: &Outside,
    diff: [isize; OUT],
    goal: usize,
    results: &mut Results,
) {
    let options = diff.map(crossing_options);
    if options.iter().any(Vec::is_empty) {
        return;
    }
    let mut remaining = [0; OUT + 1];
    for i in (0..OUT).rev() {
        remaining[i] = remaining[i + 1] + options[i][0].0 + options[i][0].1;
    }
    let distance = constraints(graph);
    fn allowed(a: usize, b: usize, distance: usize) -> bool {
        distance >= 3 || a == 0 || b == 0 || a + b <= distance + 3
    }
    fn compatible(incoming: u8, outgoing: u8, distance: usize) -> bool {
        distance >= 3
            || (0..IN).filter(|&a| incoming & (1 << a) != 0).all(|a| {
                (0..IN)
                    .filter(|&b| outgoing & (1 << b) != 0)
                    .all(|b| (1..=distance + 2).contains(&((b + IN - a) % IN)))
            })
    }
    fn realize(
        graph: &Outside,
        chosen_sizes: &[(usize, usize)],
        distance: &[[usize; OUT]; OUT],
        results: &mut Results,
    ) {
        let all = (1u8 << IN) - 1;
        let options = chosen_sizes
            .iter()
            .map(|&(ni, no)| {
                let mut pairs = Vec::new();
                for a in 0..=all {
                    if a.count_ones() as usize != ni {
                        continue;
                    }
                    for b in 0..=all {
                        if b.count_ones() as usize == no && compatible(a, b, 0) {
                            pairs.push((a, b));
                        }
                    }
                }
                pairs
            })
            .collect::<Vec<_>>();
        fn visit(
            graph: &Outside,
            chosen: &mut Vec<(u8, u8)>,
            options: &[Vec<(u8, u8)>],
            distance: &[[usize; OUT]; OUT],
            results: &mut Results,
        ) {
            let i = chosen.len();
            if i == OUT {
                if (0..IN).all(|v| {
                    chosen.iter().filter(|&&(a, _)| a & (1 << v) != 0).count()
                        == chosen.iter().filter(|&&(_, b)| b & (1 << v) != 0).count()
                }) {
                    verify_realization(graph, chosen, results);
                }
                return;
            }
            for &(a, b) in &options[i] {
                if chosen.iter().enumerate().all(|(j, &(p, q))| {
                    compatible(a, q, distance[i][j]) && compatible(p, b, distance[j][i])
                }) {
                    chosen.push((a, b));
                    visit(graph, chosen, options, distance, results);
                    chosen.pop();
                }
            }
        }
        visit(graph, &mut Vec::new(), &options, distance, results);
    }
    fn search(
        graph: &Outside,
        chosen: &mut Vec<(usize, usize)>,
        options: &[Vec<(usize, usize)>; OUT],
        remaining: &[usize; OUT + 1],
        distance: &[[usize; OUT]; OUT],
        count: usize,
        goal: usize,
        results: &mut Results,
    ) {
        let i = chosen.len();
        if count + remaining[i] < goal {
            return;
        }
        if i == OUT {
            realize(graph, chosen, distance, results);
            return;
        }
        for &(into, out) in &options[i] {
            if chosen.iter().enumerate().all(|(j, &(p, q))| {
                allowed(into, q, distance[i][j]) && allowed(p, out, distance[j][i])
            }) {
                chosen.push((into, out));
                search(
                    graph,
                    chosen,
                    options,
                    remaining,
                    distance,
                    count + into + out,
                    goal,
                    results,
                );
                chosen.pop();
            }
        }
    }
    search(
        graph,
        &mut Vec::new(),
        &options,
        &remaining,
        &distance,
        0,
        goal,
        results,
    );
}

fn check_outside_graph(graph: &Outside, results: &mut Results) {
    let (diff, arcs) = difference_data(graph);
    check_outside_given_degrees(graph, diff, arcs, results);
}

fn check_outside_given_degrees(
    graph: &Outside,
    diff: [isize; OUT],
    arcs: usize,
    results: &mut Results,
) {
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
        return;
    }
    check_crossing_at_least(graph, diff, TARGET - IN - arcs, results);
}

fn closes_short_cycle(graph: &Outside, a: usize, b: usize) -> bool {
    let mut reach = 1u8 << b;
    for _ in 0..3 {
        let mut next: u8 = 0;
        while reach != 0 {
            let v = reach.trailing_zeros() as usize;
            reach ^= 1 << v;
            next |= graph[v];
        }
        if next & (1 << a) != 0 {
            return true;
        }
        reach = next;
    }
    false
}

fn extend_outside(graph: &mut Outside, free: &[(usize, usize)], results: &mut Results) -> usize {
    let Some((&(a, b), tail)) = free.split_first() else {
        check_outside_graph(graph, results);
        return 1;
    };
    let mut visited = extend_outside(graph, tail, results);
    for (u, v) in [(a, b), (b, a)] {
        if !closes_short_cycle(graph, u, v) {
            graph[u] |= 1 << v;
            visited += extend_outside(graph, tail, results);
            graph[u] ^= 1 << v;
        }
    }
    visited
}

fn main() {
    verify_crossing_inequality();
    let mut results = Results::default();
    let pairs = (0..OUT)
        .flat_map(|a| (a + 1..OUT).map(move |b| (a, b)))
        .collect::<Vec<_>>();
    let mut graph = [0; OUT];
    let mut diff = [0isize; OUT];
    for index in 1u32..1 << pairs.len() {
        let (a, b) = pairs[index.trailing_zeros() as usize];
        graph[a] ^= 1 << b;
        let change = if graph[a] & (1 << b) != 0 { 1 } else { -1 };
        diff[a] += change;
        diff[b] -= change;
        let mask = index ^ (index >> 1);
        let arcs = mask.count_ones() as usize;
        if index == 1 || index.is_power_of_two() || index + 1 == 1 << pairs.len() {
            assert_eq!(difference_data(&graph), (diff, arcs));
        }
        check_outside_given_degrees(&graph, diff, arcs, &mut results);
    }
    println!(
        "acyclic graphs checked={}, girth-five realizations={}",
        1 << pairs.len(),
        results.realizations
    );

    for girth in 5..=OUT {
        let before = results.realizations;
        let free_pairs = pairs
            .iter()
            .copied()
            .filter(|&(_, v)| v >= girth)
            .collect::<Vec<_>>();
        let mut graph = [0; OUT];
        for (a, row) in graph.iter_mut().enumerate().take(girth) {
            *row |= 1 << ((a + 1) % girth);
        }
        let checked = extend_outside(&mut graph, &free_pairs, &mut results);
        println!(
            "outside cycle length={girth}, checked orientations={checked}, realized={}",
            results.realizations - before
        );
    }
    println!(
        "girth-five realizations at {TARGET} or more arcs={}",
        results.realizations
    );
    println!("minimum packing bound={}", results.min_packing);
    assert_eq!(results.realizations, 2220);
    assert_eq!(results.min_packing, 6);
}
