const OUT: usize = 6;
const IN: usize = 5;
const TARGET: usize = 25;
type Outside = [u8; OUT];
const N: usize = IN + OUT;

#[derive(Default)]
struct Results {
    realizations: usize,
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
    println!("balanced girth-five graph with {count} arcs: {arcs:?}");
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
    let mut results = Results::default();
    let pairs = (0..OUT)
        .flat_map(|a| (a + 1..OUT).map(move |b| (a, b)))
        .collect::<Vec<_>>();
    for mask in 0u32..1 << pairs.len() {
        let mut graph = [0; OUT];
        for (i, &(a, b)) in pairs.iter().enumerate() {
            if mask & (1 << i) != 0 {
                graph[a] |= 1 << b;
            }
        }
        check_outside_graph(&graph, &mut results);
    }
    println!(
        "acyclic graphs checked={}, girth-five realizations={}",
        1 << pairs.len(),
        results.realizations
    );

    let cycle_pairs = (0..5).map(|v| (v, 5)).collect::<Vec<_>>();
    let before_five = results.realizations;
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
        if !has_short_cycle(&graph) {
            check_outside_graph(&graph, &mut results);
        }
    }
    println!(
        "five-cycle graphs checked={}, girth-five realizations={}",
        3usize.pow(cycle_pairs.len() as u32),
        results.realizations - before_five
    );
    let before_six = results.realizations;
    let mut six = [0; OUT];
    for (a, row) in six.iter_mut().enumerate() {
        *row |= 1 << ((a + 1) % OUT);
    }
    check_outside_graph(&six, &mut results);
    println!(
        "bare six-cycle realizations={}",
        results.realizations - before_six
    );
    println!(
        "girth-five realizations at {TARGET} or more arcs={}",
        results.realizations
    );
    assert_eq!(results.realizations, 0);
}
