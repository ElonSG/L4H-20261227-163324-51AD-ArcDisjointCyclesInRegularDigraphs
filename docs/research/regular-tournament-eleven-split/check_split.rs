const N: usize = 11;
type Tournament = [[bool; N]; N];

fn add(graph: &mut Tournament, from: usize, to: usize) {
    assert!(from != to && !graph[from][to] && !graph[to][from]);
    graph[from][to] = true;
}

fn failed_vertex_example() -> Tournament {
    let mut graph = [[false; N]; N];
    let first_triangle = [0, 1, 2];
    let second_triangle = [3, 4, 5];
    let in_remainder = [6, 7];
    let out_remainder = [8, 9];
    let vertex = 10;

    for triangle in [first_triangle, second_triangle] {
        for index in 0..3 {
            add(&mut graph, triangle[index], triangle[(index + 1) % 3]);
        }
    }
    for a in first_triangle {
        add(&mut graph, a, vertex);
        for b in second_triangle {
            add(&mut graph, a, b);
        }
        for b in [6, 7, 8, 9] {
            add(&mut graph, b, a);
        }
    }
    for a in second_triangle {
        add(&mut graph, vertex, a);
        for b in [6, 7, 8, 9] {
            add(&mut graph, a, b);
        }
    }
    for a in in_remainder {
        add(&mut graph, a, vertex);
    }
    for a in out_remainder {
        add(&mut graph, vertex, a);
    }
    for (a, b) in [(7, 6), (8, 6), (8, 7), (9, 7), (6, 9), (9, 8)] {
        add(&mut graph, a, b);
    }
    graph
}

fn florek_figure_one() -> Tournament {
    // Fig. 1 gives backward arcs for the order a, b, ..., k.
    let mut original = [[false; N]; N];
    for a in 0..N {
        for b in (a + 1)..N {
            let backward = ((7..=9).contains(&b) && a <= 2)
                || (b == 10 && a <= 4)
                || [(0, 2), (3, 6), (7, 9)].contains(&(a, b));
            let (from, to) = if backward { (b, a) } else { (a, b) };
            add(&mut original, from, to);
        }
    }
    let order = [7, 8, 9, 0, 1, 2, 6, 5, 4, 3, 10];
    std::array::from_fn(|a| std::array::from_fn(|b| original[order[a]][order[b]]))
}

fn checks_tournament(graph: &Tournament) {
    for a in 0..N {
        assert!(!graph[a][a]);
        assert_eq!(graph[a].iter().filter(|&&arc| arc).count(), 5);
        assert_eq!((0..N).filter(|&b| graph[b][a]).count(), 5);
        for b in (a + 1)..N {
            assert_ne!(graph[a][b], graph[b][a]);
        }
    }
}

fn check_matching(graph: &Tournament, deleted: usize, pairs: &[(usize, usize)]) -> Tournament {
    let incoming: Vec<_> = (0..N).filter(|&a| graph[a][deleted]).collect();
    let outgoing: Vec<_> = (0..N).filter(|&b| graph[deleted][b]).collect();
    let mut sources: Vec<_> = pairs.iter().map(|pair| pair.0).collect();
    let mut targets: Vec<_> = pairs.iter().map(|pair| pair.1).collect();
    sources.sort_unstable();
    targets.sort_unstable();
    assert_eq!(sources, incoming);
    assert_eq!(targets, outgoing);

    let mut reduced = *graph;
    for a in 0..N {
        reduced[a][deleted] = false;
        reduced[deleted][a] = false;
    }
    let mut expansion = [[false; N]; N];
    for &(a, b) in pairs {
        assert!(graph[b][a] && !graph[a][b]);
        add_replacement(&mut reduced, a, b);
        assert!(!expansion[a][deleted] && !expansion[deleted][b]);
        expansion[a][deleted] = true;
        expansion[deleted][b] = true;
    }
    for a in 0..N {
        let expected = if a == deleted { 0 } else { 5 };
        assert_eq!(reduced[a].iter().filter(|&&arc| arc).count(), expected);
        assert_eq!((0..N).filter(|&b| reduced[b][a]).count(), expected);
    }
    assert_eq!(expansion.iter().flatten().filter(|&&arc| arc).count(), 10);
    reduced
}

fn add_replacement(graph: &mut Tournament, from: usize, to: usize) {
    assert!(!graph[from][to]);
    graph[from][to] = true;
}

fn find_cycle(graph: &Tournament, path: &mut Vec<usize>, length: usize) -> bool {
    let start = path[0];
    let last = *path.last().unwrap();
    if path.len() == length {
        return graph[last][start];
    }
    for next in (start + 1)..N {
        if graph[last][next] && !path.contains(&next) {
            path.push(next);
            if find_cycle(graph, path, length) {
                return true;
            }
            path.pop();
        }
    }
    false
}

fn cyclic_arcs(cycle: &[usize]) -> impl Iterator<Item = (usize, usize)> + '_ {
    cycle.iter().copied().zip(cycle.iter().copied().cycle().skip(1))
}

fn greedy_packing(mut graph: Tournament) -> Vec<Vec<usize>> {
    let mut packing = Vec::new();
    while let Some(cycle) = (2..N).find_map(|length| {
        (0..N).find_map(|start| {
            let mut path = vec![start];
            find_cycle(&graph, &mut path, length).then_some(path)
        })
    }) {
        for (a, b) in cyclic_arcs(&cycle) {
            assert!(graph[a][b]);
            graph[a][b] = false;
        }
        packing.push(cycle);
    }
    assert!(graph.iter().flatten().all(|&arc| !arc));
    packing
}

fn lift_packing(packing: &[Vec<usize>], graph: &Tournament, deleted: usize) -> usize {
    let mut used = [[false; N]; N];
    let mut repeated_visit_count = 0;
    for cycle in packing {
        let mut expanded = Vec::new();
        for (a, b) in cyclic_arcs(cycle) {
            expanded.push(a);
            if !graph[a][b] {
                expanded.push(deleted);
            }
        }
        for (a, b) in cyclic_arcs(&expanded) {
            assert!(graph[a][b] && !used[a][b]);
            used[a][b] = true;
        }
        if let Some(first_visit) = expanded.iter().position(|&x| x == deleted) {
            expanded.rotate_left(first_visit);
            if let Some(next_visit) = (1..expanded.len()).find(|&i| expanded[i] == deleted) {
                expanded.truncate(next_visit);
                repeated_visit_count += 1;
            }
        }
        assert!(expanded.len() >= 2);
        for (i, &v) in expanded.iter().enumerate() {
            assert!(!expanded[..i].contains(&v));
        }
        assert!(cyclic_arcs(&expanded).all(|(a, b)| graph[a][b]));
    }
    repeated_visit_count
}

fn main() {
    let graph = failed_vertex_example();
    assert_eq!(graph, florek_figure_one());
    checks_tournament(&graph);
    let allowed_from_triangle: Vec<_> =
        (6..10).filter(|&b| graph[10][b] && (0..3).any(|a| graph[b][a])).collect();
    assert_eq!(allowed_from_triangle, [8, 9]);
    let pairs = [(2, 1), (8, 10), (6, 3), (7, 4), (9, 5)];
    let reduced = check_matching(&graph, 0, &pairs);
    println!("Florek Fig. 1, all 121 adjacency entries match the relabelled construction");
    println!("vertex k (10), deficient incoming set [0, 1, 2], allowed targets {allowed_from_triangle:?}");
    println!("vertex 0, checked replacement arcs {pairs:?}");
    println!("ten surviving vertices each have indegree and outdegree five");
    println!("five replacement arcs expand to ten distinct original arcs");
    let two_replacements = vec![6, 3, 7, 4];
    assert!(cyclic_arcs(&two_replacements).all(|(a, b)| reduced[a][b]));
    assert_eq!(lift_packing(&[two_replacements], &graph, 0), 1);
    println!("reduced 4-cycle [6, 3, 7, 4] lifts through the removed vertex twice and contains a simple cycle");
    let packing = greedy_packing(reduced);
    let repeated = lift_packing(&packing, &graph, 0);
    assert!(packing.len() >= 15);
    println!("Florek example, {} cycles lifted, {repeated} expansions visit the removed vertex more than once", packing.len());

    let cyclic: Tournament = std::array::from_fn(|a| {
        std::array::from_fn(|b| (1..=5).contains(&((b + N - a) % N)))
    });
    checks_tournament(&cyclic);
    let cyclic_pairs = [(5, 0), (6, 1), (7, 2), (8, 3), (9, 4)];
    let reduced_cyclic = check_matching(&cyclic, 10, &cyclic_pairs);
    let cyclic_packing = greedy_packing(reduced_cyclic);
    let repeated = lift_packing(&cyclic_packing, &cyclic, 10);
    assert!(cyclic_packing.len() >= 15);
    println!("cyclic example, {} cycles lifted, {repeated} expansions visit the removed vertex more than once", cyclic_packing.len());
}
