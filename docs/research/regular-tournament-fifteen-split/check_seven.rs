const N: usize = 15;
type Digraph = [[bool; N]; N];

fn add(graph: &mut Digraph, from: usize, to: usize) {
    assert!(from != to && !graph[from][to] && !graph[to][from]);
    graph[from][to] = true;
}

fn orient_residue(
    graph: &mut Digraph,
    pairs: &[(usize, usize)],
    degree: &mut [usize; N],
    index: usize,
) -> bool {
    if index == pairs.len() {
        return degree.iter().all(|&d| d == 7);
    }
    let (a, b) = pairs[index];
    for (from, to) in [(a, b), (b, a)] {
        if degree[from] < 7 {
            graph[from][to] = true;
            degree[from] += 1;
            if orient_residue(graph, pairs, degree, index + 1) {
                return true;
            }
            degree[from] -= 1;
            graph[from][to] = false;
        }
    }
    false
}

fn build(s: usize, t: usize) -> Digraph {
    let mut graph = [[false; N]; N];
    let v = N - 1;
    for (a, b) in [(0, 1), (1, 2), (2, 0)] {
        add(&mut graph, a, b);
    }
    if s == 4 {
        for a in 0..3 {
            add(&mut graph, a, 3);
        }
    }
    for a in s..(s + t) {
        for b in (a + 1)..(s + t) {
            let forward = (1..=(t - 1) / 2).contains(&(b - a));
            let backward = (1..=(t - 1) / 2).contains(&(a + t - b));
            if forward {
                add(&mut graph, a, b);
            } else if backward {
                add(&mut graph, b, a);
            } else if (a + b) % 2 == 0 {
                add(&mut graph, a, b);
            } else {
                add(&mut graph, b, a);
            }
        }
    }
    for a in 0..s {
        add(&mut graph, a, v);
        for b in s..(s + t) {
            add(&mut graph, a, b);
        }
        for b in (s + t)..v {
            if s == 4 && a == 3 && b <= 9 {
                add(&mut graph, a, b);
            } else {
                add(&mut graph, b, a);
            }
        }
    }
    for a in s..(s + t) {
        add(&mut graph, v, a);
        let internal = graph[a].iter().filter(|&&x| x).count();
        let incoming_from_residue = internal + (v - s - t) - 7;
        for b in (s + t)..v {
            if b - (s + t) == (a - s) % (v - s - t) && incoming_from_residue == 1 {
                add(&mut graph, b, a);
            } else {
                add(&mut graph, a, b);
            }
        }
    }
    for a in (s + t)..v {
        if a - (s + t) < 7 - s {
            add(&mut graph, a, v);
        } else {
            add(&mut graph, v, a);
        }
    }
    let mut degree = std::array::from_fn(|a| graph[a].iter().filter(|&&x| x).count());
    let pairs = ((s + t)..v)
        .flat_map(|a| ((a + 1)..v).map(move |b| (a, b)))
        .collect::<Vec<_>>();
    assert!(orient_residue(&mut graph, &pairs, &mut degree, 0));
    check_degrees(&graph, None);
    graph
}

fn check_degrees(graph: &Digraph, gone: Option<usize>) {
    for a in 0..N {
        let goal = if Some(a) == gone { 0 } else { 7 };
        assert_eq!((0..N).filter(|&b| graph[a][b]).count(), goal);
        assert_eq!((0..N).filter(|&b| graph[b][a]).count(), goal);
        assert!(!graph[a][a]);
    }
}

fn finish_matching(
    graph: &Digraph,
    sources: &[usize],
    targets: &[usize],
    pairs: &mut Vec<(usize, usize)>,
) -> bool {
    let Some((&from, rest)) = sources.split_first() else {
        return true;
    };
    for &to in targets {
        if !graph[from][to] && !pairs.iter().any(|&(_, prior)| prior == to) {
            pairs.push((from, to));
            if finish_matching(graph, rest, targets, pairs) {
                return true;
            }
            pairs.pop();
        }
    }
    false
}

fn example(s: usize, t: usize) {
    let graph = build(s, t);
    let v = N - 1;
    assert!((0..N).all(|a| ((a + 1)..N).all(|b| graph[a][b] ^ graph[b][a])));
    let allowed = (0..N)
        .filter(|&b| graph[v][b] && (0..s).any(|a| !graph[a][b]))
        .collect::<Vec<_>>();
    assert!(allowed.len() < s);
    let x = 0;
    let w = (s + t..v).find(|&a| graph[v][a] && a != 8).unwrap();
    let mut pairs = vec![(2, 1), (w, v)];
    if s == 4 {
        pairs.push((8, 3));
    }
    let sources = (0..N)
        .filter(|&a| graph[a][x] && !pairs.iter().any(|&(prior, _)| prior == a))
        .collect::<Vec<_>>();
    let targets = (s..(s + t)).collect::<Vec<_>>();
    let forbidden = sources
        .iter()
        .flat_map(|&a| targets.iter().filter(move |&&b| graph[a][b]).map(move |&b| (a, b)))
        .collect::<Vec<_>>();
    assert_eq!(sources.len(), t);
    assert!(forbidden.len() <= if s == 4 { 2 } else { 5 });
    assert!(finish_matching(&graph, &sources, &targets, &mut pairs));
    let mut reduced = graph;
    for a in 0..N {
        reduced[a][x] = false;
        reduced[x][a] = false;
    }
    let mut expanded = [[false; N]; N];
    for &(a, b) in &pairs {
        assert!(!graph[a][b] && graph[a][x] && graph[x][b]);
        assert!(!expanded[a][x] && !expanded[x][b]);
        expanded[a][x] = true;
        expanded[x][b] = true;
        reduced[a][b] = true;
    }
    check_degrees(&reduced, Some(x));
    assert_eq!(expanded.iter().flatten().filter(|&&arc| arc).count(), 14);
    println!("Hall shores ({s},{t}), failed vertex {v}, allowed targets {allowed:?}");
    println!("residual forbidden pairs {forbidden:?}, checked replacement at 0 {pairs:?}");
    println!("fourteen surviving vertices have both degrees seven and expansion uses fourteen distinct arcs");
}

fn main() {
    example(3, 5);
    example(4, 4);
}
