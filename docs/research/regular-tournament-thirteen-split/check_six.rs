const N: usize = 13;
type Digraph = [[bool; N]; N];

fn set_arc(g: &mut Digraph, a: usize, b: usize) {
    assert!(a != b && !g[a][b] && !g[b][a]);
    g[a][b] = true;
}

fn regular(g: &Digraph, deleted: Option<usize>) {
    for v in 0..N {
        let expected = if deleted == Some(v) { 0 } else { 6 };
        assert!(!g[v][v]);
        assert_eq!(g[v].iter().filter(|&&arc| arc).count(), expected);
        assert_eq!((0..N).filter(|&w| g[w][v]).count(), expected);
    }
}

fn example() -> Digraph {
    let mut g = [[false; N]; N];
    for (a,b) in [(0,1),(1,2),(2,0),(3,4),(4,5),(5,6),(6,3),(5,3),(6,4)] {
        set_arc(&mut g, a, b);
    }
    for a in 0..3 {
        set_arc(&mut g, a, 12);
        for b in 3..=6 {
            set_arc(&mut g, a, b);
        }
        for b in 7..=11 {
            set_arc(&mut g, b, a);
        }
    }
    for a in 3..=6 {
        set_arc(&mut g, 12, a);
        for b in 7..=11 {
            if [(5,7),(6,8)].contains(&(a,b)) {
                set_arc(&mut g, b, a);
            } else {
                set_arc(&mut g, a, b);
            }
        }
    }
    for a in 7..=9 {
        set_arc(&mut g, a, 12);
    }
    for a in 10..=11 {
        set_arc(&mut g, 12, a);
    }
    let pairs: Vec<_> = (7..=11).flat_map(|a| ((a+1)..=11).map(move |b| (a,b))).collect();
    let original = g;
    g = (0..(1 << pairs.len())).find_map(|mask| {
        let mut candidate = original;
        for (i, &(a,b)) in pairs.iter().enumerate() {
            let (from,to) = if mask & (1 << i) == 0 { (a,b) } else { (b,a) };
            set_arc(&mut candidate, from, to);
        }
        (7..=11).all(|a| candidate[a].iter().filter(|&&arc| arc).count() == 6)
            .then_some(candidate)
    }).unwrap();
    assert!((0..N).all(|a| ((a+1)..N).all(|b| g[a][b] ^ g[b][a])));
    regular(&g, None);
    g
}

fn main() {
    let g = example();
    let allowed: Vec<_> = (0..N).filter(|&b| g[12][b] && (0..3).any(|a| !g[a][b])).collect();
    assert_eq!(allowed, [10,11]);
    let forbidden: Vec<_> = [7,8,9,11].into_iter()
        .flat_map(|a| (3..=6).filter(move |&b| g[a][b]).map(move |b| (a,b))).collect();
    assert_eq!(forbidden, [(7,5),(8,6)]);
    let replacements = [(2,1),(10,12),(7,3),(8,4),(9,5),(11,6)];
    let mut reduced = g;
    for a in 0..N {
        reduced[0][a] = false;
        reduced[a][0] = false;
    }
    let mut expanded = [[false; N]; N];
    for (a,b) in replacements {
        assert!(!g[a][b] && g[a][0] && g[0][b]);
        assert!(!expanded[a][0] && !expanded[0][b]);
        reduced[a][b] = true;
        expanded[a][0] = true;
        expanded[0][b] = true;
    }
    regular(&reduced, Some(0));
    assert_eq!(expanded.iter().flatten().filter(|&&arc| arc).count(), 12);
    println!("six-regular tournament on 13 vertices, deletion 12 fails Hall for [0, 1, 2] with targets {allowed:?}");
    println!("deletion 0, residual 4-by-4 graph has both possible forbidden pairs {forbidden:?}");
    println!("checked replacements {replacements:?}");
    println!("12 surviving vertices each have indegree and outdegree six, with 12 distinct expanded original arcs");
}
