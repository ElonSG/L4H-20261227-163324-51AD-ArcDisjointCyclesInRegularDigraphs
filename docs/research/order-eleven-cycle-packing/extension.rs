const N: usize = 11;
type Graph = [u16; N];

pub fn has_short_walk(graph: &Graph, bound: usize) -> bool {
    for start in 0..N {
        let mut reachable = 1 << start;
        for _ in 0..bound {
            let mut next = 0;
            for (v, row) in graph.iter().enumerate() {
                if reachable & (1 << v) != 0 {
                    next |= row;
                }
            }
            if next & (1 << start) != 0 {
                return true;
            }
            reachable = next;
        }
    }
    false
}

#[derive(Default, Debug, PartialEq, Eq)]
pub struct Counts {
    residuals: usize,
    four_cycle_extensions: usize,
    triangle_free_extensions: usize,
}

impl Counts {
    pub fn expected() -> Self {
        Self {
            residuals: 6,
            four_cycle_extensions: 1320,
            triangle_free_extensions: 0,
        }
    }
}

pub fn check_extensions(residual: &Graph, counts: &mut Counts) {
    counts.residuals += 1;
    assert_eq!(residual.iter().map(|row| row.count_ones()).sum::<u32>(), 22);
    for a in 0..N {
        for b in a + 1..N {
            for c in a + 1..N {
                if c == b {
                    continue;
                }
                for d in a + 1..N {
                    if d == b || d == c {
                        continue;
                    }
                    let arcs = [(a, b), (b, c), (c, d), (d, a)];
                    if arcs
                        .iter()
                        .any(|&(u, v)| residual[u] & (1 << v) != 0 || residual[v] & (1 << u) != 0)
                    {
                        continue;
                    }
                    counts.four_cycle_extensions += 1;
                    let mut graph = *residual;
                    for (u, v) in arcs {
                        graph[u] |= 1 << v;
                    }
                    if !has_short_walk(&graph, 3) {
                        counts.triangle_free_extensions += 1;
                    }
                }
            }
        }
    }
}
