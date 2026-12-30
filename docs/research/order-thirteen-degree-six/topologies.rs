use std::env;

const MAX: usize = 10;
type Edges = [[u8; MAX]; MAX];

#[derive(Clone)]
struct PairGraph {
    order: usize,
    edge: Edges,
}

impl PairGraph {
    fn new(order: usize) -> Self {
        Self {
            order,
            edge: [[0; MAX]; MAX],
        }
    }

    fn set(&mut self, a: usize, b: usize, color: u8) {
        self.edge[a][b] = color;
        self.edge[b][a] = color;
    }

    fn degree(&self, a: usize, color: u8) -> usize {
        self.edge[a][..self.order]
            .iter()
            .filter(|&&state| state == color)
            .count()
    }

    fn signature(&self, a: usize) -> (usize, usize, Vec<(u8, usize, usize)>) {
        let mut neighbors: Vec<_> = (0..self.order)
            .filter(|&b| self.edge[a][b] != 0)
            .map(|b| (self.edge[a][b], self.degree(b, 1), self.degree(b, 2)))
            .collect();
        neighbors.sort_unstable();
        (self.degree(a, 1), self.degree(a, 2), neighbors)
    }

    fn isomorphic(&self, other: &Self) -> bool {
        if self.order != other.order {
            return false;
        }
        let left: Vec<_> = (0..self.order).map(|a| self.signature(a)).collect();
        let right: Vec<_> = (0..self.order).map(|a| other.signature(a)).collect();
        let domains: Vec<_> = left
            .iter()
            .map(|signature| {
                (0..self.order)
                    .filter(|&a| right[a] == *signature)
                    .collect::<Vec<_>>()
            })
            .collect();
        if domains.iter().any(Vec::is_empty) {
            return false;
        }
        let mut order: Vec<_> = (0..self.order).collect();
        order.sort_by_key(|&a| (domains[a].len(), MAX - left[a].2.len()));
        fn extend(
            a: &PairGraph,
            b: &PairGraph,
            domains: &[Vec<usize>],
            order: &[usize],
            depth: usize,
            used: u16,
            mapped: &mut [usize; MAX],
        ) -> bool {
            if depth == order.len() {
                return true;
            }
            let x = order[depth];
            for &y in &domains[x] {
                if used & (1 << y) != 0 {
                    continue;
                }
                if (0..depth).all(|i| a.edge[x][order[i]] == b.edge[y][mapped[order[i]]]) {
                    mapped[x] = y;
                    if extend(a, b, domains, order, depth + 1, used | (1 << y), mapped) {
                        return true;
                    }
                }
            }
            false
        }
        extend(self, other, &domains, &order, 0, 0, &mut [0; MAX])
    }

    fn keep_distinct(self, representatives: &mut Vec<Self>) {
        if !representatives.iter().any(|graph| graph.isomorphic(&self)) {
            representatives.push(self);
        }
    }

    fn pairs(&self, color: u8) -> String {
        let mut result = Vec::new();
        for a in 0..self.order {
            for b in a + 1..self.order {
                if self.edge[a][b] == color {
                    result.push(format!("{a}-{b}"));
                }
            }
        }
        result.join(",")
    }
}

fn extend_digons(representatives: &[PairGraph]) -> Vec<PairGraph> {
    let mut next = Vec::new();
    for graph in representatives {
        // Append either zero, one or two newly active vertices.
        for order in graph.order..=graph.order + 2 {
            for a in 0..order {
                for b in a + 1..order {
                    if graph.edge[a][b] != 0 || (order > graph.order && b != order - 1) {
                        continue;
                    }
                    if order == graph.order + 2 && a != order - 2 {
                        continue;
                    }
                    let mut next_graph = graph.clone();
                    next_graph.order = order;
                    next_graph.set(a, b, 1);
                    next_graph.keep_distinct(&mut next);
                }
            }
        }
    }
    next
}

fn enumerate_missing(
    graph: &mut PairGraph,
    remaining: &mut [usize; MAX],
    start: usize,
    next: usize,
    representatives: &mut Vec<PairGraph>,
) {
    if start == graph.order {
        graph.clone().keep_distinct(representatives);
        return;
    }
    if remaining[start] == 0 {
        enumerate_missing(graph, remaining, start + 1, start + 2, representatives);
        return;
    }
    for target in next..graph.order {
        if remaining[target] > 0 && graph.edge[start][target] == 0 {
            graph.set(start, target, 2);
            remaining[start] -= 1;
            remaining[target] -= 1;
            enumerate_missing(graph, remaining, start, target + 1, representatives);
            remaining[target] += 1;
            remaining[start] += 1;
            graph.set(start, target, 0);
        }
    }
}

fn main() {
    let count = env::args().nth(1).unwrap().parse::<usize>().unwrap();
    assert!((2..=5).contains(&count));
    let mut digons = vec![PairGraph::new(0)];
    for _ in 0..count {
        digons = extend_digons(&digons);
    }
    let mut representatives = Vec::new();
    for mut graph in digons {
        let mut remaining = [0; MAX];
        for (a, value) in remaining.iter_mut().enumerate().take(graph.order) {
            *value = graph.degree(a, 1);
        }
        enumerate_missing(&mut graph, &mut remaining, 0, 1, &mut representatives);
    }
    for (index, shape) in representatives.iter().enumerate() {
        println!(
            "{}\t{}\t{}\t{}",
            index + 1,
            shape.order,
            shape.pairs(1),
            shape.pairs(2)
        );
    }
}
