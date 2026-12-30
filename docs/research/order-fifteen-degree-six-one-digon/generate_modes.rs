mod cnf_base;

use cnf_base::{Formula, Literal};
use std::{env, io};

const ORDER: usize = 15;
type Matrix = [[Literal; ORDER]; ORDER];
type Pairs = [[u8; ORDER]; ORDER];

fn read_pairs(support: usize, digons: &str, missing: &str) -> Pairs {
    let mut pairs = [[0; ORDER]; ORDER];
    for (list, color) in [(digons, 1), (missing, 2)] {
        for pair in list.split(',').filter(|pair| !pair.is_empty()) {
            let (a, b) = pair.split_once('-').unwrap();
            let a = a.parse::<usize>().unwrap();
            let b = b.parse::<usize>().unwrap();
            assert!(a < b && b < ORDER && pairs[a][b] == 0);
            pairs[a][b] = color;
            pairs[b][a] = color;
        }
    }
    for (i, row) in pairs.iter().enumerate() {
        let digons = row.iter().filter(|&&color| color == 1).count();
        let missing = row.iter().filter(|&&color| color == 2).count();
        assert!((digons > 0) == (i < support) && digons + 2 == missing);
    }
    pairs
}

fn orientations(formula: &mut Formula, pairs: &Pairs) -> Matrix {
    let mut arcs = [[Formula::FALSE; ORDER]; ORDER];
    for a in 0..ORDER {
        for b in a + 1..ORDER {
            let (forward, reverse) = match pairs[a][b] {
                1 => (Formula::TRUE, Formula::TRUE),
                2 => (Formula::FALSE, Formula::FALSE),
                _ => {
                    let lit = formula.variable();
                    (lit, -lit)
                }
            };
            arcs[a][b] = forward;
            arcs[b][a] = reverse;
        }
    }
    arcs
}

fn lex_at_most(formula: &mut Formula, positions: impl IntoIterator<Item = (Literal, Literal)>) {
    let mut prefix_equal = Formula::TRUE;
    for (left, right) in positions {
        if left == right {
            continue;
        }
        formula.clause([-prefix_equal, -left, right]);
        if left == -right {
            // The prefixes never agree from this position on.
            return;
        }
        let equal = formula.variable();
        formula.clause([-equal, prefix_equal]);
        formula.clause([-equal, -left, right]);
        formula.clause([-equal, left, -right]);
        formula.clause([-prefix_equal, -left, -right, equal]);
        formula.clause([-prefix_equal, left, right, equal]);
        prefix_equal = equal;
    }
}

fn exchanged_pair(map: &mut [usize; ORDER], a: usize, b: usize, swap: bool) {
    map[a] = b;
    map[b] = a;
    if swap {
        map.swap(a, b);
    }
}

fn automorphisms(pairs: &Pairs) -> Vec<[usize; ORDER]> {
    fn search(
        pairs: &Pairs,
        map: &mut [usize; ORDER],
        used: &mut [bool; ORDER],
        result: &mut Vec<[usize; ORDER]>,
    ) {
        let next = (0..ORDER).filter(|&v| map[v] == ORDER).max_by_key(|&v| {
            let constrained = (0..ORDER)
                .filter(|&w| map[w] != ORDER && pairs[v][w] != 0)
                .count();
            (constrained, pairs[v].contains(&1))
        });
        let Some(v) = next else {
            result.push(*map);
            return;
        };
        let colors =
            |i: usize| (1..=2).map(move |color| pairs[i].iter().filter(|&&p| p == color).count());
        for w in 0..ORDER {
            if !used[w]
                && colors(v).eq(colors(w))
                && (0..ORDER).all(|i| map[i] == ORDER || pairs[v][i] == pairs[w][map[i]])
            {
                map[v] = w;
                used[w] = true;
                search(pairs, map, used, result);
                used[w] = false;
                map[v] = ORDER;
            }
        }
    }
    let mut result = Vec::new();
    search(pairs, &mut [ORDER; ORDER], &mut [false; ORDER], &mut result);
    result
}
fn order_special_vertices(formula: &mut Formula, arcs: &Matrix, pairs: &Pairs, mode: &str) {
    fn same_shape(pairs: &Pairs, p: &[usize; ORDER]) -> bool {
        (0..ORDER).all(|a| (a + 1..ORDER).all(|b| pairs[a][b] == pairs[p[a]][p[b]]))
    }
    let edges: Vec<_> = (0..ORDER)
        .flat_map(|a| (a + 1..ORDER).map(move |b| (a, b)))
        .filter(|&(a, b)| pairs[a][b] == 0)
        .collect();
    let constrain = |f: &mut Formula, p: [usize; ORDER]| {
        if same_shape(pairs, &p) {
            lex_at_most(
                f,
                edges.iter().map(|&(a, b)| (arcs[a][b], arcs[p[a]][p[b]])),
            );
        }
    };
    if mode == "full" {
        for p in automorphisms(pairs) {
            constrain(formula, p);
        }
    }
    let identity: [usize; ORDER] = std::array::from_fn(|i| i);
    if mode == "cycle" || mode == "full" || pairs.iter().all(|row| !row.contains(&1)) {
        let mut covered = [false; ORDER];
        let mut cycles = Vec::new();
        for start in 0..ORDER {
            if covered[start] || pairs[start].contains(&1) {
                continue;
            }
            let mut component = vec![start];
            let mut explored = [false; ORDER];
            explored[start] = true;
            let mut index = 0;
            while index < component.len() {
                let vertex = component[index];
                index += 1;
                for (next, reached) in explored.iter_mut().enumerate() {
                    if pairs[vertex][next] == 2 && !*reached {
                        component.push(next);
                        *reached = true;
                    }
                }
            }
            if component.iter().any(|&vertex| pairs[vertex].contains(&1)) {
                continue;
            }
            let mut cycle = vec![start];
            covered[start] = true;
            let mut previous = start;
            let mut current = (0..ORDER).find(|&v| pairs[start][v] == 2).unwrap();
            while current != start {
                cycle.push(current);
                covered[current] = true;
                let next = (0..ORDER)
                    .find(|&v| v != previous && pairs[current][v] == 2)
                    .unwrap();
                previous = current;
                current = next;
            }
            for offset in 1..cycle.len() {
                let mut rotation = identity;
                for (i, &v) in cycle.iter().enumerate() {
                    rotation[v] = cycle[(i + offset) % cycle.len()];
                }
                constrain(formula, rotation);
            }
            for offset in 0..cycle.len() {
                let mut reflection = identity;
                for (i, &v) in cycle.iter().enumerate() {
                    reflection[v] = cycle[(cycle.len() + offset - i) % cycle.len()];
                }
                constrain(formula, reflection);
            }
            cycles.push(cycle);
        }
        for (i, first) in cycles.iter().enumerate() {
            for second in &cycles[i + 1..] {
                if first.len() != second.len() {
                    continue;
                }
                let mut exchange = identity;
                for (&a, &b) in first.iter().zip(second) {
                    exchange.swap(a, b);
                }
                constrain(formula, exchange);
            }
        }
    }
    for a in 0..ORDER {
        for b in a + 1..ORDER {
            let mut perm = identity;
            exchanged_pair(&mut perm, a, b, false);
            constrain(formula, perm);
            for c in a + 1..ORDER {
                if c == b {
                    continue;
                }
                for d in c + 1..ORDER {
                    if d == b {
                        continue;
                    }
                    let mut perm = identity;
                    perm.swap(a, b);
                    perm.swap(c, d);
                    constrain(formula, perm);
                }
            }
        }
    }
}

fn encode_obstruction(formula: &mut Formula, arcs: &Matrix, center: usize) {
    let outgoing: Vec<_> = (0..ORDER)
        .filter(|&u| arcs[center][u] != Formula::FALSE)
        .collect();
    let incoming: Vec<_> = (0..ORDER)
        .filter(|&u| arcs[u][center] != Formula::FALSE)
        .collect();
    let out_counts: Vec<_> = outgoing.iter().map(|&u| arcs[center][u]).collect();
    let in_counts: Vec<_> = incoming.iter().map(|&u| arcs[u][center]).collect();
    formula.exactly(&out_counts, 6);
    formula.exactly(&in_counts, 6);
    let in_side: Vec<_> = (0..incoming.len()).map(|_| formula.variable()).collect();
    let out_side: Vec<_> = (0..outgoing.len()).map(|_| formula.variable()).collect();
    let selected: Vec<_> = in_side.iter().chain(&out_side).copied().collect();
    formula.exactly(&selected, 7);
    for (&source, &left) in incoming.iter().zip(&in_side) {
        formula.clause([-left, arcs[source][center]]);
        for (&target, &right) in outgoing.iter().zip(&out_side) {
            if source != target {
                formula.clause([-left, -right, arcs[source][target]]);
            }
        }
    }
    for (&target, &right) in outgoing.iter().zip(&out_side) {
        formula.clause([-right, arcs[center][target]]);
    }
}

fn main() -> io::Result<()> {
    let args: Vec<_> = env::args().skip(1).collect();
    let support = args[0].parse().unwrap();
    let pairs = read_pairs(support, &args[1], &args[2]);
    let mut formula = Formula::new();
    let arcs = orientations(&mut formula, &pairs);

    if args.get(3).is_some_and(|mode| mode == "reverse") {
        let first_free = (0..ORDER)
            .find_map(|a| {
                ((a + 1)..ORDER)
                    .find(|&b| pairs[a][b] == 0)
                    .map(|b| arcs[a][b])
            })
            .unwrap();
        formula.clause([-first_free]);
    }
    let mode = args.get(4).map(String::as_str).unwrap_or("basic");
    order_special_vertices(&mut formula, &arcs, &pairs, mode);
    for center in 0..ORDER {
        encode_obstruction(&mut formula, &arcs, center);
    }
    formula.write(io::BufWriter::new(io::stdout().lock()))
}
