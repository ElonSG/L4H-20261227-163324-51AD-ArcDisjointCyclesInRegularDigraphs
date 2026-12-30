mod cnf_base;

use cnf_base::{Formula, Literal};
use std::{env, io};

const ORDER: usize = 13;
type Matrix = [[Literal; ORDER]; ORDER];
type Pairs = [[u8; ORDER]; ORDER];

fn read_pairs(support: usize, digons: &str, missing: &str) -> Pairs {
    let mut pairs = [[0; ORDER]; ORDER];
    for (list, color) in [(digons, 1), (missing, 2)] {
        for pair in list.split(',') {
            let (a, b) = pair.split_once('-').unwrap();
            let a = a.parse::<usize>().unwrap();
            let b = b.parse::<usize>().unwrap();
            assert!(a < b && b < support && pairs[a][b] == 0);
            pairs[a][b] = color;
            pairs[b][a] = color;
        }
    }
    for row in &pairs[..support] {
        let digons = row.iter().filter(|&&color| color == 1).count();
        let missing = row.iter().filter(|&&color| color == 2).count();
        assert!(digons > 0 && digons == missing);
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

fn order_ordinary_vertices(formula: &mut Formula, arcs: &Matrix, support: usize) {
    for first in support..ORDER - 1 {
        let second = first + 1;
        let keys = (0..support).map(|p| (arcs[first][p], arcs[second][p]));
        let tie = (Formula::TRUE, arcs[first][second]);
        lex_at_most(formula, keys.chain([tie]));
    }
}

fn shape_automorphisms(pairs: &Pairs, support: usize) -> Vec<[usize; ORDER]> {
    fn visit(
        pairs: &Pairs,
        support: usize,
        level: usize,
        used: u16,
        map: &mut [usize; ORDER],
        result: &mut Vec<[usize; ORDER]>,
    ) {
        if level == support {
            result.push(*map);
            return;
        }
        for target in 0..support {
            if used & (1 << target) == 0
                && (0..level).all(|i| pairs[i][level] == pairs[map[i]][target])
            {
                map[level] = target;
                visit(pairs, support, level + 1, used | (1 << target), map, result);
            }
        }
    }
    let mut result = Vec::new();
    visit(pairs, support, 0, 0, &mut [0; ORDER], &mut result);
    result
}

fn order_special_vertices(formula: &mut Formula, arcs: &Matrix, pairs: &Pairs, support: usize) {
    let edges: Vec<_> = (0..support)
        .flat_map(|a| (a + 1..support).map(move |b| (a, b)))
        .filter(|&(a, b)| pairs[a][b] == 0)
        .collect();
    for map in shape_automorphisms(pairs, support) {
        lex_at_most(
            formula,
            edges
                .iter()
                .map(|&(a, b)| (arcs[a][b], arcs[map[a]][map[b]])),
        );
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
    order_ordinary_vertices(&mut formula, &arcs, support);
    order_special_vertices(&mut formula, &arcs, &pairs, support);
    for center in 0..ORDER {
        encode_obstruction(&mut formula, &arcs, center);
    }
    formula.write(io::BufWriter::new(io::stdout().lock()))
}
