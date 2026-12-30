#[path = "../order-thirteen-degree-six/cnf_base.rs"]
mod cnf_base;

use cnf_base::Formula;
use std::io;
const N: usize = 14;

fn main() -> io::Result<()> {
    let mut formula = Formula::new();
    let mut arcs = [[Formula::FALSE; N]; N];
    for a in 0..N {
        for b in a + 1..N {
            if a / 2 != b / 2 {
                let variable = formula.variable();
                arcs[a][b] = variable;
                arcs[b][a] = -variable;
            }
        }
    }
    order_matching_pairs(&mut formula, &arcs);
    for center in 0..N {
        let neighbors: Vec<_> = (0..N)
            .filter(|&point| arcs[center][point] != Formula::FALSE)
            .collect();
        let outgoing: Vec<_> = neighbors.iter().map(|&point| arcs[center][point]).collect();
        assert_eq!(outgoing.len(), 12);
        formula.exactly(&outgoing, 6);
        let in_side: Vec<_> = (0..neighbors.len()).map(|_| formula.variable()).collect();
        let out_side: Vec<_> = (0..neighbors.len()).map(|_| formula.variable()).collect();
        let selected: Vec<_> = in_side.iter().chain(&out_side).copied().collect();
        formula.exactly(&selected, 7);
        for (i, &from) in neighbors.iter().enumerate() {
            formula.clause([-in_side[i], arcs[from][center]]);
            formula.clause([-out_side[i], arcs[center][from]]);
            for (j, &to) in neighbors.iter().enumerate() {
                formula.clause([-in_side[i], -out_side[j], arcs[from][to]]);
            }
        }
    }
    formula.write(io::BufWriter::new(io::stdout().lock()))
}

fn lex_at_most(formula: &mut Formula, positions: impl IntoIterator<Item = (i32, i32)>) {
    let mut prefix_equal = Formula::TRUE;
    for (left, right) in positions {
        if left == right {
            continue;
        }
        formula.clause([-prefix_equal, -left, right]);
        if left == -right {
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

fn order_matching_pairs(formula: &mut Formula, arcs: &[[i32; N]; N]) {
    let coordinates: Vec<_> = (0..N)
        .flat_map(|a| {
            (a + 1..N)
                .filter(move |&b| a / 2 != b / 2)
                .map(move |b| (a, b))
        })
        .collect();
    for pair in 0..N / 2 {
        let mut permutation: [usize; N] = std::array::from_fn(|i| i);
        permutation.swap(2 * pair, 2 * pair + 1);
        lex_at_most(
            formula,
            coordinates
                .iter()
                .map(|&(a, b)| (arcs[a][b], arcs[permutation[a]][permutation[b]])),
        );
    }
    for first in 0..N / 2 {
        for second in first + 1..N / 2 {
            for swap_first in 0..2 {
                for swap_second in 0..2 {
                    let mut permutation: [usize; N] = std::array::from_fn(|i| i);
                    for bit in 0..2 {
                        permutation[2 * first + bit] = 2 * second + (bit ^ swap_first);
                        permutation[2 * second + bit] = 2 * first + (bit ^ swap_second);
                    }
                    lex_at_most(
                        formula,
                        coordinates
                            .iter()
                            .map(|&(a, b)| (arcs[a][b], arcs[permutation[a]][permutation[b]])),
                    );
                }
            }
        }
    }
}
