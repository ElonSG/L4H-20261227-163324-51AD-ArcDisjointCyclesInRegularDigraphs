use std::env;
use std::io::{self, Write};

const ORDER: usize = 13;
type Literal = i32;
type Matrix = [[Literal; ORDER]; ORDER];

struct Formula {
    variables: Literal,
    clauses: Vec<Vec<Literal>>,
}

impl Formula {
    fn new() -> Self {
        Self {
            variables: 1,
            clauses: vec![vec![1]],
        }
    }

    const TRUE: Literal = 1;
    const FALSE: Literal = -1;

    fn variable(&mut self) -> Literal {
        self.variables += 1;
        self.variables
    }

    fn clause(&mut self, literals: impl IntoIterator<Item = Literal>) {
        let literals: Vec<_> = literals.into_iter().collect();
        if !literals.contains(&Self::TRUE) {
            self.clauses.push(
                literals
                    .into_iter()
                    .filter(|&lit| lit != Self::FALSE)
                    .collect(),
            );
        }
    }

    fn exactly(&mut self, literals: &[Literal], count: usize) {
        let mut previous = vec![Self::FALSE; count + 2];
        previous[0] = Self::TRUE;
        for &input in literals {
            let mut next = vec![Self::TRUE];
            for k in 1..previous.len() {
                let result = self.variable();
                // Now at least k means previously at least k, or input and previously at least k-1.
                self.clause([-previous[k], result]);
                self.clause([-input, -previous[k - 1], result]);
                self.clause([-result, previous[k], input]);
                self.clause([-result, previous[k], previous[k - 1]]);
                next.push(result);
            }
            previous = next;
        }
        self.clause([previous[count]]);
        self.clause([-previous[count + 1]]);
    }

    fn write(self, mut output: impl Write) -> io::Result<()> {
        writeln!(output, "p cnf {} {}", self.variables, self.clauses.len())?;
        for clause in self.clauses {
            for literal in clause {
                write!(output, "{} ", literal)?;
            }
            writeln!(output, "0")?;
        }
        output.flush()
    }
}

fn missing_pairs(lengths: &[usize]) -> [[bool; ORDER]; ORDER] {
    assert_eq!(lengths.iter().sum::<usize>(), ORDER);
    assert!(lengths.iter().all(|&length| length >= 3));
    let mut missing = [[false; ORDER]; ORDER];
    let mut start = 0;
    for &length in lengths {
        for offset in 0..length {
            let from = start + offset;
            let to = start + (offset + 1) % length;
            missing[from][to] = true;
            missing[to][from] = true;
        }
        start += length;
    }
    missing
}

fn orientations(formula: &mut Formula, missing: [[bool; ORDER]; ORDER]) -> Matrix {
    let mut arcs = [[Formula::FALSE; ORDER]; ORDER];
    for from in 0..ORDER {
        for to in from + 1..ORDER {
            if !missing[from][to] {
                let variable = formula.variable();
                arcs[from][to] = variable;
                arcs[to][from] = -variable;
            }
        }
    }
    arcs
}

fn main() -> io::Result<()> {
    let lengths: Vec<usize> = env::args()
        .skip(1)
        .map(|arg| arg.parse().unwrap())
        .collect();
    let mut formula = Formula::new();
    let arcs = orientations(&mut formula, missing_pairs(&lengths));
    for center in 0..ORDER {
        let neighbors: Vec<_> = (0..ORDER)
            .filter(|&point| arcs[center][point] != Formula::FALSE)
            .collect();
        let outgoing: Vec<_> = neighbors.iter().map(|&point| arcs[center][point]).collect();
        assert_eq!(outgoing.len(), 10);
        formula.exactly(&outgoing, 5);
        let in_side: Vec<_> = (0..neighbors.len()).map(|_| formula.variable()).collect();
        let out_side: Vec<_> = (0..neighbors.len()).map(|_| formula.variable()).collect();
        let selected: Vec<_> = in_side.iter().chain(&out_side).copied().collect();
        formula.exactly(&selected, 6);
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
