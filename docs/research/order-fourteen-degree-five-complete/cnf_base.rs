use std::io::{self, Write};

pub type Literal = i32;

pub struct Formula {
    variables: Literal,
    clauses: Vec<Vec<Literal>>,
}

impl Formula {
    pub fn new() -> Self {
        Self {
            variables: 1,
            clauses: vec![vec![1]],
        }
    }

    pub const TRUE: Literal = 1;
    pub const FALSE: Literal = -1;

    pub fn variable(&mut self) -> Literal {
        self.variables += 1;
        self.variables
    }

    pub fn clause(&mut self, literals: impl IntoIterator<Item = Literal>) {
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

    pub fn exactly(&mut self, literals: &[Literal], count: usize) {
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

    pub fn write(self, mut output: impl Write) -> io::Result<()> {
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
