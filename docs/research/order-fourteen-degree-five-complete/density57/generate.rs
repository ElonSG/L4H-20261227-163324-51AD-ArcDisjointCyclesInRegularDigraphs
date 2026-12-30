mod cnf_base;
use cnf_base::Formula;
use std::io;
const N: usize = 14;
fn main() -> io::Result<()> {
    let mut f = Formula::new();
    let mut arcs = [[Formula::FALSE; N]; N];
    for a in 0..N {
        for b in a + 1..N {
            let forward = f.variable();
            let backward = f.variable();
            arcs[a][b] = forward;
            arcs[b][a] = backward;
            f.clause([-forward, -backward]);
        }
    }
    // Vertex 0 has degree five. Neighbors 1..5 are incoming, 6..10 outgoing.
    for x in 1..N {
        let (i, o) = match x {
            1..=5 => (true, false),
            6..=10 => (false, true),
            _ => (false, false),
        };
        f.clause([if i { arcs[x][0] } else { -arcs[x][0] }]);
        f.clause([if o { arcs[0][x] } else { -arcs[0][x] }]);
    }
    for a in 0..N {
        for b in a + 1..N {
            for c in b + 1..N {
                f.clause([-arcs[a][b], -arcs[b][c], -arcs[c][a]]);
                f.clause([-arcs[b][a], -arcs[c][b], -arcs[a][c]]);
            }
        }
    }
    for a in 0..N {
        let outgoing: Vec<_> = arcs[a]
            .iter()
            .copied()
            .filter(|&l| l != Formula::FALSE)
            .collect();
        let incoming: Vec<_> = (0..N)
            .map(|b| arcs[b][a])
            .filter(|&l| l != Formula::FALSE)
            .collect();
        let out = f.prefix_counts(&outgoing, 6);
        let into = f.prefix_counts(&incoming, 6);
        f.clause([-out[6]]);
        f.clause([-into[6]]);
        for k in 1..=5 {
            f.clause([-out[k], into[k]]);
            f.clause([-into[k], out[k]]);
        }
    }
    let all: Vec<_> = arcs
        .into_iter()
        .flatten()
        .filter(|&lit| lit != Formula::FALSE)
        .collect();
    let count = f.prefix_counts(&all, 57);
    f.clause([count[57]]);
    f.write(io::BufWriter::new(io::stdout().lock()))?;
    Ok(())
}
