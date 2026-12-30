use std::collections::BTreeSet;

fn pack(degree: usize) -> Vec<Vec<usize>> {
    let order = 2 * degree;
    let mut cycles = Vec::new();
    for a in 0..degree {
        cycles.push(vec![a, a + degree]);
    }
    for a in 0..order {
        cycles.push(vec![a, (a + 1) % order, (a + degree - 1) % order]);
    }
    for parity in 0..2 {
        cycles.push((0..degree).map(|j| 2 * j + parity).collect());
    }
    for shift in 3..=degree - 3 {
        let partner = degree - shift;
        if shift < partner {
            for a in 0..degree {
                cycles.push(vec![a, a + shift, a + degree, (a + degree + shift) % order]);
            }
        } else if shift == partner {
            for a in 0..shift {
                cycles.push((0..4).map(|j| a + j * shift).collect());
            }
        }
    }
    cycles
}

fn check(degree: usize) -> [usize; 4] {
    let order = 2 * degree;
    let offsets = (1..=degree - 2)
        .chain([degree, degree + 1])
        .collect::<Vec<_>>();
    let graph = (0..order)
        .flat_map(|v| offsets.iter().map(move |s| (v, (v + s) % order)))
        .collect::<BTreeSet<_>>();
    let total_weight: usize = graph.iter().map(|&(a, b)| (b + order - a) % order).sum();
    let mut remaining = graph.clone();
    let mut sizes = [0; 4];
    let cycles = pack(degree);
    for vertices in &cycles {
        assert!(vertices.len() >= 2);
        let distinct = vertices.iter().collect::<BTreeSet<_>>();
        assert_eq!(distinct.len(), vertices.len());
        let mut weight = 0;
        for (&a, &b) in vertices
            .iter()
            .zip(vertices.iter().cycle().skip(1))
            .take(vertices.len())
        {
            assert!(remaining.remove(&(a, b)));
            weight += (b + order - a) % order;
        }
        assert_eq!(weight, order);
        match vertices.len() {
            2 => sizes[0] += 1,
            3 => sizes[1] += 1,
            4 => sizes[2] += 1,
            n if n == degree => sizes[3] += 1,
            n => panic!("unexpected cycle length {n}"),
        }
    }
    assert!(remaining.is_empty());
    assert_eq!(cycles.len(), degree * (degree + 1) / 2 + 2);
    assert_eq!(graph.len(), order * degree);
    assert_eq!(total_weight, order * cycles.len());
    sizes
}

fn main() {
    for degree in 6..=128 {
        let [digons, triangles, fours, long] = check(degree);
        if degree <= 9 {
            println!(
                "d={degree}: {digons} digons, {triangles} triangles, {fours} four-cycles, {long} cycles of length {degree}"
            );
        }
    }
    println!("verified all original arcs exactly once for each degree 6 through 128");
}
