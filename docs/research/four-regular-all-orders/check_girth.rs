fn force_small_crossings(girth: usize) {
    let all = (1 << girth) - 1;
    for limit in 2..girth {
        for incoming in 1u16..=all {
            let available = all ^ incoming;
            let mut outgoing = available;
            while outgoing != 0 {
                let allowed = (0..girth).filter(|&a| incoming & (1 << a) != 0).all(|a| {
                    (0..girth)
                        .filter(|&b| outgoing & (1 << b) != 0)
                        .all(|b| (1..=limit).contains(&((b + girth - a) % girth)))
                });
                if allowed {
                    assert!(incoming.count_ones() + outgoing.count_ones() <= (limit + 1) as u32);
                }
                outgoing = (outgoing - 1) & available;
            }
        }
    }
}

fn max_crossings<const OUT: usize>(
    differences: [isize; OUT],
    distance: [[usize; OUT]; OUT],
    girth: usize,
) -> usize {
    let mut best = 0;
    let mixed_vertices = differences.iter().enumerate().fold(0, |bits, (i, diff)| {
        if diff.abs() <= 1 {
            bits | (1 << i)
        } else {
            bits
        }
    });
    for bits in 0..1 << OUT {
        if bits & !mixed_vertices != 0 {
            continue;
        }
        let mut into = [0; OUT];
        let mut out = [0; OUT];
        for i in 0..OUT {
            let diff = differences[i];
            into[i] = diff.max(0) as usize;
            out[i] = (-diff).max(0) as usize;
            if (bits >> i) & 1 == 1 {
                into[i] += 1;
                out[i] += 1;
            }
        }
        let admissible = (0..OUT).all(|a| {
            (0..OUT).all(|b| {
                distance[a][b] + 2 >= girth
                    || into[a] == 0
                    || out[b] == 0
                    || into[a] + out[b] <= distance[a][b] + 3
            })
        });
        if admissible {
            let size = into.iter().sum::<usize>() + out.iter().sum::<usize>();
            best = best.max(size);
        }
    }
    best
}

fn check<const OUT: usize>(girth: usize, target: usize) {
    force_small_crossings(girth);
    let pairs = (0..OUT)
        .flat_map(|a| (a + 1..OUT).map(move |b| (a, b)))
        .collect::<Vec<_>>();
    let mut bound = 0;
    let mut count = 0;
    for dag in 0u32..1 << pairs.len() {
        let mut diff = [0isize; OUT];
        let mut distance = [[girth; OUT]; OUT];
        for (vertex, row) in distance.iter_mut().enumerate() {
            row[vertex] = 0;
        }
        for (i, &(a, b)) in pairs.iter().enumerate() {
            if (dag >> i) & 1 == 1 {
                diff[a] += 1;
                diff[b] -= 1;
                distance[a][b] = 1;
            }
        }
        for middle in 0..OUT {
            for a in 0..OUT {
                for b in 0..OUT {
                    distance[a][b] = distance[a][b].min(distance[a][middle] + distance[middle][b]);
                }
            }
        }
        let internal = girth + dag.count_ones() as usize;
        let crossings = max_crossings(diff, distance, girth);
        let candidate = internal + crossings;
        if candidate > bound {
            bound = candidate;
            count = 1;
        } else if candidate == bound {
            count += 1;
        }
    }
    println!(
        "girth={girth}, topologically ordered DAGs: {}",
        1 << pairs.len()
    );
    println!("bound on all original arcs: {bound}, tied DAGs {count}");
    assert!(bound < target);
}

fn main() {
    for (order, threshold) in [(16, 42), (17, 44), (18, 47)] {
        println!("Order {order}, with a target of {threshold} arcs");
        check::<7>(order - 7, threshold);
        check::<6>(order - 6, threshold);
        check::<5>(order - 5, threshold);
    }
}
