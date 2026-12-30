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
    minimum_crossings: usize,
) -> (usize, Vec<([usize; OUT], [usize; OUT])>) {
    let mut best = 0;
    let mut witnesses = Vec::new();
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
            if size >= minimum_crossings {
                witnesses.push((into, out));
            }
        }
    }
    (best, witnesses)
}

fn realize<const OUT: usize>(
    into: [usize; OUT],
    out: [usize; OUT],
    distance: [[usize; OUT]; OUT],
    girth: usize,
) -> bool {
    let all = (1u16 << girth) - 1;
    let options = (0..OUT)
        .map(|i| {
            let mut pairs = Vec::new();
            for a in 0..=all {
                if a.count_ones() as usize != into[i] {
                    continue;
                }
                for b in 0..=all {
                    if b.count_ones() as usize == out[i] && compatible(a, b, 0, girth) {
                        pairs.push((a, b));
                    }
                }
            }
            pairs
        })
        .collect::<Vec<_>>();
    fn compatible(a: u16, b: u16, steps: usize, girth: usize) -> bool {
        steps + 2 >= girth
            || (0..girth).all(|x| {
                a & (1 << x) == 0
                    || (0..girth).all(|y| {
                        b & (1 << y) == 0 || (1..=steps + 2).contains(&((y + girth - x) % girth))
                    })
            })
    }
    fn extend<const OUT: usize>(
        options: &[Vec<(u16, u16)>],
        distance: &[[usize; OUT]; OUT],
        chosen: &mut Vec<(u16, u16)>,
        girth: usize,
    ) -> bool {
        let i = chosen.len();
        if i == OUT {
            return (0..girth).all(|x| {
                chosen.iter().filter(|&&(a, _)| a & (1 << x) != 0).count()
                    == chosen.iter().filter(|&&(_, b)| b & (1 << x) != 0).count()
            });
        }
        for &(a, b) in &options[i] {
            if chosen.iter().enumerate().all(|(j, &(p, q))| {
                compatible(a, q, distance[i][j], girth) && compatible(p, b, distance[j][i], girth)
            }) {
                chosen.push((a, b));
                if extend(options, distance, chosen, girth) {
                    return true;
                }
                chosen.pop();
            }
        }
        false
    }
    extend(&options, &distance, &mut Vec::new(), girth)
}

fn check<const OUT: usize>(girth: usize, target: usize) {
    force_small_crossings(girth);
    let pairs = (0..OUT)
        .flat_map(|a| (a + 1..OUT).map(move |b| (a, b)))
        .collect::<Vec<_>>();
    let mut bound = 0;
    let mut count = 0;
    let mut checked_shapes = 0;
    let mut checked_sizes = 0;
    let mut realizable = 0;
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
        let (crossings, witnesses) = max_crossings(diff, distance, girth, target - internal);
        let candidate = internal + crossings;
        if candidate >= target {
            checked_shapes += 1;
            checked_sizes += witnesses.len();
            if witnesses
                .iter()
                .any(|&(into, out)| realize(into, out, distance, girth))
            {
                realizable += 1;
            }
        }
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
    println!(
        "target={target}, outside graphs tried exactly={checked_shapes}, crossing size pairs tried exactly={checked_sizes}, realized graphs={realizable}"
    );
    assert_eq!(realizable, 0);
}

fn main() {
    check::<7>(6, 31);
    check::<6>(7, 31);
    check::<5>(8, 31);
    check_cyclic_six_exterior();
}

fn check_cyclic_six_exterior() {
    let mut candidates = 0;
    for cycle_length in 6..=7 {
        let free = if cycle_length == 6 { 6 } else { 0 };
        for mut direction in 0usize..3usize.pow(free) {
            let mut distance = [[7; 7]; 7];
            let mut diff = [0isize; 7];
            let mut arcs = cycle_length;
            for (v, row) in distance.iter_mut().enumerate() {
                row[v] = 0;
                if v < cycle_length {
                    row[(v + 1) % cycle_length] = 1;
                }
            }
            for v in 0..free as usize {
                let edge = match direction % 3 {
                    0 => None,
                    1 => Some((v, 6)),
                    _ => Some((6, v)),
                };
                direction /= 3;
                if let Some((tail, head)) = edge {
                    arcs += 1;
                    diff[tail] += 1;
                    diff[head] -= 1;
                    distance[tail][head] = 1;
                }
            }
            for v in 0..7 {
                for a in 0..7 {
                    for b in 0..7 {
                        distance[a][b] = distance[a][b].min(distance[a][v] + distance[v][b]);
                    }
                }
            }
            let shortest_external = (0..7)
                .flat_map(|a| (0..7).map(move |b| (a, b)))
                .filter(|&(a, b)| distance[a][b] == 1)
                .map(|(a, b)| 1 + distance[b][a])
                .min()
                .unwrap();
            if shortest_external < 6 {
                continue;
            }
            let (_, sizes) = max_crossings(diff, distance, 6, 31 - 6 - arcs);
            if sizes.iter().any(|&(a, b)| realize(a, b, distance, 6)) {
                candidates += 1;
            }
        }
    }
    println!("cyclic exteriors at girth 6, 730 patterns, realized graphs={candidates}");
    assert_eq!(candidates, 0);
}
