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
    let base_into = differences.map(|d| d.max(0) as usize);
    let base_out = differences.map(|d| (-d).max(0) as usize);
    let base_size = differences.iter().map(|d| d.unsigned_abs()).sum::<usize>();
    let mut optional = differences.iter().enumerate().fold(0usize, |bits, (i, d)| {
        bits | (usize::from(d.unsigned_abs() <= 1) << i)
    });
    let mut conflicts = [0; OUT];
    for a in 0..OUT {
        for b in 0..OUT {
            let length = distance[a][b] + 2;
            if length >= girth {
                continue;
            }
            let limit = length + 1;
            let admissible = |incoming, outgoing| {
                incoming == 0 || outgoing == 0 || incoming + outgoing <= limit
            };
            let into = base_into[a];
            let out = base_out[b];
            if !admissible(into, out) {
                return (0, Vec::new());
            }
            if a == b {
                if !admissible(into + 1, out + 1) {
                    optional &= !(1 << a);
                }
            } else {
                if !admissible(into + 1, out) {
                    optional &= !(1 << a);
                }
                if !admissible(into, out + 1) {
                    optional &= !(1 << b);
                }
                if !admissible(into + 1, out + 1) {
                    conflicts[a] |= 1 << b;
                    conflicts[b] |= 1 << a;
                }
            }
        }
    }

    let mut witnesses = Vec::new();
    let mut best = 0;
    let mut subset = optional;
    loop {
        let mut unchecked = subset;
        let mut valid = true;
        while unchecked != 0 {
            let i = unchecked.trailing_zeros() as usize;
            unchecked &= unchecked - 1;
            if conflicts[i] & unchecked != 0 {
                valid = false;
                break;
            }
        }
        if valid {
            let size = base_size + 2 * subset.count_ones() as usize;
            best = best.max(size);
            if size >= minimum_crossings {
                let mut into = base_into;
                let mut out = base_out;
                for i in 0..OUT {
                    let extra = (subset >> i) & 1;
                    into[i] += extra;
                    out[i] += extra;
                }
                witnesses.push((into, out));
            }
        }
        if subset == 0 {
            break;
        }
        subset = (subset - 1) & optional;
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
    check::<7>(8, 38);
}
