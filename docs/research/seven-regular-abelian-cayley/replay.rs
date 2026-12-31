use std::collections::BTreeSet;
use std::time::Instant;

type Arc = (usize, usize);

fn add(mut a: usize, mut b: usize, factors: &[usize]) -> usize {
    let mut result = 0;
    let mut place = 1;
    for &factor in factors {
        result += place * ((a % factor + b % factor) % factor);
        a /= factor;
        b /= factor;
        place *= factor;
    }
    result
}

fn group_arcs(factors: &[usize], steps: &[usize]) -> BTreeSet<Arc> {
    let order = factors.iter().product();
    (0..order)
        .flat_map(|tail| {
            steps
                .iter()
                .map(move |&step| (tail, add(tail, step, factors)))
        })
        .collect()
}

fn digon_count(arcs: &BTreeSet<Arc>) -> usize {
    arcs.iter()
        .filter(|&&(a, b)| a < b && arcs.contains(&(b, a)))
        .count()
}

fn test_packing(arcs: &BTreeSet<Arc>, packing: &[Vec<usize>]) -> usize {
    let mut used = BTreeSet::new();
    for cycle in packing {
        assert!(cycle.len() >= 2);
        assert_eq!(
            cycle.iter().copied().collect::<BTreeSet<_>>().len(),
            cycle.len()
        );
        for i in 0..cycle.len() {
            let edge = (cycle[i], cycle[(i + 1) % cycle.len()]);
            assert!(arcs.contains(&edge));
            assert!(used.insert(edge));
        }
    }
    used.len()
}

fn append_digons(packing: &mut Vec<Vec<usize>>, arcs: &BTreeSet<Arc>) {
    packing.extend(
        arcs.iter()
            .filter_map(|&(a, b)| (a < b && arcs.contains(&(b, a))).then_some(vec![a, b])),
    );
}

fn find_matching(rows: &[u8], used: u8, output: &mut Vec<usize>) -> bool {
    let Some((&row, rest)) = rows.split_first() else {
        return true;
    };
    let mut available = row & !used;
    while available != 0 {
        let col = available.trailing_zeros() as usize;
        let bit = 1 << col;
        output.push(col);
        if find_matching(rest, used | bit, output) {
            return true;
        }
        output.pop();
        available &= !bit;
    }
    false
}

fn match_seven(factors: &[usize], steps: &[usize], membership: u32) -> bool {
    let rows: Vec<u8> = steps
        .iter()
        .map(|&a| {
            steps.iter().enumerate().fold(0, |row, (col, &b)| {
                let sum = add(a, b, factors);
                if sum != 0 && membership & (1 << (sum - 1)) == 0 {
                    row | (1 << col)
                } else {
                    row
                }
            })
        })
        .collect();
    find_matching(&rows, 0, &mut Vec::new())
}

fn scan_seven(factors: &[usize]) -> usize {
    let order = factors.iter().product::<usize>();
    let inverses: Vec<usize> = (0..order)
        .map(|a| (0..order).find(|&b| add(a, b, factors) == 0).unwrap())
        .collect();
    let mut counts = [0; 5];
    for mask in (0u32..(1 << (order - 1))).filter(|mask| mask.count_ones() == 7) {
        let steps: Vec<usize> = (1..order).filter(|&a| mask & (1 << (a - 1)) != 0).collect();
        let opposite = steps
            .iter()
            .filter(|&&a| steps.contains(&inverses[a]))
            .count();
        if match_seven(factors, &steps, mask) {
            counts[0] += 1;
            continue;
        }
        assert_ne!(opposite, 0);
        assert_eq!(order * opposite % 2, 0);
        if order * opposite / 2 >= 28 {
            counts[1] += 1;
            continue;
        }
        let mut steps_zero = vec![0];
        steps_zero.extend(&steps);
        let stabilizer_order = steps_zero
            .iter()
            .filter(|&&s| {
                steps_zero
                    .iter()
                    .all(|&t| steps_zero.contains(&add(s, t, factors)))
            })
            .count();
        match stabilizer_order {
            2 => counts[2] += 1,
            4 => counts[3] += 1,
            _ => {
                assert_eq!((order, opposite), (10, 5));
                counts[4] += 1;
            }
        }
    }
    let total = counts.iter().sum();
    println!("{factors:?}: {total} step sets, split/digons/2-block/4-block/order-10 = {counts:?}");
    total
}

fn lift_block_cycles(h: usize, quotient: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let mut result = Vec::new();
    for cycle in quotient {
        for a in 0..h {
            for b in 0..h {
                let lift = cycle
                    .iter()
                    .enumerate()
                    .map(|(i, &v)| {
                        let label = if i % 2 == 1 {
                            b
                        } else if i + 1 == cycle.len() {
                            (a + b) % h
                        } else {
                            a
                        };
                        v * h + label
                    })
                    .collect();
                result.push(lift);
            }
        }
    }
    result
}

fn block_example(
    h: usize,
    order: usize,
    steps: &[usize],
    quotient: &[Vec<usize>],
    expected: usize,
) {
    let mut generators: Vec<usize> = (1..h).collect();
    for &step in steps {
        generators.extend(step * h..(step + 1) * h);
    }
    let arcs = group_arcs(&[h, order], &generators);
    assert_eq!(arcs.len(), 7 * h * order);
    let mut packing = lift_block_cycles(h, quotient);
    assert_eq!(packing.len(), h * h * quotient.len());
    let block_arcs = arcs
        .iter()
        .filter(|&&(u, v)| u / h == v / h)
        .copied()
        .collect();
    append_digons(&mut packing, &block_arcs);
    assert_eq!(packing.len(), expected);
    println!(
        "order {} block {h}: {} cycles, {} distinct arcs",
        h * order,
        packing.len(),
        test_packing(&arcs, &packing)
    );
}

fn prime_split_example() {
    let steps = [1, 2, 3, 4, 8, 9, 16];
    let graph = group_arcs(&[17], &steps);
    let incoming: Vec<usize> = (1..17).filter(|&u| graph.contains(&(u, 0))).collect();
    let outgoing: Vec<usize> = (1..17).filter(|&v| graph.contains(&(0, v))).collect();
    let rows: Vec<u8> = incoming
        .iter()
        .map(|&u| {
            outgoing.iter().enumerate().fold(0, |row, (j, &v)| {
                if u != v && !graph.contains(&(u, v)) {
                    row | (1 << j)
                } else {
                    row
                }
            })
        })
        .collect();
    let mut matching = Vec::new();
    assert_eq!((incoming.len(), outgoing.len()), (7, 7));
    assert!(find_matching(&rows, 0, &mut matching));
    let mut smaller: BTreeSet<Arc> = graph
        .iter()
        .filter(|&&(u, v)| u != 0 && v != 0)
        .copied()
        .collect();
    let pairs: Vec<Arc> = incoming
        .into_iter()
        .zip(matching.into_iter().map(|j| outgoing[j]))
        .collect();
    for &(u, v) in &pairs {
        assert!(u != v && !graph.contains(&(u, v)) && smaller.insert((u, v)));
    }
    for u in 1..17 {
        assert_eq!(smaller.iter().filter(|&&(a, _)| a == u).count(), 7);
        assert_eq!(smaller.iter().filter(|&&(_, b)| b == u).count(), 7);
    }
    println!("order 17 mixed-step split: {pairs:?}");
}

fn main() {
    let start = Instant::now();
    let mut tested = 0;
    for order in 8..=18 {
        tested += scan_seven(&[order]);
    }
    for factors in [&[2, 8][..], &[4, 4], &[2, 2, 2, 2], &[3, 6]] {
        tested += scan_seven(factors);
    }
    prime_split_example();
    let quotient_c8 = vec![
        vec![0, 2, 5],
        vec![0, 3, 6],
        vec![1, 4, 6],
        vec![2, 4, 7],
        vec![1, 3, 5, 7],
        vec![0, 1, 2, 3, 4, 5, 6, 7],
    ];
    block_example(2, 8, &[1, 2, 3], &quotient_c8, 32);
    block_example(4, 5, &[1], &[vec![0, 1, 2, 3, 4]], 46);
    let arcs = group_arcs(&[10], &[1, 2, 3, 4, 5, 6, 8]);
    assert_eq!(digon_count(&arcs), 25);
    let mut packing = vec![vec![0, 1, 4, 7], vec![0, 3, 6, 9], vec![1, 2, 5, 8]];
    append_digons(&mut packing, &arcs);
    assert_eq!(packing.len(), 28);
    println!(
        "order 10 subgroup 5: {} cycles, {} distinct arcs",
        packing.len(),
        test_packing(&arcs, &packing)
    );
    println!(
        "complete: {tested} step sets, elapsed={:?}",
        start.elapsed()
    );
}
