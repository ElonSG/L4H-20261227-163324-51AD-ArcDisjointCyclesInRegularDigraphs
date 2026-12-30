fn crossing_data<const OUT: usize>(
    outgoing: [usize; OUT],
    incoming: [usize; OUT],
) -> Option<([usize; OUT], [usize; OUT], u16, usize)> {
    let mut enter = [0; OUT];
    let mut leave = [0; OUT];
    let mut can_mix = 0;
    let mut cross_total = 0;
    for v in 0..OUT {
        let degree = outgoing[v].max(incoming[v]);
        if degree > 5 {
            return None;
        }
        enter[v] = outgoing[v].saturating_sub(incoming[v]);
        leave[v] = incoming[v].saturating_sub(outgoing[v]);
        cross_total += enter[v] + leave[v];
        if degree < 5 && outgoing[v].abs_diff(incoming[v]) <= 1 {
            cross_total += 2;
            can_mix |= 1 << v;
        }
    }
    Some((enter, leave, can_mix, cross_total))
}

fn can_exceed<const OUT: usize>(
    mask: u32,
    edges: &[(usize, usize)],
    enter: [usize; OUT],
    leave: [usize; OUT],
    can_mix: u16,
    cross_above: usize,
    girth: usize,
) -> bool {
    let mut distance = [[girth; OUT]; OUT];
    for (i, row) in distance.iter_mut().enumerate() {
        row[i] = 0;
    }
    for (index, &(a, b)) in edges.iter().enumerate() {
        if mask & (1 << index) != 0 {
            distance[a][b] = 1;
        }
    }
    for k in 0..OUT {
        for a in 0..k {
            for b in k + 1..OUT {
                distance[a][b] = distance[a][b].min(distance[a][k] + distance[k][b]);
            }
        }
    }
    let base_count = enter.iter().sum::<usize>() + leave.iter().sum::<usize>();
    let mut mix = can_mix;
    loop {
        let candidate = base_count + 2 * mix.count_ones() as usize;
        let crosses = |counts: &[usize; OUT], v| counts[v] + ((mix >> v) & 1) as usize;
        if candidate > cross_above
            && (0..OUT).all(|a| {
                (a..OUT).all(|b| {
                    let entering = crosses(&enter, a);
                    let leaving = crosses(&leave, b);
                    distance[a][b] + 2 >= girth
                        || entering == 0
                        || leaving == 0
                        || entering + leaving <= distance[a][b] + 3
                })
            })
        {
            return true;
        }
        if mix == 0 {
            return false;
        }
        mix = (mix - 1) & can_mix;
    }
}

fn check<const OUT: usize>(girth: usize, bound: usize) {
    let pairs: Vec<_> = (0..OUT)
        .flat_map(|a| (a + 1..OUT).map(move |b| (a, b)))
        .collect();
    let mut incoming = [0; OUT];
    let mut outgoing = [0; OUT];
    let mut edge_count = 0;
    let mut gray = 0;
    let mut expanded = 0;
    let count = 1u32 << pairs.len();
    for index in 0..count {
        if index != 0 {
            let bit = index.trailing_zeros() as usize;
            gray ^= 1 << bit;
            let (a, b) = pairs[bit];
            if gray & (1 << bit) == 0 {
                outgoing[a] -= 1;
                incoming[b] -= 1;
                edge_count -= 1;
            } else {
                outgoing[a] += 1;
                incoming[b] += 1;
                edge_count += 1;
            }
        }
        let Some((enter, leave, mix, upper)) = crossing_data(outgoing, incoming) else {
            continue;
        };
        if edge_count + upper <= bound {
            continue;
        }
        expanded += 1;
        assert!(edge_count <= bound);
        assert!(
            !can_exceed(gray, &pairs, enter, leave, mix, bound - edge_count, girth),
            "order of exterior {OUT}, girth {girth}, compatible exterior mask {gray}"
        );
    }
    println!("exterior={OUT} girth={girth} bound={bound} labeled={count} expanded={expanded}");
}

fn main() {
    check::<5>(13, 20);
    check::<6>(12, 26);
    check::<7>(11, 33);
    check::<8>(8, 40);
    check::<8>(9, 40);
    check::<8>(10, 40);
}
