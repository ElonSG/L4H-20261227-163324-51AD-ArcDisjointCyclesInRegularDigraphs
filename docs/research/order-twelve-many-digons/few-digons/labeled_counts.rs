use std::collections::HashMap;

type Pair = (u8, u8);
type Memo = HashMap<Vec<Pair>, u64>;

fn orientations(mut quotas: Vec<Pair>, memo: &mut Memo) -> u64 {
    for quota in &mut quotas {
        if quota.0 > quota.1 {
            *quota = (quota.1, quota.0);
        }
    }
    quotas.sort_unstable();
    if quotas.len() == 1 {
        return u64::from(quotas[0] == (0, 0));
    }
    if let Some(&known) = memo.get(&quotas) {
        return known;
    }
    let slots = 2 * (quotas.len() as u8 - 2);
    let mut total = 0;
    fn choose(
        quotas: &[Pair],
        current: Pair,
        remaining: &mut Vec<Pair>,
        slots: u8,
        memo: &mut Memo,
        total: &mut u64,
    ) {
        let index = remaining.len();
        if index == quotas.len() {
            if current == (0, 0) {
                *total += orientations(remaining.clone(), memo);
            }
            return;
        }
        let (a, b) = quotas[index];
        for block in 0u8..16 {
            let from_current = (
                (block & 3).count_ones() as u8,
                (block >> 2).count_ones() as u8,
            );
            let from_future = (
                2 - (block & 5).count_ones() as u8,
                2 - (block & 10).count_ones() as u8,
            );
            let Some(next_left) = current.0.checked_sub(from_current.0) else {
                continue;
            };
            let Some(next_right) = current.1.checked_sub(from_current.1) else {
                continue;
            };
            let Some(future_left) = a.checked_sub(from_future.0) else {
                continue;
            };
            let Some(future_right) = b.checked_sub(from_future.1) else {
                continue;
            };
            if future_left > slots || future_right > slots {
                continue;
            }
            let possible = 2 * (quotas.len() - index - 1) as u8;
            if next_left > possible || next_right > possible {
                continue;
            }
            remaining.push((future_left, future_right));
            choose(
                quotas,
                (next_left, next_right),
                remaining,
                slots,
                memo,
                total,
            );
            remaining.pop();
        }
    }
    choose(
        &quotas[1..],
        quotas[0],
        &mut Vec::new(),
        slots,
        memo,
        &mut total,
    );
    memo.insert(quotas, total);
    total
}

fn orientations_with_one_digon(memo: &mut Memo) -> u64 {
    let mut total = 0;
    for first in (0u16..1024).filter(|&row| row & 3 == 0 && row.count_ones() == 4) {
        for second in (0u16..1024).filter(|&row| row & 12 == 0 && row.count_ones() == 4) {
            let quota = |v: usize| {
                let missing = u8::from(v < 4);
                let into_low = 2 - missing - (first >> v & 1) as u8 - (second >> v & 1) as u8;
                let fixed_out = u8::from(v == 0 || v == 2);
                5 - into_low - fixed_out
            };
            let pairs = (0..5).map(|i| (quota(2 * i), quota(2 * i + 1))).collect();
            total += orientations(pairs, memo);
        }
    }
    total * 4
}

fn main() {
    let mut memo = Memo::new();
    assert_eq!(orientations(vec![(1, 1); 2], &mut memo), 2);
    let zero = orientations(vec![(5, 5); 6], &mut memo);
    let one = orientations_with_one_digon(&mut memo);
    println!("labeled inputs with fixed zero-digon topology: {zero}");
    println!("labeled inputs with fixed one-digon topology: {one}");
    println!("memo entries: {}", memo.len());
}
