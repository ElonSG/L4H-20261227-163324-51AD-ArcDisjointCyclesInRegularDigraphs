use std::collections::BTreeMap;
use std::time::Instant;

const N: usize = 12;
const P: usize = N / 2;
type Star = [u8; P - 1];
type Quotas = [u8; N];
type Sig = [u32; P];

const FACTORIAL: [u64; P] = [1, 1, 2, 6, 24, 120];

fn flip_columns(block: u8) -> u8 {
    ((block & 0b0101) << 1) | ((block & 0b1010) >> 1)
}

fn flip_rows(block: u8) -> u8 {
    ((block & 0b0011) << 2) | (block >> 2)
}

fn normalize(star: &mut Star, first_free: usize) {
    for block in &mut star[first_free..] {
        *block = (*block).min(flip_columns(*block));
    }
    star[first_free..].sort_unstable();
}

fn root_weights(one: bool) -> BTreeMap<Star, u64> {
    let degree = if one { 4 } else { 5 };
    let first_free = if one { 2 } else { 0 };
    let rows = (0u16..1024)
        .filter(|row| row.count_ones() == degree)
        .collect::<Vec<_>>();
    let mut roots = BTreeMap::new();
    for &first in rows.iter().filter(|&&row| !one || row & 3 == 0) {
        for &second in rows.iter().filter(|&&row| !one || row & 12 == 0) {
            let mut star = std::array::from_fn(|j| {
                (((first >> (2 * j)) & 3) | (((second >> (2 * j)) & 3) << 2)) as u8
            });
            let mut reverse =
                std::array::from_fn(|j| flip_rows(star[if one && j < 2 { j ^ 1 } else { j }]));
            normalize(&mut star, first_free);
            normalize(&mut reverse, first_free);
            *roots.entry(star.min(reverse)).or_insert(0) += if one { 4 } else { 1 };
        }
    }
    roots
}

fn free_columns(mut signature: u32) -> bool {
    while signature != 0 {
        let block = (signature & 15) as u8;
        if block != flip_columns(block) {
            return false;
        }
        signature >>= 4;
    }
    true
}

fn row_weight(one: bool, pair: usize, signatures: &Sig) -> u64 {
    let mut weight = 1;
    let mut left = if one { (pair + 1).max(3) } else { pair + 1 };
    while left < P {
        let prefix = signatures[left] >> 4;
        let end = (left + 1..P)
            .find(|&k| signatures[k] >> 4 != prefix)
            .unwrap_or(P);
        let mut arrangements = FACTORIAL[end - left];
        let mut start = left;
        while start < end {
            let run = (start + 1..end)
                .find(|&k| signatures[k] != signatures[start])
                .unwrap_or(end);
            arrangements /= FACTORIAL[run - start];
            start = run;
        }
        let flips = if free_columns(prefix) {
            signatures[left..end]
                .iter()
                .filter(|&&id| {
                    let block = (id & 15) as u8;
                    block != flip_columns(block)
                })
                .count()
        } else {
            0
        };
        weight *= arrangements << flips;
        left = end;
    }
    weight
}

#[derive(Default)]
struct Totals {
    representatives: u64,
    labeled: u64,
}

fn search(
    one: bool,
    quotas: Quotas,
    signatures: Sig,
    pair: usize,
    other: usize,
    parent_weight: u64,
    totals: &mut Totals,
) {
    if other == P {
        assert_eq!((quotas[2 * pair], quotas[2 * pair + 1]), (0, 0));
        let weight = parent_weight * row_weight(one, pair, &signatures);
        if pair == P - 2 {
            assert_eq!(quotas, [0; N]);
            totals.representatives += 1;
            totals.labeled += weight;
        } else {
            search(one, quotas, signatures, pair + 1, pair + 2, weight, totals);
        }
        return;
    }
    let prefix = signatures[other];
    let minimum =
        if other > pair + 1 && (!one || other >= 4) && (signatures[other - 1] >> 4) == prefix {
            (signatures[other - 1] & 15) as u8
        } else {
            0
        };
    let flip = (!one || other >= 3) && free_columns(prefix);
    for block in minimum..16 {
        if flip && block > flip_columns(block) {
            continue;
        }
        let row = 2 * pair;
        let column = 2 * other;
        let counts = [
            (block & 3).count_ones() as u8,
            (block >> 2).count_ones() as u8,
            2 - (block & 5).count_ones() as u8,
            2 - (block & 10).count_ones() as u8,
        ];
        let indices = [row, row + 1, column, column + 1];
        let rem = [2 * (P - other - 1) as u8, 2 * (P - pair - 2) as u8];
        let mut next_quotas = quotas;
        let mut fits = true;
        for i in 0..4 {
            if let Some(d) = quotas[indices[i]].checked_sub(counts[i]) {
                if d <= rem[i / 2] {
                    next_quotas[indices[i]] = d;
                    continue;
                }
            }
            fits = false;
            break;
        }
        if fits {
            let mut updated = signatures;
            updated[other] = (prefix << 4) | u32::from(block);
            search(
                one,
                next_quotas,
                updated,
                pair,
                other + 1,
                parent_weight,
                totals,
            );
        }
    }
}

fn root_quotas(one: bool, star: Star) -> (Quotas, Sig) {
    let mut quotas = [0; N];
    let mut signatures = [0; P];
    for (i, block) in star.into_iter().enumerate() {
        signatures[i + 1] = u32::from(block);
        let missing = u8::from(one && i < 2);
        quotas[2 * i + 2] = 3 + missing + (block & 5).count_ones() as u8 - missing;
        quotas[2 * i + 3] = 3 + missing + (block & 10).count_ones() as u8;
    }
    (quotas, signatures)
}

fn main() {
    let start = Instant::now();
    for (one, expected) in [(false, 394_274_110_160u64), (true, 119_698_868_992u64)] {
        let mut group_total = Totals::default();
        for (index, (star, weight)) in root_weights(one).into_iter().enumerate() {
            let (quotas, sig) = root_quotas(one, star);
            let mut totals = Totals::default();
            search(one, quotas, sig, 1, 2, weight, &mut totals);
            println!(
                "digons={}, star={index}, representatives={}, labeled={}",
                u8::from(one),
                totals.representatives,
                totals.labeled
            );
            group_total.representatives += totals.representatives;
            group_total.labeled += totals.labeled;
        }
        println!(
            "digons={}, total_representatives={}, total_labeled={}, seconds={:.3}",
            u8::from(one),
            group_total.representatives,
            group_total.labeled,
            start.elapsed().as_secs_f64()
        );
        assert_eq!(group_total.labeled, expected);
    }
}
