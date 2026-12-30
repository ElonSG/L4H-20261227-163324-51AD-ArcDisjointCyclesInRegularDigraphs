use std::collections::HashSet;
use std::env;
use std::fs;

const ORDER: usize = 14;
const DIGONS: u32 = 3;
type Edge = (usize, usize);

fn edges(order: usize) -> Vec<Edge> {
    (0..order)
        .flat_map(|a| (a + 1..order).map(move |b| (a, b)))
        .collect()
}

fn degrees(order: usize, pairs: &[Edge], mask: u32) -> Vec<usize> {
    let mut degree = vec![0; order];
    for (i, &(a, b)) in pairs.iter().enumerate() {
        if mask & (1 << i) != 0 {
            degree[a] += 1;
            degree[b] += 1;
        }
    }
    degree
}

fn permutation_maps(order: usize, pairs: &[Edge]) -> Vec<Vec<usize>> {
    fn extend(
        labels: &mut Vec<usize>,
        order: usize,
        pairs: &[Edge],
        choices: &mut Vec<Vec<usize>>,
    ) {
        if labels.len() == order {
            choices.push(
                pairs
                    .iter()
                    .map(|&(a, b)| {
                        let left = labels[a].min(labels[b]);
                        let right = labels[a].max(labels[b]);
                        pairs.iter().position(|&e| e == (left, right)).unwrap()
                    })
                    .collect(),
            );
            return;
        }
        for label in 0..order {
            if !labels.contains(&label) {
                labels.push(label);
                extend(labels, order, pairs, choices);
                labels.pop();
            }
        }
    }
    let mut choices = Vec::new();
    extend(&mut Vec::new(), order, pairs, &mut choices);
    choices
}

fn image(mask: u32, permutation: &[usize]) -> u32 {
    let mut result = 0;
    let mut todo = mask;
    while todo != 0 {
        let i = todo.trailing_zeros() as usize;
        result |= 1 << permutation[i];
        todo &= todo - 1;
    }
    result
}

fn canonical(digons: u32, missing: u32, maps: &[Vec<usize>]) -> (u32, u32) {
    maps.iter()
        .map(|p| (image(digons, p), image(missing, p)))
        .min()
        .unwrap()
}

fn listed_mask(list: &str, pairs: &[Edge]) -> u32 {
    list.split(',').fold(0, |mask, pair| {
        let (a, b) = pair.split_once('-').unwrap();
        let edge = (a.parse().unwrap(), b.parse().unwrap());
        assert!(edge.0 < edge.1 && edge.1 < ORDER);
        if let Some(i) = pairs.iter().position(|&p| p == edge) {
            assert_eq!(mask & (1 << i), 0);
            mask | (1 << i)
        } else {
            mask
        }
    })
}

fn main() {
    let listed = fs::read_to_string(env::args().nth(1).unwrap()).unwrap();
    let rows: Vec<_> = listed.lines().map(|line| line.split('\t').collect::<Vec<_>>()).collect();
    for (i, row) in rows.iter().enumerate() {
        assert_eq!(row.len(), 4);
        assert_eq!(row[0].parse::<usize>().unwrap(), i + 1);
        assert!((3..=6).contains(&row[1].parse::<usize>().unwrap()));
        let all_pairs = edges(ORDER);
        let parse_all = |field: &str| {
            field.split(',').map(|pair| {
                let (a, b) = pair.split_once('-').unwrap();
                (a.parse::<usize>().unwrap(), b.parse::<usize>().unwrap())
            }).collect::<HashSet<_>>()
        };
        let digons = parse_all(row[2]);
        let missing = parse_all(row[3]);
        assert!(digons.is_disjoint(&missing));
        assert_eq!(digons.len(), 3);
        assert_eq!(missing.len(), 10);
        assert!(digons.iter().chain(&missing).all(|e| all_pairs.contains(e)));
        for v in 0..ORDER {
            let d = digons.iter().filter(|&&(a, b)| a == v || b == v).count();
            assert_eq!(d > 0, v < row[1].parse::<usize>().unwrap());
            let m = missing.iter().filter(|&&(a, b)| a == v || b == v).count();
            assert_eq!(m, d + 1);
        }
    }
    for support in 3..=6 {
        let pairs = edges(support);
        let maps = permutation_maps(support, &pairs);
        let all_pairs = (1 << pairs.len()) - 1;
        let mut labeled = 0;
        let mut computed = HashSet::new();
        for digons in 0u32..=all_pairs {
            if digons.count_ones() != DIGONS {
                continue;
            }
            let digon_degrees = degrees(support, &pairs, digons);
            if digon_degrees.contains(&0) {
                continue;
            }
            let available = all_pairs ^ digons;
            let mut missing = available;
            loop {
                let missing_degrees = degrees(support, &pairs, missing);
                let within_caps = digon_degrees
                    .iter()
                    .zip(missing_degrees)
                    .all(|(d, m)| m <= d + 1);
                let outstanding = (support + 6).checked_sub(2 * missing.count_ones() as usize);
                if within_caps && outstanding.is_some_and(|sum| sum <= ORDER - support) {
                    labeled += 1;
                    let class = canonical(digons, missing, &maps);
                    computed.insert(class);
                }
                if missing == 0 {
                    break;
                }
                missing = (missing - 1) & available;
            }
        }
        let mut published = HashSet::new();
        for row in &rows {
            if row[1].parse::<usize>().unwrap() != support {
                continue;
            }
            let digons = listed_mask(row[2], &pairs);
            let missing = listed_mask(row[3], &pairs);
            assert!(published.insert(canonical(digons, missing, &maps)));
        }
        assert_eq!(computed, published);
        println!("{support}\t{labeled}\t{}", computed.len());
    }
}
