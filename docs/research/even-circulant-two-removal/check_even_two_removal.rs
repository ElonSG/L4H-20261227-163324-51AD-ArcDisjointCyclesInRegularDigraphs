fn arc(order: u32, shifts: u32, from: u32, to: u32) -> bool {
    let shift = (to + order - from) % order;
    shifts & (1 << shift) != 0
}

fn survivor_without_incoming_arc(order: u32, shifts: u32, second: u32) -> Option<u32> {
    (1..order)
        .filter(|&vertex| vertex != second)
        .find(|&vertex| !arc(order, shifts, 0, vertex) && !arc(order, shifts, second, vertex))
}

fn check_degree(degree: u32) {
    let order = 2 * degree;
    let shifts = (2..(1 << order))
        .filter(|shifts: &u32| shifts & 1 == 0 && shifts.count_ones() == degree)
        .find(|&shifts| {
            (1..order).all(|second| survivor_without_incoming_arc(order, shifts, second).is_some())
        })
        .unwrap();

    for vertex in 0..order {
        assert!(!arc(order, shifts, vertex, vertex));
        assert_eq!(
            (0..order)
                .filter(|&to| arc(order, shifts, vertex, to))
                .count(),
            degree as usize
        );
        assert_eq!(
            (0..order)
                .filter(|&from| arc(order, shifts, from, vertex))
                .count(),
            degree as usize
        );
    }

    let offsets = (1..order)
        .filter(|&s| shifts & (1 << s) != 0)
        .collect::<Vec<_>>();
    let normalized_witnesses = (1..order)
        .map(|second| survivor_without_incoming_arc(order, shifts, second).unwrap())
        .collect::<Vec<_>>();
    for first in 0..order {
        for second in 0..order {
            if first == second {
                continue;
            }
            let distance = (second + order - first) % order;
            let witness = (normalized_witnesses[(distance - 1) as usize] + first) % order;
            assert!(witness != first && witness != second);
            assert!(!arc(order, shifts, first, witness));
            assert!(!arc(order, shifts, second, witness));
        }
    }
    println!("{degree}-regular on {order} vertices with offsets {offsets:?}");
    println!(
        "surviving witnesses for deleting [0,d], d=1..{}: {normalized_witnesses:?}",
        order - 1
    );
}

fn main() {
    for degree in 6..=9 {
        check_degree(degree);
    }
}
