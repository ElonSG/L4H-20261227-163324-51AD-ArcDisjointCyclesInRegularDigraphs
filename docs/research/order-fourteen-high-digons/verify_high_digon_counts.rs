const VERTICES: usize = 14;
const TRIANGLE_THRESHOLD: usize = 61;
const FOUR_ARC_CYCLE_THRESHOLD: usize = 53;
const FIVE_ARC_CYCLE_THRESHOLD: usize = 36;

fn deletions(degree: usize, digons: usize) -> (usize, usize, usize, usize) {
    match degree {
        5 => match digons {
            3 => (2, 2, 3, 5),
            4 => (1, 2, 4, 4),
            5 => (0, 1, 5, 4),
            6..=11 => (0, 0, 11 - digons, 4),
            _ => (0, 0, 0, 4),
        },
        6 => match digons {
            7 => (4, 2, 3, 5),
            8 => (3, 2, 4, 4),
            9 => (2, 1, 5, 4),
            10 => (1, 0, 6, 4),
            11..=17 => (0, 0, 17 - digons, 4),
            _ => (0, 0, 0, 4),
        },
        _ => unreachable!(),
    }
}

fn main() {
    for (degree, first) in [(5, 3), (6, 7)] {
        let required = degree * (degree + 1) / 2;
        for digons in first..required {
            let (three, four, five, terminal) = deletions(degree, digons);
            let mut residual = VERTICES * degree - 2 * digons;
            let schedule = [
                (three, 3, TRIANGLE_THRESHOLD),
                (four, 4, FOUR_ARC_CYCLE_THRESHOLD),
                (five, 5, FIVE_ARC_CYCLE_THRESHOLD),
            ];
            for (count, length, threshold) in schedule {
                for _ in 0..count {
                    assert!(residual >= threshold);
                    residual -= length;
                }
            }
            assert!(residual >= if terminal == 4 { 29 } else { 35 });
            assert!(digons + three + four + five + terminal >= required);
            println!("{degree}\t{digons}\t{three}\t{four}\t{five}\t{residual}\t{terminal}");
        }
    }
}
