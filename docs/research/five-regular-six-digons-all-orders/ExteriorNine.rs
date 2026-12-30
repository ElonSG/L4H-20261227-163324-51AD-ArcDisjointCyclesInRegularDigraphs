const P: usize = 9;
const DEPTH: usize = 6;

fn inspect(
    vertex: usize,
    columns: &mut [u16; P],
    out: &mut [u8; P],
    blocked: u16,
    edge_count: usize,
    best: &mut usize,
    counts: &mut [u64; 3],
    shard: &mut Option<(usize, usize)>,
) {
    if vertex == DEPTH {
        if let Some((offset, shard_count)) = shard {
            let run = *offset % 8 == *shard_count;
            *offset += 1;
            if !run {
                return;
            }
        }
    }
    if vertex < P {
        let remaining = ((1 << vertex) - 1) ^ blocked;
        let mut mask = remaining;
        loop {
            let incoming = mask.count_ones() as usize;
            let first_swappable = (u16::BITS - mask.leading_zeros()) as usize;
            if incoming <= 5
                && columns[first_swappable..vertex]
                    .iter()
                    .all(|&previous| previous <= mask)
            {
                columns[vertex] = mask;
                let mut full = blocked;
                let mut incoming_vertices = mask;
                while incoming_vertices != 0 {
                    let predecessor = incoming_vertices.trailing_zeros() as usize;
                    out[predecessor] += 1;
                    if out[predecessor] == 5 {
                        full |= 1 << predecessor;
                    }
                    incoming_vertices &= incoming_vertices - 1;
                }
                inspect(
                    vertex + 1,
                    columns,
                    out,
                    full,
                    edge_count + incoming,
                    best,
                    counts,
                    shard,
                );
                let mut incoming_vertices = mask;
                while incoming_vertices != 0 {
                    out[incoming_vertices.trailing_zeros() as usize] -= 1;
                    incoming_vertices &= incoming_vertices - 1;
                }
            }
            if mask == 0 {
                break;
            }
            mask = (mask - 1) & remaining;
        }
        return;
    }
    counts[0] += 1;
    let mut entry = [0; P];
    let mut exit = [0; P];
    let mut upper = 0;
    let mut mixed = 0u16;
    for i in 0..P {
        let incoming = columns[i].count_ones() as u8;
        entry[i] = out[i].saturating_sub(incoming);
        exit[i] = incoming.saturating_sub(out[i]);
        upper += (entry[i] + exit[i]) as usize;
        if out[i].abs_diff(incoming) <= 1 && out[i].max(incoming) < 5 {
            upper += 2;
            mixed |= 1 << i;
        }
    }
    if edge_count + upper < *best {
        return;
    }
    counts[1] += 1;
    let girth = 12;
    let mut distance = [[girth; P]; P];
    for a in 0..P {
        distance[a][a] = 0;
        for b in a + 1..P {
            if columns[b] & (1 << a) != 0 {
                distance[a][b] = 1;
            }
        }
    }
    for k in 0..P {
        for a in 0..k {
            for b in k + 1..P {
                distance[a][b] = distance[a][b].min(distance[a][k] + distance[k][b]);
            }
        }
    }
    let fixed = edge_count
        + entry
            .iter()
            .chain(&exit)
            .map(|&x| x as usize)
            .sum::<usize>();
    let mut bits = mixed;
    loop {
        let candidate = fixed + 2 * bits.count_ones() as usize;
        if candidate >= *best
            && (0..P).all(|a| {
                (a..P).all(|b| {
                    let x = entry[a] as usize + ((bits >> a) & 1) as usize;
                    let y = exit[b] as usize + ((bits >> b) & 1) as usize;
                    x == 0 || y == 0 || distance[a][b] + 2 >= girth || x + y <= distance[a][b] + 3
                })
            })
        {
            counts[2] += 1;
            *best = candidate;
            println!("candidate bound={best} internal={edge_count} adjacency={columns:?} crossing mask={bits}");
        }
        if bits == 0 {
            break;
        }
        bits = (bits - 1) & mixed;
    }
}

fn main() {
    let mut counts = [0; 3];
    let mut bound = 46;
    let selected = std::env::args().nth(1).unwrap().parse::<usize>().unwrap();
    let mut shard = Some((0, selected));
    inspect(0, &mut [0; P], &mut [0; P], 0, 0, &mut bound, &mut counts, &mut shard);
    println!("completed counts={counts:?} maximum at most {bound}");
}
