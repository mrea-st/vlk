//! Bitwise functions of up to six values as tables of their results, and the shortest
//! expression of each.

use std::sync::OnceLock;

use vlk_ir::ir::{BinOp, Expr};

/// Bit `a` holds the result where value `i` has bit `i` of `a`.
pub(super) type Table = u64;

pub(super) const VALUES: usize = 6;
pub(super) const ONES: Table = Table::MAX;
pub(super) const INPUTS: [Table; VALUES] = [
    0xaaaa_aaaa_aaaa_aaaa,
    0xcccc_cccc_cccc_cccc,
    0xf0f0_f0f0_f0f0_f0f0,
    0xff00_ff00_ff00_ff00,
    0xffff_0000_ffff_0000,
    0xffff_ffff_0000_0000,
];

const OPERATIONS: [BinOp; 3] = [BinOp::And, BinOp::Or, BinOp::Xor];

fn apply(op: BinOp, a: Table, b: Table) -> Table {
    match op {
        BinOp::And => a & b,
        BinOp::Or => a | b,
        _ => a ^ b,
    }
}

/// The results where value `index` has the bit, and where it does not.
fn halves(table: Table, index: usize) -> (Table, Table) {
    let (set, shift) = (table & INPUTS[index], 1 << index);
    let clear = table & !INPUTS[index];
    (set | set >> shift, clear | clear << shift)
}

/// The values that the function depends on, a bit for each.
pub(super) fn used(table: Table) -> u8 {
    let depends = |index: &usize| {
        let (set, clear) = halves(table, *index);
        set != clear
    };
    (0..VALUES)
        .filter(depends)
        .fold(0, |used, index| used | 1 << index)
}

/// How each function of three values is computed with the fewest operations.
struct Shortest {
    sizes: [u8; 256],
    parts: [Option<(BinOp, u8, u8)>; 256],
}

fn shortest() -> &'static Shortest {
    static SHORTEST: OnceLock<Shortest> = OnceLock::new();
    SHORTEST.get_or_init(|| {
        let mut found = Shortest {
            sizes: [0; 256],
            parts: [None; 256],
        };
        let mut by_size: Vec<Vec<u8>> = vec![Vec::new(), vec![0xaa, 0xcc, 0xf0, 0xff, 0]];
        for &table in &by_size[1] {
            found.sizes[usize::from(table)] = 1;
        }
        let mut left = 251;
        while left != 0 {
            let size = by_size.len();
            let mut reached = Vec::new();
            for first in 1..size - 1 {
                for (&a, &b) in by_size[first]
                    .iter()
                    .flat_map(|a| by_size[size - 1 - first].iter().map(move |b| (a, b)))
                {
                    for op in OPERATIONS {
                        let table = apply(op, a.into(), b.into()) as u8;
                        if found.sizes[usize::from(table)] == 0 {
                            found.sizes[usize::from(table)] = size as u8;
                            found.parts[usize::from(table)] = Some((op, a, b));
                            reached.push(table);
                        }
                    }
                }
            }
            left -= reached.len();
            by_size.push(reached);
        }
        found
    })
}

/// How many nodes the shortest expression of a function of the first three values has.
pub(super) fn size(table: u8) -> usize {
    shortest().sizes[usize::from(table)].into()
}

fn not(value: Expr) -> Expr {
    Expr::bin(BinOp::Xor, value, Expr::number(u64::MAX))
}

/// Of a function that takes each bit from one of two values, the value that chooses, and the
/// one for its bits that are set and for those that are clear.
fn choice(table: u8) -> Option<[usize; 3]> {
    let table = Table::from(table) * 0x0101_0101_0101_0101;
    let at = |half: Table| INPUTS[..3].iter().position(|input| *input == half);
    (0..3).find_map(|from| {
        let (set, clear) = halves(table, from);
        let [set, clear] = [at(set)?, at(clear)?];
        (set != clear && set != from && clear != from).then_some([from, set, clear])
    })
}

fn small(table: u8, values: &[Expr]) -> Expr {
    if let Some([from, set, clear]) = choice(table) {
        // `clear ^ from & (set ^ clear)` is shorter, but hides the choice.
        let value = |index: usize| values[index].clone();
        return Expr::bin(
            BinOp::Or,
            Expr::bin(BinOp::And, value(set), value(from)),
            Expr::bin(BinOp::And, value(clear), not(value(from))),
        );
    }
    match (shortest().parts[usize::from(table)], table) {
        (Some((op, a, b)), _) => {
            // A constant stands on the right.
            match (small(a, values), small(b, values)) {
                (a @ Expr::Const(..), b) => Expr::bin(op, b, a),
                (a, b) => Expr::bin(op, a, b),
            }
        }
        (None, 0xaa) => values[0].clone(),
        (None, 0xcc) => values[1].clone(),
        (None, 0xf0) => values[2].clone(),
        (None, 0) => Expr::number(0),
        (None, _) => Expr::number(u64::MAX),
    }
}

/// The function with its values in the places that `places` gives them.
pub(super) fn moved(table: Table, places: &[usize]) -> Table {
    (0..64).fold(0, |moved, assignment| {
        let from = places.iter().enumerate().fold(0, |from, (to, place)| {
            from | (assignment >> to & 1) << place
        });
        moved | (table >> from & 1) << assignment
    })
}

/// An expression of the function: a shortest one of up to three values, and otherwise one
/// that takes values apart, one or two at a time.
pub(super) fn expression(table: Table, values: &[Expr]) -> Expr {
    let places: Vec<usize> = (0..VALUES)
        .filter(|index| used(table) >> index & 1 != 0)
        .collect();
    if places.len() <= 3 {
        let held: Vec<Expr> = places.iter().map(|&place| values[place].clone()).collect();
        return small(moved(table, &places) as u8, &held);
    }
    let value = |index: usize| values[index].clone();
    for &index in &places {
        let (set, clear) = halves(table, index);
        let (op, complement, rest) = match (set, clear) {
            (_, 0) => (BinOp::And, false, set),
            (0, _) => (BinOp::And, true, clear),
            (ONES, _) => (BinOp::Or, false, clear),
            (_, ONES) => (BinOp::Or, true, set),
            _ if set == !clear => (BinOp::Xor, false, clear),
            _ => continue,
        };
        let alone = if complement {
            not(value(index))
        } else {
            value(index)
        };
        return Expr::bin(op, alone, expression(rest, values));
    }
    for (at, &first) in places.iter().enumerate() {
        for &second in &places[at + 1..] {
            if let Some((joined, rest)) = pair(table, first, second) {
                let mut values = values.to_vec();
                values[first] = small(joined, &[value(first), value(second)]);
                return expression(rest, &values);
            }
        }
    }
    // `first` chooses between two functions of the other values.
    let choice = |index: usize| {
        let (set, clear) = halves(table, index);
        Expr::bin(
            BinOp::Xor,
            Expr::bin(BinOp::And, expression(set ^ clear, values), value(index)),
            expression(clear, values),
        )
    };
    places
        .iter()
        .map(|&index| choice(index))
        .min_by_key(super::expr_size)
        .expect("a function of more than three values")
}

/// A function of two of the values through which alone they have an effect, and the function
/// with its result in the place of the first.
fn pair(table: Table, first: usize, second: usize) -> Option<(u8, Table)> {
    let (set, clear) = halves(table, first);
    let quarters = [
        halves(clear, second).1,
        halves(set, second).1,
        halves(clear, second).0,
        halves(set, second).0,
    ];
    let other = quarters.iter().find(|quarter| **quarter != quarters[0])?;
    let mut joined = 0;
    for (at, quarter) in quarters.iter().enumerate() {
        if quarter == other {
            joined |= 0x11 << at;
        } else if *quarter != quarters[0] {
            return None;
        }
    }
    Some((joined, other & INPUTS[first] | quarters[0] & !INPUTS[first]))
}
