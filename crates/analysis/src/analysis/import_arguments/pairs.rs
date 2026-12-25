//! The doubles a call passes in two argument registers of a word each, and the register left
//! out before them where a double starts at an even one.

use rustc_hash::FxHashMap;

use super::{Register, Site, last_set};
use vlk_ir::ir::visit::{low_word, statement_writes, statement_writes_register};
use vlk_ir::ir::{BinOp, Expr, Stmt, StmtKind};
use vlk_loader::loader::Image;
use vlk_program::program::Paired;
use vlk_types::types::Convention;

/// The argument words of a call that begin two which hold a double, one bit for each.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub(super) struct Doubles {
    /// Those moved from a floating-point register.
    pub(super) moved: u16,
    /// Those that hold the bits of a number, which may be two integers as well.
    pub(super) constant: u16,
    /// What the conversions of a format that a register holds the address of take in the
    /// registers after it, and how many registers those are with the ones before.
    pub(super) format: Option<(Paired, usize)>,
}

impl Doubles {
    /// Those of the call at `position` among `stmts`.
    pub(super) fn of(
        image: &Image,
        stmts: &[Stmt],
        position: usize,
        convention: Convention,
    ) -> Self {
        let mut doubles = Self::default();
        let Some(stmts) = stmts.get(..position) else {
            return doubles;
        };
        let registers = convention.arguments();
        if !vlk_arch::arch::register_pairs(image.isa) || !convention.splits_wide_arguments() {
            return doubles;
        }
        let starts = crate::lift::pairs32::pair_starts(image.isa, convention, image.float_abi);
        let high_first = crate::lift::pairs32::high_first(image);
        let constants = constants(image, stmts);
        let address = |word| word != 0 && image.section_at(word).is_some();
        for word in (0..registers.len().saturating_sub(1)).filter(|word| starts >> word & 1 != 0) {
            let [low, high] = in_order([registers[word], registers[word + 1]], high_first);
            if moved(image, stmts, low, high, high_first) {
                doubles.moved |= 1 << word;
            }
            if let (Some(low), Some(high)) = (constants.get(&low), constants.get(&high))
                && f64::from_bits(high << 32 | low & 0xffff_ffff).is_normal()
                && ![*low, *high].into_iter().any(address)
            {
                doubles.constant |= 1 << word;
            }
        }
        doubles.format = registers.iter().enumerate().find_map(|(at, register)| {
            let address = constants.get(register).filter(|word| address(**word))?;
            let format = crate::lift::format_string(image, *address)?;
            by_format(image, &format, at + 1, convention)
        });
        doubles
    }
}

/// The registers from the one at `from` on that the conversions of `format` take, and where
/// they end, if a value of two words is among those.
fn by_format(
    image: &Image,
    format: &str,
    from: usize,
    convention: Convention,
) -> Option<(Paired, usize)> {
    if !format.contains('%') || !convention.unnamed_floats_take_integer_places() {
        return None;
    }
    let model = vlk_arch::arch::DataModel::of(image.isa, image.format);
    let dialect = vlk_prototypes::prototypes::Dialect::of(image);
    let conversions =
        vlk_prototypes::prototypes::placed_conversions(format, false, dialect, convention, model)?;
    let count = convention.arguments().len();
    let aligned = !convention.apcs(image.float_abi);
    let mut paired = Paired::default();
    let mut word = from;
    for conversion in conversions {
        match conversion.width.bytes(model) {
            0..=4 => word += 1,
            8 => {
                let skipped = aligned && !word.is_multiple_of(2);
                let first = word + usize::from(skipped);
                if first + 2 > count {
                    break;
                }
                paired.skipped |= u16::from(skipped) << word;
                let kind = if conversion.floating() {
                    &mut paired.doubles
                } else {
                    &mut paired.integers
                };
                *kind |= 1 << first;
                word = first + 2;
            }
            _ => return None,
        }
        if word >= count {
            break;
        }
    }
    (paired != Paired::default()).then_some((paired, word))
}

fn in_order<T>([first, second]: [T; 2], high_first: bool) -> [T; 2] {
    if high_first {
        [second, first]
    } else {
        [first, second]
    }
}

/// The registers that hold a known word after `stmts`.
fn constants(image: &Image, stmts: &[Stmt]) -> FxHashMap<u16, u64> {
    let mut known: FxHashMap<u16, u64> = FxHashMap::default();
    for stmt in stmts {
        let value = match &stmt.kind {
            StmtKind::Assign { dest, value, .. } => {
                let value = match low_word(value) {
                    Expr::Load { addr, width: 4, .. } => {
                        vlk_ir::ir::semantics::evaluate(addr, &|of| known.get(&of).copied())
                            .and_then(|at| crate::analysis::constant_data::constant(image, at, 4))
                    }
                    value => vlk_ir::ir::semantics::evaluate(value, &|of| known.get(&of).copied()),
                };
                value.map(|value| (dest.index, value & 0xffff_ffff))
            }
            _ => None,
        };
        for register in statement_writes(stmt) {
            known.remove(&register);
        }
        known.extend(value);
    }
    known
}

/// Whether `stmts` leave the two words of one floating-point register in `low` and `high`:
/// moved from it, or loaded from where it was stored.
fn moved(image: &Image, stmts: &[Stmt], low: u16, high: u16, high_first: bool) -> bool {
    let written = |register| {
        let at = stmts
            .iter()
            .rposition(|stmt| statement_writes_register(stmt, register))?;
        match &stmts[at].kind {
            StmtKind::Assign { value, .. } => Some((at, low_word(value))),
            _ => None,
        }
    };
    let (Some((one, low)), Some((other, high))) = (written(low), written(high)) else {
        return false;
    };
    let (first, last) = (one.min(other), one.max(other));
    let float = |register: u16| vlk_arch::arch::register_bits(image.isa, register) == 64;
    match (low, high) {
        (
            Expr::Reg { index: low, .. },
            Expr::Bin {
                op: BinOp::Shr,
                lhs,
                rhs,
                ..
            },
        ) => {
            matches!(lhs.as_ref(), Expr::Reg { index, .. } if index == low)
                && matches!(rhs.as_ref(), Expr::Const(32, _))
                && float(*low)
                && !stmts[first..last]
                    .iter()
                    .any(|stmt| statement_writes_register(stmt, *low))
        }
        (
            Expr::Load {
                addr: low,
                width: 4,
                ..
            },
            Expr::Load {
                addr: high,
                width: 4,
                ..
            },
        ) => {
            let sp = vlk_arch::arch::stack_pointer(image.isa);
            let offset = |addr| vlk_ir::ir::memory::sp_offset(addr, sp);
            let (Some(low), Some(high)) = (offset(low), offset(high)) else {
                return false;
            };
            let [start, second] = in_order([low, high], high_first);
            start.checked_add(4) == Some(second)
                && stored_float(&stmts[..last], start, sp, &float).is_some_and(|at| at < first)
        }
        _ => false,
    }
}

/// Which of `stmts` stores a floating-point register at `start` from the stack pointer, where
/// nothing after may write its eight bytes.
fn stored_float(stmts: &[Stmt], start: i64, sp: u16, float: &dyn Fn(u16) -> bool) -> Option<usize> {
    for (at, stmt) in stmts.iter().enumerate().rev() {
        match &stmt.kind {
            StmtKind::Assign { dest, .. } if dest.index != sp => {}
            StmtKind::Store {
                addr, value, width, ..
            } => {
                let to = vlk_ir::ir::memory::sp_offset(addr, sp)?;
                if to == start && *width == 8 {
                    let stored = matches!(value, Expr::Reg { index, .. } if float(*index));
                    return stored.then_some(at);
                }
                if to < start.checked_add(8)? && start < to.checked_add(i64::from(*width))? {
                    return None;
                }
            }
            _ => return None,
        }
    }
    None
}

/// What the format the call at `site` passes tells of its registers, where they are all that
/// the call sets.
pub(super) fn told(site: &Site) -> Option<Paired> {
    let (told, end) = site.doubles.format?;
    let set = |(at, state): (usize, &Register)| *state == Register::Set && told.skips(at);
    (last_set(&site.integers) == Some(end) && !site.integers.iter().enumerate().any(set))
        .then_some(told)
}

/// The values the call at `site` passes in pairs of registers with what it leaves out before
/// them, and which registers may be left out or passed, one bit for each.
///
/// A register its function was entered with is no argument before a double, unless it is known
/// to hold a parameter. `aligned` tells whether a double starts at an even one.
pub(super) fn paired(site: &Site, convention: Convention, aligned: bool) -> (Paired, u16) {
    let mut paired = Paired::default();
    let mut open = 0;
    if !convention.splits_wide_arguments() || last_set(&site.floats).is_some() {
        return (paired, open);
    }
    let count = last_set(&site.integers).unwrap_or(0);
    if let Some(told) = told(site) {
        return (told, open);
    }
    let has = |words: u16, word: usize| words >> word & 1 != 0;
    let mut word = 0;
    while word < count {
        let state = site.integers[word];
        let before_two = aligned
            && word % 2 != 0
            && word + 2 < count
            && site.integers[word + 1..word + 3] == [Register::Set; 2];
        let double = has(site.doubles.moved | site.doubles.constant, word + 1);
        // What the call did not set may be there for another use of the function, unless that
        // is a parameter with none.
        let left = !matches!(state, Register::Set | Register::Lost) && site.unused >> word & 1 == 0;
        open |= u16::from(before_two && left) << word;
        if before_two && double && matches!(state, Register::Entered | Register::Lost) {
            paired.skipped |= 1 << word;
            paired.doubles |= 1 << (word + 1);
            word += 3;
        } else if word + 1 < count && has(site.doubles.moved, word) {
            paired.doubles |= 1 << word;
            word += 2;
        } else {
            word += 1;
        }
    }
    (paired, open)
}

/// Whether the call at `site`, which passes `count` integer registers, may leave out one of
/// those that `others`, one bit for each, are left out of or may be in other calls: it holds a
/// value the function may have for its own use as well.
pub(super) fn may_leave_out(site: &Site, count: usize, others: u16) -> bool {
    (0..count.saturating_sub(2)).any(|word| {
        others >> word & 1 != 0 && !matches!(site.integers[word], Register::Set | Register::Lost)
    })
}
