//! How much of its return register a function's result takes: the bits above
//! the low word of every value that reaches a return, joined.

use rustc_hash::FxHashMap;

use crate::ssa::Ssa;
use crate::ssa::ranges::{Fact, expression};
use vlk_base::target::Isa;
use vlk_ir::ir::semantics::{mask, width};
use vlk_ir::ir::{BinOp, Call, Expr, FunctionIr, StmtKind};
use vlk_program::program::Program;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Width {
    /// Constants below 2³¹ alone, which are numbers of any width or addresses.
    Constant,
    /// No more than the low word, extended as the convention extends one.
    Word,
    Wide,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Returned {
    pub width: Width,
    /// The registers whose whole value on entry may be returned: the result
    /// is also as wide as each of them.
    pub entered: Vec<u16>,
}

/// What a value may hold above its low 31 bits, as a set of cases; none of
/// them where it holds nothing there.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
struct Upper(u64);

impl Upper {
    const NONE: Upper = Upper(0);
    /// A word with zeros above it.
    const ZERO: Upper = Upper(1);
    /// A word with copies of its top bit above it.
    const SIGN: Upper = Upper(2);
    const OTHER: Upper = Upper(4);
    /// Whatever a callee left in a whole register, or a count of unknown end.
    const PASSED: Upper = Upper(8);
    /// The constant of a negative word, written as a word.
    const NEGATIVE: Upper = Upper(16);
    /// Something besides constants below 2³¹.
    const COMPUTED: Upper = Upper(32);
    /// The first of the bits that name the registers held since entry.
    const ENTERED: u32 = 6;

    /// The value the `number`th such register had on entry.
    fn entered(number: usize) -> Upper {
        let bit = Self::ENTERED + number as u32;
        1u64.checked_shl(bit).map_or(Self::PASSED, Upper)
    }

    fn enters(self) -> bool {
        self.0 >> Self::ENTERED != 0
    }

    fn join(self, other: Upper) -> Upper {
        Upper(self.0 | other.0)
    }

    fn has(self, case: Upper) -> bool {
        self.0 & case.0 != 0
    }

    fn fact(self) -> Fact {
        if self.enters() || self.has(Upper(Self::SIGN.0 | Self::OTHER.0 | Self::PASSED.0)) {
            Fact::TOP
        } else if self.has(Self::ZERO) {
            Fact::width(32)
        } else {
            Fact::width(31)
        }
    }

    /// What a bitwise operation makes of two values: the bits above the
    /// words stay as they are only where both have the same there.
    fn combined(self, other: Upper) -> Upper {
        let both = self.join(other);
        if both.has(Self::ZERO) && both.has(Self::SIGN) {
            both.join(Self::OTHER)
        } else {
            both
        }
    }

    /// The values from -2³¹ to 2³¹ - 1.
    fn is_int(self) -> bool {
        !self.enters() && !self.has(Upper(Self::ZERO.0 | Self::OTHER.0 | Self::PASSED.0))
    }
}

fn upper(expr: &Expr, of: &dyn Fn(u16) -> Upper) -> Upper {
    let fact = |expr: &Expr| {
        expression(expr, &|value, bits| Some(of(value).fact().truncate(bits)))
            .unwrap_or(Fact::TOP)
            .hi
    };
    let computed = |upper: Upper| upper.join(Upper::COMPUTED);
    match expr {
        Expr::Const(value, _) => {
            return match *value {
                0..=0x7fff_ffff => Upper::NONE,
                0x8000_0000..=0xffff_ffff => computed(Upper::ZERO.join(Upper::NEGATIVE)),
                value if value as i64 == i64::from(value as i32) => computed(Upper::SIGN),
                _ => computed(Upper::OTHER),
            };
        }
        Expr::Reg { index, width } if *width > 32 => return of(*index),
        Expr::Select { then, els, .. } => return upper(then, of).join(upper(els, of)),
        _ => {}
    }
    let most = fact(expr);
    if most <= mask(31) {
        return Upper::COMPUTED;
    }
    if most <= mask(32) {
        return computed(Upper::ZERO);
    }
    computed(match expr {
        Expr::Load {
            width,
            signed: true,
            ..
        }
        | Expr::SignExtend { width, .. }
            if *width <= 4 =>
        {
            Upper::SIGN
        }
        Expr::Bin { op, lhs, rhs, .. } => match (op, lhs.as_ref(), rhs.as_ref()) {
            // Such a constant changes nothing above the word.
            (BinOp::And, kept, Expr::Const(number, _)) if number >> 31 == mask(33) => {
                upper(kept, of)
            }
            (BinOp::Or | BinOp::Xor, kept, Expr::Const(0..=0x7fff_ffff, _)) => upper(kept, of),
            (BinOp::And | BinOp::Or | BinOp::Xor, lhs, rhs) => {
                upper(lhs, of).combined(upper(rhs, of))
            }
            (BinOp::Sub, lhs, rhs) if fact(lhs) <= mask(31) && fact(rhs) <= mask(31) => Upper::SIGN,
            (BinOp::Sar, _, Expr::Const(32..=63, _)) => Upper::SIGN,
            (BinOp::Sar | BinOp::DivS | BinOp::ModS, lhs, rhs)
                if upper(lhs, of).is_int() && (*op == BinOp::Sar || upper(rhs, of).is_int()) =>
            {
                Upper::SIGN
            }
            _ => Upper::OTHER,
        },
        _ if width(expr) <= 32 => Upper::ZERO,
        _ => Upper::OTHER,
    })
}

enum Definition<'a> {
    Assigned(&'a Expr, u8),
    Joined(&'a [u16]),
    /// A result a callee returns as a word.
    Word,
}

/// The definitions of the values that reach a return, through copies, sums
/// and choices as through φs.
struct Reaching<'a> {
    values: Vec<&'a Expr>,
    definitions: FxHashMap<u16, Definition<'a>>,
}

fn reaching<'a>(ssa: &'a Ssa, narrow_return: &dyn Fn(u64) -> bool) -> Reaching<'a> {
    let mut all: FxHashMap<u16, Definition<'a>> = FxHashMap::default();
    for phi in ssa.phis.iter().flatten() {
        all.insert(phi.value, Definition::Joined(&phi.args));
    }
    let mut values = Vec::new();
    for (block, body) in ssa.ir.blocks.iter().enumerate() {
        for (position, stmt) in body.stmts.iter().enumerate() {
            match &stmt.kind {
                StmtKind::Assign { dest, value, .. } => {
                    all.insert(dest.index, Definition::Assigned(value, dest.width));
                }
                StmtKind::Call(Call { target, .. }) if target.is_some_and(narrow_return) => {
                    let result = stmt.primary_call_output().map(|output| output.dest.index);
                    let left = ssa
                        .implicit_writes
                        .get(&(block, position))
                        .into_iter()
                        .flatten()
                        .find(|(register, _)| *register == vlk_arch::arch::RETURN)
                        .map(|(_, value)| *value);
                    if let Some(result) = result.or(left) {
                        all.insert(result, Definition::Word);
                    }
                }
                StmtKind::Ret { value, .. } => values.push(value),
                _ => {}
            }
        }
    }
    let mut definitions = FxHashMap::default();
    let mut pending = Vec::new();
    for value in &values {
        vlk_ir::ir::visit::for_each_expr_read(value, &mut |read| pending.push(read));
    }
    while let Some(value) = pending.pop() {
        let Some(definition) = all.remove(&value) else {
            continue;
        };
        match definition {
            Definition::Assigned(value, _) => {
                vlk_ir::ir::visit::for_each_expr_read(value, &mut |read| pending.push(read));
            }
            Definition::Joined(args) => pending.extend(args),
            Definition::Word => {}
        }
        definitions.insert(value, definition);
    }
    Reaching {
        values,
        definitions,
    }
}

/// Whether `value`, assigned to `index`, is a φ of `index` moved by a
/// constant: a counter is as wide as what it counts from and to.
fn steps(index: u16, value: &Expr, definitions: &FxHashMap<u16, Definition<'_>>) -> bool {
    matches!(
        value,
        Expr::Bin { op: BinOp::Add | BinOp::Sub, lhs, rhs, .. }
            if matches!(rhs.as_ref(), Expr::Const(..))
                && matches!(lhs.as_ref(), Expr::Reg { index: from, .. }
                    if matches!(definitions.get(from), Some(Definition::Joined(args)) if args.contains(&index)))
    )
}

/// How wide the result of `ir` is, where its values can be followed.
/// `narrow_return` tells the callees that return a word.
pub fn returned_width(ir: &FunctionIr, narrow_return: &dyn Fn(u64) -> bool) -> Option<Returned> {
    let ssa = crate::ssa::build(ir)?;
    let Reaching {
        values,
        definitions,
    } = reaching(&ssa, narrow_return);
    let mut entry: Vec<(u16, u16)> = ssa.entry.iter().map(|(from, to)| (*from, *to)).collect();
    entry.sort_unstable();
    let mut known: FxHashMap<u16, Upper> = FxHashMap::default();
    let of = |known: &FxHashMap<u16, Upper>, value: u16| match known.get(&value) {
        Some(upper) => *upper,
        None if definitions.contains_key(&value) => Upper::NONE,
        None => entry
            .iter()
            .position(|(_, held)| *held == value)
            .map_or(Upper::PASSED, Upper::entered)
            .join(Upper::COMPUTED),
    };
    loop {
        let mut changed = false;
        for (index, definition) in &definitions {
            let read = |value: u16| of(&known, value);
            let upper = match definition {
                Definition::Assigned(value, _) if steps(*index, value, &definitions) => {
                    Upper::PASSED.join(Upper::COMPUTED)
                }
                Definition::Assigned(value, bits) if *bits <= 32 => {
                    let upper = upper(value, &read);
                    if upper.fact().hi <= mask(32) {
                        upper
                    } else {
                        Upper::ZERO.join(Upper::COMPUTED)
                    }
                }
                Definition::Assigned(value, _) => upper(value, &read),
                Definition::Joined(args) => args
                    .iter()
                    .filter(|arg| *arg != index)
                    .fold(Upper::NONE, |upper, arg| upper.join(read(*arg))),
                Definition::Word => Upper::COMPUTED,
            };
            let before = known.get(index).copied().unwrap_or_default();
            if before.join(upper) != before {
                known.insert(*index, before.join(upper));
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    let upper = values.iter().fold(Upper::NONE, |all, value| {
        all.join(upper(value, &|value| of(&known, value)))
    });
    let sign_extended = vlk_arch::arch::extends_words(ir.isa);
    let negative = upper.has(Upper::NEGATIVE);
    let width = if upper.has(Upper::OTHER)
        || upper.has(Upper::SIGN) && !sign_extended && ir.isa != Isa::PowerPc64
        || upper.has(Upper::ZERO) && sign_extended
        || upper.has(Upper::PASSED) && !negative
    {
        Width::Wide
    } else if upper.has(Upper::COMPUTED) {
        Width::Word
    } else {
        Width::Constant
    };
    let entered = entry
        .iter()
        .enumerate()
        .filter(|(number, _)| !negative && upper.0 & Upper::entered(*number).0 & !63 != 0)
        .map(|(_, (register, _))| *register)
        .collect();
    Some(Returned { width, entered })
}

/// `returned` as a word where it may be a register as it came in, the function tests that
/// register or has a caller, and neither reads more than the low word. Only for an ABI that
/// leaves the upper half of a word's register unspecified.
pub fn with_words(program: &Program, ir: &FunctionIr, addr: u64, returned: Returned) -> Returned {
    let extended = vlk_arch::arch::extends_words(ir.isa) || ir.isa == Isa::PowerPc64;
    if returned.width == Width::Wide
        || returned.entered.is_empty()
        || extended
        || vlk_arch::arch::pointer_bytes(ir.isa) != 8
    {
        return returned;
    }
    let read = |returned: u64| crate::ssa::entry_demands(ir, &[returned]);
    let (Some(tested), Some(read)) = (read(0), read(mask(32))) else {
        return returned;
    };
    let of = |demands: &FxHashMap<u16, u64>, register| demands.get(register).copied().unwrap_or(0);
    let called = !super::results::callers(program, addr).is_empty();
    let words = returned
        .entered
        .iter()
        .all(|register| (of(&tested, register) != 0 || called) && of(&read, register) <= mask(32));
    // A test of the low word alone tells of a word whoever reads the result.
    let untested = returned
        .entered
        .iter()
        .any(|register| of(&tested, register) == 0);
    if words && !super::results::upper_half_read(program, addr, untested) {
        Returned {
            width: Width::Word,
            entered: Vec::new(),
        }
    } else {
        returned
    }
}

/// Whether some return gives an address the output names, such as that of a
/// string.
pub fn returns_address(ir: &FunctionIr) -> bool {
    if ir.addresses.is_empty() {
        return false;
    }
    let Some(ssa) = crate::ssa::build(ir) else {
        return false;
    };
    let Reaching {
        values,
        definitions,
    } = reaching(&ssa, &|_| false);
    let address = |value: &Expr| super::value_width::address(value, &ir.addresses);
    let mut pending = Vec::new();
    let mut seen = rustc_hash::FxHashSet::default();
    for value in values {
        if address(value) {
            return true;
        }
        pending.extend(register(value));
    }
    while let Some(index) = pending.pop() {
        if !seen.insert(index) {
            continue;
        }
        match definitions.get(&index) {
            Some(Definition::Assigned(value, _)) => {
                if address(value) {
                    return true;
                }
                pending.extend(register(value));
            }
            Some(Definition::Joined(args)) => pending.extend(*args),
            Some(Definition::Word) | None => {}
        }
    }
    false
}

fn register(value: &Expr) -> Option<u16> {
    match value {
        Expr::Reg { index, .. } => Some(*index),
        _ => None,
    }
}

#[cfg(test)]
mod tests;
