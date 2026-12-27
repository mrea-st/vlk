//! How much of its return register a function's result takes: the bits above
//! the low word of every value that reaches a return, joined.

use std::ops::Deref;

use rustc_hash::FxHashMap;
use vlk_arch::arch::RegisterIndex;

use crate::ssa::Ssa;
use crate::ssa::ranges::{Fact, expression};
use vlk_base::target::Isa;
use vlk_ir::ir::semantics::{evaluate, mask, width};
use vlk_ir::ir::{BinOp, Expr, FunctionIr, StmtKind};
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
    /// Whether a word is signed, where the convention extends each word as its type says.
    pub signed: Option<bool>,
    /// The registers whose whole value on entry may be returned: the result
    /// is also as wide as each of them.
    pub entered: Vec<RegisterIndex>,
    /// Whether it is wide only for what a callee may leave in the whole register.
    pub passed: bool,
    /// Whether some return gives the constant of a negative word, as code for a
    /// result of that width does.
    negative: bool,
    /// The calls, by block and position, whose results may be returned.
    calls: Vec<(usize, usize)>,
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
    /// Whatever a callee left in a whole register.
    const PASSED: Upper = Upper(8);
    /// The constant of a negative word, written as a word.
    const NEGATIVE: Upper = Upper(16);
    /// Something besides constants below 2³¹.
    const COMPUTED: Upper = Upper(32);
    /// A count of unknown end.
    const COUNTED: Upper = Upper(64);
    /// The first of the bits that name the registers held since entry.
    const ENTERED: u32 = 7;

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
        if self.enters()
            || self.has(Upper(
                Self::SIGN.0 | Self::OTHER.0 | Self::PASSED.0 | Self::COUNTED.0,
            ))
        {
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
        !self.enters()
            && !self.has(Upper(
                Self::ZERO.0 | Self::OTHER.0 | Self::PASSED.0 | Self::COUNTED.0,
            ))
    }
}

fn upper(expr: &Expr, of: &dyn Fn(RegisterIndex) -> Upper) -> Upper {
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
        Expr::Select(select) => return upper(&select.then, of).join(upper(&select.els, of)),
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
            (BinOp::Sar, lhs, _) if upper(lhs, of).is_int() => Upper::SIGN,
            (BinOp::ModS, lhs, rhs) if upper(lhs, of).is_int() && upper(rhs, of).is_int() => {
                Upper::SIGN
            }
            // The quotient of -2³¹ and -1 is no word.
            (BinOp::DivS, lhs, rhs)
                if upper(lhs, of).is_int()
                    && upper(rhs, of).is_int()
                    && match rhs {
                        Expr::Const(divisor, _) => *divisor != u64::MAX,
                        rhs => !upper(rhs, of).has(Upper::SIGN),
                    } =>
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
    Joined(&'a [RegisterIndex]),
    /// A result a callee returns as a word.
    Word,
    /// What the call at this block and position leaves in the whole register.
    Left(usize, usize),
}

/// The definitions of the values that reach a return, through copies, sums
/// and choices as through φs.
struct Reaching<'a> {
    values: Vec<&'a Expr>,
    definitions: FxHashMap<RegisterIndex, Definition<'a>>,
}

fn reaching<'a>(ssa: &'a Ssa, narrow_return: &dyn Fn(u64) -> bool) -> Reaching<'a> {
    let mut all: FxHashMap<RegisterIndex, Definition<'a>> = FxHashMap::default();
    for phi in ssa.phis.iter().flatten() {
        all.insert(phi.value, Definition::Joined(&phi.args));
    }
    let mut values = Vec::new();
    for (block, body) in ssa.ir.code.blocks.iter().enumerate() {
        for (position, stmt) in body.stmts.iter().enumerate() {
            match &stmt.kind {
                StmtKind::Assign { dest, value, .. } => {
                    all.insert(dest.index, Definition::Assigned(value, dest.width));
                }
                StmtKind::Call(call) => {
                    let result = stmt.primary_call_output().map(|output| output.dest.index);
                    let left = ssa
                        .implicit_writes
                        .get(&(block, position))
                        .into_iter()
                        .flatten()
                        .find(|(register, _)| *register == vlk_arch::arch::RETURN)
                        .map(|(_, value)| *value);
                    if let Some(result) = result.or(left) {
                        let definition = if call.target.is_some_and(narrow_return) {
                            Definition::Word
                        } else {
                            Definition::Left(block, position)
                        };
                        all.insert(result, definition);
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
            Definition::Word | Definition::Left(..) => {}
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
fn steps(
    index: RegisterIndex,
    value: &Expr,
    definitions: &FxHashMap<RegisterIndex, Definition<'_>>,
) -> bool {
    matches!(
        value,
        Expr::Bin { op: BinOp::Add | BinOp::Sub, lhs, rhs, .. }
            if matches!(rhs.as_ref(), Expr::Const(..))
                && matches!(lhs.as_ref(), Expr::Reg { index: from, .. }
                    if matches!(definitions.get(from), Some(Definition::Joined(args)) if args.contains(&index)))
    )
}

/// How wide the result of a function in SSA form is. `narrow_return` tells the callees that
/// return a word.
pub fn returned_width(ssa: &Ssa, narrow_return: &dyn Fn(u64) -> bool) -> Returned {
    let isa = ssa.ir.isa;
    let Reaching {
        values,
        definitions,
    } = reaching(ssa, narrow_return);
    let mut entry: Vec<(RegisterIndex, RegisterIndex)> =
        ssa.entry.iter().map(|(from, to)| (*from, *to)).collect();
    entry.sort_unstable();
    let mut order: Vec<RegisterIndex> = definitions.keys().copied().collect();
    order.sort_unstable();
    // A constant may take several instructions, whose parts are wider than it.
    let mut constants: FxHashMap<RegisterIndex, u64> = FxHashMap::default();
    for index in order {
        if let Definition::Assigned(value, bits) = &definitions[&index]
            && let Some(value) = evaluate(value, &|read| constants.get(&read).copied())
        {
            constants.insert(index, value & mask(u32::from(*bits)));
        }
    }
    let mut known: FxHashMap<RegisterIndex, Upper> = FxHashMap::default();
    let of = |known: &FxHashMap<RegisterIndex, Upper>, value: RegisterIndex| match known.get(&value)
    {
        Some(upper) => *upper,
        None if definitions.contains_key(&value) => Upper::NONE,
        None => entry
            .iter()
            .position(|(_, held)| *held == value)
            .map_or(Upper::PASSED, Upper::entered)
            .join(Upper::COMPUTED),
    };
    let mut readers: FxHashMap<RegisterIndex, Vec<RegisterIndex>> = FxHashMap::default();
    for (index, definition) in &definitions {
        let mut read = |value: RegisterIndex| readers.entry(value).or_default().push(*index);
        match definition {
            Definition::Assigned(value, _) => {
                vlk_ir::ir::visit::for_each_expr_read(value, &mut read);
            }
            Definition::Joined(args) => args.iter().copied().for_each(read),
            Definition::Word | Definition::Left(..) => {}
        }
    }
    // Values are numbered as they are met from the entry on, so most are
    // settled the first time.
    let mut pending: std::collections::BTreeSet<RegisterIndex> =
        definitions.keys().copied().collect();
    while let Some(index) = pending.pop_first() {
        let definition = &definitions[&index];
        let read = |value: RegisterIndex| of(&known, value);
        let upper = match definition {
            Definition::Assigned(..) if constants.contains_key(&index) => {
                upper(&Expr::number(constants[&index]), &read)
            }
            Definition::Assigned(value, _) if steps(index, value, &definitions) => {
                Upper::COUNTED.join(Upper::COMPUTED)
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
                .filter(|arg| **arg != index)
                .fold(Upper::NONE, |upper, arg| upper.join(read(*arg))),
            Definition::Word => Upper::COMPUTED,
            Definition::Left(..) => Upper::PASSED.join(Upper::COMPUTED),
        };
        let before = known.get(&index).copied().unwrap_or_default();
        if before.join(upper) != before {
            known.insert(index, before.join(upper));
            pending.extend(readers.get(&index).into_iter().flatten());
        }
    }
    let upper = values.iter().fold(Upper::NONE, |all, value| {
        all.join(upper(value, &|value| of(&known, value)))
    });
    let sign_extended = vlk_arch::arch::extends_words(isa);
    let negative = upper.has(Upper::NEGATIVE);
    // A word is extended one way by its type, on PowerPC by either.
    let by_type = isa == Isa::PowerPc64;
    let wide = upper.has(Upper::OTHER)
        || upper.has(Upper::SIGN) && !sign_extended && (!by_type || upper.has(Upper::ZERO))
        || upper.has(Upper::ZERO) && sign_extended
        || upper.has(Upper::COUNTED) && !negative;
    let signed = [(Upper::ZERO, false), (Upper::SIGN, true)]
        .into_iter()
        .find_map(|(extended, signed)| (by_type && !wide && upper.has(extended)).then_some(signed));
    let passed = !wide && upper.has(Upper::PASSED);
    let width = if wide || passed {
        Width::Wide
    } else if upper.has(Upper::COMPUTED) {
        Width::Word
    } else {
        Width::Constant
    };
    let entered = entry
        .iter()
        .enumerate()
        .filter(|(number, _)| upper.0 & Upper::entered(*number).0 & !(Upper::entered(0).0 - 1) != 0)
        .map(|(_, (register, _))| *register)
        .collect();
    let mut calls: Vec<_> = definitions
        .values()
        .filter_map(|definition| match definition {
            Definition::Left(block, position) => Some((*block, *position)),
            _ => None,
        })
        .collect();
    calls.sort_unstable();
    Returned {
        width,
        signed,
        entered,
        passed,
        negative,
        calls,
    }
}

/// `returned` as a word where it may be a register as it came in or as a callee left it, the
/// function tests that register, returns a negative word elsewhere or has a caller, and none
/// reads more than the low word. A callee declared to return more makes the constant of such a
/// word a wide one. Only for an ABI that leaves the upper half of a word's register unspecified.
/// `ssa` is the SSA form of `ir`, which is asked for only where that is open.
pub fn with_words(
    program: &Program,
    ir: &impl Deref<Target = FunctionIr>,
    ssa: &Ssa,
    addr: u64,
    returned: Returned,
) -> Returned {
    let open = !returned.entered.is_empty() && returned.width != Width::Wide || returned.passed;
    if !open || !vlk_arch::arch::leaves_upper_half(ssa.ir.isa) {
        return returned;
    }
    let negative = returned.negative
        && !returned.calls.iter().any(|(block, position)| {
            declared_wide(program, &ir.code.blocks[*block].stmts[*position])
        });
    let shown = negative || !crate::lift::transfers::callers(program, addr).is_empty();
    // A test of the low word alone, or a negative word returned elsewhere, tells of a word
    // whoever reads the result.
    let mut untested = returned.passed && !negative;
    let mut words = shown || !returned.passed;
    if words && !returned.entered.is_empty() {
        let demands = crate::ssa::entry_demands_in(&**ir, |_| Some(ssa), [&[0], &[mask(32)]]);
        let Some([tested, read]) = demands else {
            return returned;
        };
        let of = |demands: &FxHashMap<RegisterIndex, u64>, register| {
            demands.get(register).copied().unwrap_or(0)
        };
        for register in &returned.entered {
            let test = of(&tested, register) != 0;
            untested |= !test && !negative;
            words &= (test || shown) && of(&read, register) <= mask(32);
        }
    }
    if words && !super::results::read_past(program, addr, mask(32), untested) {
        Returned {
            width: Width::Word,
            entered: Vec::new(),
            passed: false,
            ..returned
        }
    } else {
        returned
    }
}

/// Whether the callee of `call` is declared to return more than a word.
fn declared_wide(program: &Program, call: &vlk_ir::ir::Stmt) -> bool {
    let image = program.image();
    let model = vlk_arch::arch::DataModel::of(image.isa, image.format);
    let wide = |ty: &vlk_types::types::CType| {
        ty.is_pointer() || ty.integer_in(model).is_some_and(|(bits, _)| bits > 32)
    };
    match vlk_prototypes::prototypes::called(image, call) {
        Some(prototype) => wide(&prototype.ret),
        None => call
            .call()
            .and_then(|call| super::declared_result::declared_result(program, call.target?))
            .is_some_and(|ty| wide(&ty)),
    }
}

/// Whether some return gives an address the output names, such as that of a
/// string.
pub fn returns_address(ir: &FunctionIr) -> bool {
    let Some(ssa) = crate::ssa::build(ir) else {
        return false;
    };
    let Reaching {
        values,
        definitions,
    } = reaching(&ssa, &|_| false);
    let address = |value: &Expr| crate::types::value_width::address(value, &ir.code.addresses);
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
            Some(Definition::Word | Definition::Left(..)) | None => {}
        }
    }
    false
}

fn register(value: &Expr) -> Option<RegisterIndex> {
    match value {
        Expr::Reg { index, .. } => Some(*index),
        _ => None,
    }
}

#[cfg(test)]
mod tests;
