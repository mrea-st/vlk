//! Memory accesses that may be unaligned in a function that also masks their addresses.
//!
//! An access of several bytes tells a C compiler that its address is aligned, which most
//! machine instructions do not promise. The compiler may then drop a mask of the address
//! that clears its low bits, so where one leads to memory these accesses are of a type
//! aligned to a byte.

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;
use vlk_base::target::Isa;
use vlk_ir::ir::visit::{address_terms, children, low_word};
use vlk_ir::ir::{BinOp, Expr, FunctionIr, StmtKind};
use vlk_types::types::CType;

/// The largest alignment a mask is taken for.
const LARGEST: u64 = 4096;

/// `ty` aligned to a byte, and its definition. The type may alias others, as a character
/// does.
pub(super) fn spelled(ty: &CType) -> Option<(String, String)> {
    let short = match (ty.integer(), ty.precision()) {
        (Some((bits, signed)), _) if bits > 8 => {
            format!("{}{bits}", if signed { 's' } else { 'u' })
        }
        (None, Some(precision)) => precision.name().replace(' ', "_"),
        _ => return None,
    };
    let name = format!("vlk_unaligned_{short}");
    let definition = format!("typedef {ty} {name} __attribute__((aligned(1), may_alias));");
    Some((name, definition))
}

/// The variables whose addresses, or addresses computed from theirs, are also accessed with
/// their low bits cleared.
pub(super) fn bases(
    ir: &FunctionIr,
    is_pointer: impl Fn(RegisterIndex) -> bool,
) -> FxHashSet<RegisterIndex> {
    let mut addresses = Addresses::new(ir.isa, is_pointer);
    let stmts = || ir.code.blocks.iter().flat_map(|block| &block.stmts);
    if !stmts().any(|stmt| stmt.operands().into_iter().any(masks)) {
        return FxHashSet::default();
    }
    for stmt in stmts() {
        if let StmtKind::Assign { dest, value } = &stmt.kind
            && let Some(base) = addresses.low_bits_of(value)
        {
            addresses.low_bits.insert(dest.index, base);
        }
    }
    let mut families = Families::default();
    let mut cleared = Vec::new();
    for stmt in stmts() {
        if let StmtKind::Assign { dest, value } = &stmt.kind {
            match addresses.origin(value) {
                Some(Origin::Whole(base)) => families.join(dest.index, base),
                Some(Origin::Cleared(base)) => cleared.push((dest.index, base)),
                None => {}
            }
        }
    }
    let mut accessed = Vec::new();
    for stmt in stmts() {
        if let StmtKind::Store { addr, .. } = &stmt.kind {
            accessed.push(addr);
        }
        for operand in stmt.operands() {
            loads(operand, &mut accessed);
        }
    }
    let mut masked = FxHashSet::default();
    let mut whole = FxHashSet::default();
    for address in accessed {
        match addresses.origin(address) {
            Some(Origin::Whole(base)) => whole.insert(families.of(base)),
            Some(Origin::Cleared(base)) => masked.insert(families.of(base)),
            None => false,
        };
    }
    for (variable, base) in cleared {
        if whole.contains(&families.of(variable)) {
            masked.insert(families.of(base));
        }
    }
    let variables: Vec<_> = families.0.keys().copied().chain(masked.clone()).collect();
    variables
        .into_iter()
        .filter(|variable| masked.contains(&families.of(*variable)))
        .collect()
}

/// The variable `address` is computed from, unless its low bits are cleared.
pub(super) fn base(
    address: &Expr,
    isa: Isa,
    is_pointer: impl Fn(RegisterIndex) -> bool,
) -> Option<RegisterIndex> {
    Addresses::new(isa, is_pointer).whole(address)
}

/// Whether `value` takes low bits of anything or clears them.
fn masks(value: &Expr) -> bool {
    matches!(value, Expr::Bin { op: BinOp::And, rhs, .. }
        if matches!(rhs.as_ref(), Expr::Const(mask, _) if low(*mask) || low(!mask) || low(!mask & 0xffff_ffff)))
        || children(value).into_iter().any(masks)
}

fn low(mask: u64) -> bool {
    mask != 0 && mask < LARGEST && (mask + 1).is_power_of_two()
}

fn loads<'e>(value: &'e Expr, out: &mut Vec<&'e Expr>) {
    if let Expr::Load { addr, .. } = value {
        out.push(addr);
    }
    for child in children(value) {
        loads(child, out);
    }
}

/// The variable an address is computed from.
enum Origin {
    Whole(RegisterIndex),
    /// With its low bits cleared.
    Cleared(RegisterIndex),
}

struct Addresses<F> {
    pointer: u8,
    stack_pointer: RegisterIndex,
    is_pointer: F,
    /// The variables that hold the low bits of an address, with its base.
    low_bits: FxHashMap<RegisterIndex, RegisterIndex>,
}

impl<F: Fn(RegisterIndex) -> bool> Addresses<F> {
    fn new(isa: Isa, is_pointer: F) -> Self {
        Self {
            pointer: vlk_arch::arch::pointer_bytes(isa),
            stack_pointer: vlk_arch::arch::stack_pointer(isa),
            is_pointer,
            low_bits: FxHashMap::default(),
        }
    }

    fn origin(&self, value: &Expr) -> Option<Origin> {
        let mut terms = Vec::new();
        address_terms(value, false, self.pointer, &mut terms);
        terms.retain(|(term, _)| !matches!(term, Expr::Const(..)));
        if let Some(base) = terms.iter().find_map(|(term, _)| self.cleared(term)) {
            return Some(Origin::Cleared(base));
        }
        let variables = terms.iter().filter_map(|(term, _)| match low_word(term) {
            Expr::Reg { index, .. } if *index != self.stack_pointer => Some(*index),
            _ => None,
        });
        let base = if terms.len() == 1 {
            variables.clone().next()
        } else {
            variables
                .clone()
                .find(|variable| (self.is_pointer)(*variable))
        };
        base.map(Origin::Whole)
    }

    fn whole(&self, value: &Expr) -> Option<RegisterIndex> {
        match self.origin(value)? {
            Origin::Whole(base) => Some(base),
            Origin::Cleared(_) => None,
        }
    }

    /// The base of `p & ~7` or `p - (p & 7)`.
    fn cleared(&self, term: &Expr) -> Option<RegisterIndex> {
        match low_word(term) {
            Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
                ..
            } => {
                let Expr::Const(mask, _) = rhs.as_ref() else {
                    return None;
                };
                let ones = if self.pointer == 4 {
                    u64::from(u32::MAX)
                } else {
                    u64::MAX
                };
                low(!mask & ones).then(|| self.whole(lhs)).flatten()
            }
            Expr::Bin {
                op: BinOp::Sub,
                lhs,
                rhs,
                ..
            } => {
                let bits = match low_word(rhs) {
                    Expr::Reg { index, .. } => self.low_bits.get(index).copied(),
                    bits => self.low_bits_of(bits),
                };
                bits.filter(|_| self.whole(lhs).is_some())
            }
            _ => None,
        }
    }

    fn low_bits_of(&self, value: &Expr) -> Option<RegisterIndex> {
        match value {
            Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
                ..
            } if matches!(rhs.as_ref(), Expr::Const(mask, _) if low(*mask)) => self.whole(lhs),
            _ => None,
        }
    }
}

/// Variables that hold addresses computed from one another.
#[derive(Default)]
struct Families(FxHashMap<RegisterIndex, RegisterIndex>);

impl Families {
    fn of(&mut self, mut variable: RegisterIndex) -> RegisterIndex {
        while let Some(next) = self.0.get(&variable).copied()
            && next != variable
        {
            let after = self.0.get(&next).copied().unwrap_or(next);
            self.0.insert(variable, after);
            variable = after;
        }
        variable
    }

    fn join(&mut self, one: RegisterIndex, other: RegisterIndex) {
        let (one, other) = (self.of(one), self.of(other));
        self.0.insert(other, other);
        self.0.insert(one, other);
    }
}

#[cfg(test)]
mod tests;
