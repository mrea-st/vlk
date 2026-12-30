//! What the operations of a function tell of the signs of its values.

use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::semantics::mask;
use vlk_ir::ir::{BinOp, Expr, FunctionIr, Select};
use vlk_types::types::CType;

#[derive(Default)]
pub(crate) struct SignEvidence {
    pub(crate) signed: rustc_hash::FxHashSet<RegisterIndex>,
    pub(crate) unsigned: rustc_hash::FxHashSet<RegisterIndex>,
    /// Registers read by operations whose exact bits require unsigned C arithmetic.
    pub(crate) wrapping: rustc_hash::FxHashSet<RegisterIndex>,
    pub(crate) counts: rustc_hash::FxHashMap<RegisterIndex, (usize, usize)>,
    pub(crate) any_unsigned: bool,
    /// Local C declarations also account for left shifts.
    variables: bool,
    /// Registers that hold addresses of a 32-bit target. C adds an index to one with its
    /// sign, at the width of the host's pointers, and shifts only the wide value.
    addresses: rustc_hash::FxHashSet<RegisterIndex>,
    /// Registers compared unsigned with a constant.
    range_checked: rustc_hash::FxHashSet<RegisterIndex>,
    /// The offset and width of each load from the stack on entry that a signed operation reads.
    pub(crate) signed_slots: rustc_hash::FxHashSet<(i64, u8)>,
    stack_pointer: Option<RegisterIndex>,
    /// The convention holds an unsigned word sign-extended too.
    words_extended: bool,
}

impl SignEvidence {
    pub(crate) fn of(ir: &FunctionIr) -> Self {
        Self::default().collect(ir)
    }

    pub(crate) fn of_variables(ir: &FunctionIr) -> Self {
        Self {
            variables: true,
            addresses: narrow_addresses(ir),
            ..Self::default()
        }
        .collect(ir)
    }

    fn collect(mut self, ir: &FunctionIr) -> Self {
        use vlk_ir::ir::StmtKind;
        self.stack_pointer = (!ir.declaration.stack_params.is_empty())
            .then(|| vlk_arch::arch::stack_pointer(ir.isa));
        self.words_extended = extends_unsigned_words(ir.declaration.convention);
        let mut offsets = Vec::new();
        for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
            match &stmt.kind {
                StmtKind::Assign { dest, value, .. } if constant_offset(value).is_some() => {
                    offsets.push((dest.index, value));
                }
                StmtKind::Store {
                    addr, value, width, ..
                } => {
                    self.walk_address(addr);
                    self.walk_demanded(value, mask(u32::from(*width) * 8));
                }
                StmtKind::Assign { dest, value, .. } if self.addresses.contains(&dest.index) => {
                    self.walk_address(value);
                }
                StmtKind::Brif { cond, lhs, rhs, .. } => self.compare(*cond, lhs, rhs),
                _ => {
                    for value in stmt.operands() {
                        self.walk(value);
                    }
                }
            }
        }
        // `x - low <=u high - low` tests `low <= x <= high` for either sign of `x`,
        // so the offset tells nothing of it.
        let written_once = std::cell::LazyCell::new(|| written_once(ir));
        for (dest, value) in offsets {
            let checked = |dest| self.range_checked.contains(dest) && written_once.contains(dest);
            match constant_offset(value) {
                Some(offset) if checked(&dest) => self.walk(offset),
                _ => self.walk(value),
            }
        }
        self
    }

    /// Counts what is told of a variable written once for the registers its value is a
    /// copy, a sum, a difference or a product of: the name alone hides them.
    pub(crate) fn follow_names(&mut self, ir: &FunctionIr) {
        let mut values = rustc_hash::FxHashMap::default();
        for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
            vlk_ir::ir::visit::for_each_write(stmt, |register| {
                values
                    .entry(register)
                    .and_modify(|value| *value = None)
                    .or_insert(match &stmt.kind {
                        vlk_ir::ir::StmtKind::Assign { value, .. } => Some(value),
                        _ => None,
                    });
            });
        }
        let mut pending: Vec<(RegisterIndex, bool)> =
            (self.signed.iter().map(|register| (*register, true)))
                .chain(self.unsigned.iter().map(|register| (*register, false)))
                .collect();
        while let Some((register, signed)) = pending.pop() {
            let Some(Some(value)) = values.get(&register) else {
                continue;
            };
            // An offset compared unsigned tests a range, whatever the sign.
            if !signed && constant_offset(value).is_some() {
                continue;
            }
            let mut terms = Vec::new();
            computed_from(value, &mut terms);
            if signed {
                for term in &terms {
                    self.note_signed_slots(term);
                }
            }
            let known = if signed {
                &mut self.signed
            } else {
                &mut self.unsigned
            };
            pending.extend(
                registers(&terms)
                    .filter(|register| known.insert(*register))
                    .map(|register| (register, signed)),
            );
        }
    }

    fn note(&mut self, signed: bool, operands: &[&vlk_ir::ir::Expr]) {
        let mut read = rustc_hash::FxHashSet::default();
        for operand in operands {
            vlk_ir::ir::visit::collect_reads(operand, &mut read);
        }
        for index in &read {
            let (signed_reads, unsigned_reads) = self.counts.entry(*index).or_default();
            if signed {
                *signed_reads += 1;
            } else {
                *unsigned_reads += 1;
            }
        }
        if signed {
            for operand in operands {
                self.note_signed_slots(operand);
            }
            self.signed.extend(read);
        } else {
            self.any_unsigned = true;
            self.unsigned.extend(read);
        }
    }

    fn note_signed_slots(&mut self, value: &vlk_ir::ir::Expr) {
        let Some(sp) = self.stack_pointer else {
            return;
        };
        if let vlk_ir::ir::Expr::Load { addr, width, .. } = value {
            // The sign of what is loaded tells nothing of the address.
            self.signed_slots
                .extend(vlk_ir::ir::memory::sp_offset(addr, sp).map(|offset| (offset, *width)));
            return;
        }
        for child in vlk_ir::ir::visit::children(value) {
            self.note_signed_slots(child);
        }
    }

    pub(crate) fn mostly_signed(&self, index: RegisterIndex) -> bool {
        self.counts
            .get(&index)
            .is_none_or(|(signed, unsigned)| signed >= unsigned)
    }

    fn compare(&mut self, cond: vlk_ir::ir::Cond, lhs: &vlk_ir::ir::Expr, rhs: &vlk_ir::ir::Expr) {
        use vlk_ir::ir::Cond;
        // The test of a range, as in `collect`.
        if matches!(cond, Cond::Cc | Cond::Cs | Cond::Hi | Cond::Ls)
            && matches!(rhs, vlk_ir::ir::Expr::Const(..))
            && let Some(offset) = constant_offset(lhs)
        {
            return self.walk(offset);
        }
        match cond {
            Cond::Lt | Cond::Le | Cond::Gt | Cond::Ge => self.note(true, &[lhs, rhs]),
            Cond::Cc | Cond::Cs | Cond::Hi | Cond::Ls => {
                self.note(false, &[lhs, rhs]);
                for (value, bound) in [(lhs, rhs), (rhs, lhs)] {
                    if matches!(bound, vlk_ir::ir::Expr::Const(..))
                        && let vlk_ir::ir::Expr::Reg { index, .. } =
                            vlk_ir::ir::visit::untruncated(value)
                    {
                        self.range_checked.insert(*index);
                    }
                }
            }
            _ => {}
        }
        self.walk(lhs);
        self.walk(rhs);
    }

    fn walk_address(&mut self, addr: &vlk_ir::ir::Expr) {
        use vlk_ir::ir::visit::{address_terms, collect_reads, scaled};
        let mut terms = Vec::new();
        address_terms(addr, false, 4, &mut terms);
        let based = terms.iter().any(|(term, _)| {
            matches!(term, vlk_ir::ir::Expr::Reg { index, .. } if self.addresses.contains(index))
        });
        if !based {
            return self.walk(addr);
        }
        for (term, _) in terms {
            self.wrap(term);
            match scaled(term) {
                (index, 2..) => {
                    collect_reads(index, &mut self.signed);
                    self.walk(index);
                }
                _ => self.walk(term),
            }
        }
    }

    fn walk(&mut self, expr: &vlk_ir::ir::Expr) {
        self.walk_demanded(expr, u64::MAX);
    }

    /// Notes what `expr` tells of the signs of the registers it reads,
    /// where only the bits of it in `demanded` are used: a shift right
    /// whose used bits are the same whether it is arithmetic or logical,
    /// as in a field taken from the top of a word, tells nothing.
    pub(crate) fn walk_demanded(&mut self, expr: &vlk_ir::ir::Expr, demanded: u64) {
        use vlk_ir::ir::{BinOp, Expr};
        if let Some(Select {
            cond,
            lhs,
            rhs,
            then,
            els,
            ..
        }) = expr.as_select()
        {
            self.compare(*cond, lhs, rhs);
            self.walk(then);
            self.walk(els);
            return;
        }
        let shifted_in = |op: BinOp, lhs: &Expr, rhs: &Expr| match rhs {
            Expr::Const(count @ 1..64, _) => {
                // What carries out of a word stays in the value until a mask cuts it off.
                let carries = op == BinOp::Shr
                    && matches!(
                        lhs,
                        Expr::Bin {
                            op: BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Shl,
                            ..
                        }
                    );
                let width = if carries {
                    64
                } else {
                    vlk_ir::ir::semantics::width(lhs).clamp(1, 64)
                };
                let count = (*count as u32).min(width);
                Some(demanded & (mask(width) & !mask(width - count)) != 0)
            }
            _ => None,
        };
        match expr {
            Expr::Bin { op, lhs, rhs, .. } => {
                if !(1..32).contains(&vlk_ir::ir::semantics::width(expr)) {
                    match op {
                        BinOp::Add | BinOp::Sub | BinOp::Mul => {
                            self.wrap(lhs);
                            self.wrap(rhs);
                        }
                        BinOp::Shl => self.wrap(lhs),
                        _ => {}
                    }
                }
                match op {
                    BinOp::DivS | BinOp::ModS | BinOp::MulHighS => self.note(true, &[lhs, rhs]),
                    BinOp::DivU | BinOp::ModU | BinOp::MulHigh => self.note(false, &[lhs, rhs]),
                    BinOp::Sar | BinOp::Shr if shifted_in(*op, lhs, rhs) == Some(false) => {}
                    BinOp::Sar => self.note(true, &[lhs]),
                    // Shifting the top bit down tests the sign.
                    BinOp::Shr
                        if !self.variables && matches!(rhs.as_ref(), Expr::Const(31 | 63, _)) =>
                    {
                        self.note(true, &[lhs])
                    }
                    BinOp::Shr => self.note(false, &[lhs]),
                    BinOp::Shl if self.variables => self.note(false, &[lhs]),
                    _ => {}
                }
            }
            Expr::SignExtend { width: 4, .. } if self.words_extended => {}
            Expr::SignExtend { value, .. } => self.note(true, &[value]),
            Expr::Apply {
                op: vlk_ir::ir::Operation::IntToFloat { signed, bits, .. },
                args,
            } => {
                let bits = u32::from(*bits);
                let value = vlk_ir::ir::visit::low_word(&args[0]);
                let whole = vlk_ir::ir::semantics::width(value) <= bits;
                // A part of a word tells nothing of the word.
                if whole && !matches!(value, Expr::Bin { op: BinOp::And, .. }) {
                    // A word converted at twice its width has its upper half clear.
                    let wider = vlk_ir::ir::semantics::width(&args[0]) < bits;
                    self.note(*signed && !wider, &[value]);
                }
            }
            _ => {}
        }
        // A rotation moves bits around whatever their sign, though C
        // writes its shift right as a logical one.
        if let Some((rotated, left)) = rotation(expr) {
            self.walk(rotated);
            self.walk_demanded(left, demanded);
            return;
        }
        match expr {
            Expr::Bin { op, lhs, rhs, .. } => {
                let (left, right) = match (op, rhs.as_ref()) {
                    (BinOp::And, rhs) if let Some(mask) = rhs.known_bits() => {
                        (demanded & mask, u64::MAX)
                    }
                    (BinOp::Or | BinOp::Xor, _) => (demanded, demanded),
                    // Carries only move up.
                    (BinOp::Add | BinOp::Sub | BinOp::Mul, _) => {
                        let below = mask(64 - demanded.leading_zeros());
                        (below, below)
                    }
                    (BinOp::Shl, Expr::Const(count @ 0..64, _)) => (demanded >> count, u64::MAX),
                    (BinOp::Shr | BinOp::Sar, Expr::Const(count @ 0..64, _)) => {
                        // An arithmetic shift copies the top bit into the bits it shifts in.
                        let width = vlk_ir::ir::semantics::width(lhs).clamp(1, 64);
                        let top = if *op == BinOp::Sar && shifted_in(*op, lhs, rhs) == Some(true) {
                            1u64 << (width - 1)
                        } else {
                            0
                        };
                        ((demanded << count) | top, u64::MAX)
                    }
                    _ => (u64::MAX, u64::MAX),
                };
                self.walk_demanded(lhs, left);
                self.walk_demanded(rhs, right);
            }
            Expr::SignExtend { value, width } => {
                self.walk_demanded(value, mask(u32::from(*width) * 8));
            }
            Expr::Load { addr, .. } => self.walk_address(addr),
            _ => {
                for child in vlk_ir::ir::visit::children(expr) {
                    self.walk(child);
                }
            }
        }
    }

    /// Notes the registers `expr`, an operand of wrapping arithmetic, reads,
    /// past the bits below bit 31 that a mask or a narrow read takes from
    /// one: those are the same whatever its sign, and C computes on them
    /// without a cast.
    fn wrap(&mut self, expr: &vlk_ir::ir::Expr) {
        use vlk_ir::ir::{BinOp, Expr};
        match expr {
            Expr::Bin {
                op: BinOp::And,
                rhs,
                ..
            } if rhs.known_bits().is_some_and(|mask| mask < 1 << 31) => {}
            Expr::Reg { width: ..32, .. } => {}
            Expr::Reg { index, .. } => {
                self.wrapping.insert(*index);
            }
            _ => {
                for child in vlk_ir::ir::visit::children(expr) {
                    self.wrap(child);
                }
            }
        }
    }
}

/// The registers that one statement of `ir` alone writes.
fn written_once(ir: &FunctionIr) -> rustc_hash::FxHashSet<RegisterIndex> {
    let mut writers = rustc_hash::FxHashMap::default();
    let stmts = ir.code.blocks.iter().flat_map(|block| &block.stmts);
    for (position, stmt) in stmts.enumerate() {
        vlk_ir::ir::visit::for_each_write(stmt, |register| {
            let (first, alone) = writers.entry(register).or_insert((position, true));
            *alone &= *first == position;
        });
    }
    writers.retain(|_, (_, alone)| *alone);
    writers.into_keys().collect()
}

/// From here on a word is a small negative number, such as the -1 or the error number a
/// function fails with.
pub(crate) const SMALL_NEGATIVE: u64 = 0xffff_f000;

/// Whether `convention` holds an unsigned word sign-extended in a register, as it holds a
/// signed one: there an extension tells nothing of the sign.
fn extends_unsigned_words(convention: vlk_types::types::Convention) -> bool {
    convention
        .argument_extension(&CType::U32)
        .is_some_and(|extension| extension.signed)
}

/// Whether the low `bits` of `value` are what a signed operation gives, whatever its
/// operands are computed with.
pub(crate) fn signed_operation(value: &Expr, bits: u32) -> bool {
    let value = match vlk_ir::ir::visit::untruncated(value) {
        Expr::SignExtend { value, width } if u32::from(*width) * 8 == bits => {
            vlk_ir::ir::visit::untruncated(value)
        }
        value => value,
    };
    match value {
        Expr::Bin {
            op: BinOp::DivS | BinOp::ModS,
            ..
        } => true,
        // A shift of a wider value may only take the bits above out of it.
        Expr::Bin {
            op: BinOp::Sar,
            lhs,
            ..
        } => match vlk_ir::ir::visit::untruncated(lhs) {
            Expr::SignExtend { width, .. } => u32::from(*width) * 8 <= bits,
            lhs => vlk_ir::ir::semantics::width(lhs) <= bits,
        },
        _ => false,
    }
}

/// The registers `ir` reads and writes memory through, where an address has 32 bits.
fn narrow_addresses(ir: &FunctionIr) -> rustc_hash::FxHashSet<RegisterIndex> {
    if vlk_arch::arch::pointer_bytes(ir.isa) != 4 {
        return rustc_hash::FxHashSet::default();
    }
    ir.code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .flat_map(|stmt| {
            let stored = match &stmt.kind {
                vlk_ir::ir::StmtKind::Store { addr, .. } => Some(addr),
                _ => None,
            };
            let loaded = vlk_ir::ir::visit::statement_loads(stmt);
            stored
                .into_iter()
                .chain(loaded.into_iter().map(|(addr, _)| addr))
        })
        .filter_map(crate::types::variables::base)
        .collect()
}

/// Whether `value` is a sum or a difference with a parameter among its terms that a signed
/// operation reads.
pub(crate) fn sums_signed(
    ir: &FunctionIr,
    value: &vlk_ir::ir::Expr,
    evidence: &SignEvidence,
) -> bool {
    use vlk_ir::ir::{BinOp, Expr};
    let value = vlk_ir::ir::visit::untruncated(value);
    if !matches!(
        value,
        Expr::Bin {
            op: BinOp::Add | BinOp::Sub,
            ..
        }
    ) {
        return false;
    }
    let mut terms = Vec::new();
    computed_from(value, &mut terms);
    registers(&terms).any(|register| {
        evidence.signed.contains(&register)
            && ir
                .declaration
                .params
                .iter()
                .any(|param| param.index == register)
    })
}

fn registers(terms: &[&vlk_ir::ir::Expr]) -> impl Iterator<Item = RegisterIndex> {
    terms.iter().filter_map(|term| match term {
        vlk_ir::ir::Expr::Reg { index, .. } => Some(*index),
        _ => None,
    })
}

/// The registers and loads `expr` is a copy, a sum, a difference or a product of.
fn computed_from<'a>(expr: &'a vlk_ir::ir::Expr, terms: &mut Vec<&'a vlk_ir::ir::Expr>) {
    use vlk_ir::ir::{BinOp, Expr};
    match vlk_ir::ir::visit::untruncated(expr) {
        term @ (Expr::Reg { .. } | Expr::Load { .. }) => terms.push(term),
        Expr::Bin {
            op: BinOp::Add | BinOp::Sub | BinOp::Mul,
            lhs,
            rhs,
            ..
        } => {
            computed_from(lhs, terms);
            computed_from(rhs, terms);
        }
        // A product by a power of two.
        Expr::Bin {
            op: BinOp::Shl,
            lhs,
            rhs,
            ..
        } if matches!(rhs.as_ref(), Expr::Const(..)) => computed_from(lhs, terms),
        _ => {}
    }
}

/// The value a rotation `x >> k | x << (w - k)` of a `w`-bit `x` turns,
/// and its shift left.
fn rotation(expr: &vlk_ir::ir::Expr) -> Option<(&vlk_ir::ir::Expr, &vlk_ir::ir::Expr)> {
    use vlk_ir::ir::{BinOp, Expr};
    let Expr::Bin {
        op: BinOp::Or,
        lhs,
        rhs,
        ..
    } = expr
    else {
        return None;
    };
    [(lhs, rhs), (rhs, lhs)]
        .into_iter()
        .find_map(|(right, left)| {
            let (
                Expr::Bin {
                    op: BinOp::Shr,
                    lhs: value,
                    rhs: down,
                    ..
                },
                Expr::Bin {
                    op: BinOp::Shl,
                    lhs: other,
                    rhs: up,
                    ..
                },
            ) = (right.as_ref(), left.as_ref())
            else {
                return None;
            };
            let (Expr::Const(down, _), Expr::Const(up, _)) = (down.as_ref(), up.as_ref()) else {
                return None;
            };
            (value == other
                && *down > 0
                && down.checked_add(*up) == Some(u64::from(vlk_ir::ir::semantics::width(value))))
            .then_some((value.as_ref(), left.as_ref()))
        })
}

/// The value `expr` offsets by a constant, under a mask to its width.
pub(crate) fn constant_offset(expr: &vlk_ir::ir::Expr) -> Option<&vlk_ir::ir::Expr> {
    use vlk_ir::ir::{BinOp, Expr};
    match vlk_ir::ir::visit::untruncated(expr) {
        Expr::Bin {
            op: BinOp::Add | BinOp::Sub,
            lhs,
            rhs,
            ..
        } if matches!(rhs.as_ref(), Expr::Const(..)) => Some(lhs),
        _ => None,
    }
}
