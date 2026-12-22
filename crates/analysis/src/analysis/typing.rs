use vlk_arch::arch;
use vlk_ir::ir::FunctionIr;
use vlk_types::types::{CType, Param};

pub(crate) fn apply_width_types(
    ir: &mut FunctionIr,
    uniform_32: &rustc_hash::FxHashSet<u16>,
    narrow_return: crate::passes::widths::NarrowReturn<'_>,
) {
    let outputs = live_call_outputs(ir);
    let entry = call_output_entry_demands(ir, &outputs);
    let demands = std::cell::OnceCell::new();
    // A register only ever written, or only ever read, at 32 bits holds a 32-bit value.
    let narrow = |ir: &FunctionIr, index: u16| -> bool {
        uniform_32.contains(&index) || narrow_only(ir, index, &outputs, entry.as_ref(), &demands)
    };
    // The return type is re-decided from the optimized body, whose passes may
    // have removed or exposed the 32-bit writes the earlier guess relied on.
    let ret_is_wide = returns_wide(ir, narrow_return, &outputs, entry.as_ref(), &demands);
    let narrow_return = !ret_is_wide && ir.ret_type == CType::U64;
    let widen_return = ret_is_wide && ir.ret_type.is_32_bit_int();
    let decided: Vec<bool> = ir
        .params
        .iter()
        .map(|param| narrow(ir, param.index) && !param.ty.is_pointer() && param.ty != CType::I32)
        .collect();
    let evidence = SignEvidence::of(ir);
    // Without an unsigned operation on it, an integer is most likely signed,
    // as C's `int` and `long` are.
    let signed: Vec<bool> = ir
        .params
        .iter()
        .map(|param| {
            !param.ty.is_pointer()
                && (ir.signed_params.contains(&param.index)
                    || evidence.signed.contains(&param.index)
                    || (!evidence.unsigned.contains(&param.index)
                        && !(evidence.wrapping.contains(&param.index)
                            && param.ty.integer().is_some_and(|(bits, _)| bits >= 32))))
        })
        .collect();
    for ((param, narrow), signed) in ir
        .params
        .iter_mut()
        .zip(decided.iter().copied())
        .zip(signed.iter().copied())
    {
        if matches!(param.ty, CType::Named(_)) {
            continue;
        }
        if signed {
            if param.ty == CType::U32 || (param.ty == CType::U64 && narrow) {
                param.ty = CType::I32;
            } else if param.ty == CType::U64 {
                param.ty = CType::I64;
            }
        } else if narrow || param.ty == CType::I32 {
            param.ty = CType::U32;
        } else if param.ty == CType::I64 {
            param.ty = CType::U64;
        }
    }
    // Heuristic: if any parameter is compared as signed, a narrowed return is signed too.
    let signed_ret = !ir.signed_params.is_empty();
    if narrow_return {
        ir.ret_type = if signed_ret { CType::I32 } else { CType::U32 };
    }
    if widen_return {
        ir.ret_type = if ir.ret_type == CType::I32 {
            CType::I64
        } else {
            CType::U64
        };
    }
    let mut returned = SignEvidence::default();
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        if let vlk_ir::ir::Stmt::Ret { value, .. } = stmt {
            returned.walk(value);
            // Widening a zero-extended constant must not turn it negative.
            if matches!(value, vlk_ir::ir::Expr::Const(value) if *value > i32::MAX as u64 && *value <= u32::MAX as u64)
            {
                returned.any_unsigned = true;
            }
        }
    }
    if !returned.any_unsigned {
        if ir.ret_type == CType::U32 {
            ir.ret_type = CType::I32;
        } else if ir.ret_type == CType::U64 {
            ir.ret_type = CType::I64;
        }
    }
}

#[derive(Default)]
pub(crate) struct SignEvidence {
    pub(crate) signed: rustc_hash::FxHashSet<u16>,
    pub(crate) unsigned: rustc_hash::FxHashSet<u16>,
    /// Registers read by operations whose exact bits require unsigned C arithmetic.
    pub(crate) wrapping: rustc_hash::FxHashSet<u16>,
    pub(crate) counts: rustc_hash::FxHashMap<u16, (usize, usize)>,
    any_unsigned: bool,
    /// Local C declarations also account for left shifts.
    variables: bool,
    /// Registers compared unsigned with a constant.
    range_checked: rustc_hash::FxHashSet<u16>,
}

impl SignEvidence {
    pub(crate) fn of(ir: &FunctionIr) -> Self {
        Self::default().collect(ir)
    }

    pub(crate) fn of_variables(ir: &FunctionIr) -> Self {
        Self {
            variables: true,
            ..Self::default()
        }
        .collect(ir)
    }

    fn collect(mut self, ir: &FunctionIr) -> Self {
        use vlk_ir::ir::Stmt;
        let mut offsets = Vec::new();
        for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
            match stmt {
                Stmt::Assign { dest, value, .. } if constant_offset(value).is_some() => {
                    offsets.push((dest.index, value));
                }
                Stmt::Assign { value, .. } | Stmt::Ret { value, .. } => self.walk(value),
                Stmt::Store {
                    addr, value, width, ..
                } => {
                    self.walk(addr);
                    self.walk_demanded(value, low_bits(u32::from(*width) * 8));
                }
                Stmt::Brif { cond, lhs, rhs, .. } => {
                    self.compare(*cond, lhs, rhs);
                    self.walk(lhs);
                    self.walk(rhs);
                }
                Stmt::Switch { index, .. } => self.walk(index),
                Stmt::Call { .. } => {
                    for value in stmt.operands() {
                        self.walk(value);
                    }
                }
                _ => {}
            }
        }
        // `x - low <=u high - low` tests `low <= x <= high` for either sign of `x`,
        // so the offset tells nothing of it.
        for (dest, value) in offsets {
            let checked = self.range_checked.contains(&dest)
                && ir
                    .blocks
                    .iter()
                    .flat_map(|block| &block.stmts)
                    .filter(|stmt| vlk_ir::ir::visit::statement_writes_register(stmt, dest))
                    .count()
                    == 1;
            match constant_offset(value) {
                Some(offset) if checked => self.walk(offset),
                _ => self.walk(value),
            }
        }
        self
    }

    fn note(&mut self, signed: bool, operands: &[&vlk_ir::ir::Expr]) {
        let mut read = rustc_hash::FxHashSet::default();
        for operand in operands {
            vlk_ir::ir::visit::expr_reads(operand, &mut read);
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
            self.signed.extend(read);
        } else {
            self.any_unsigned = true;
            self.unsigned.extend(read);
        }
    }

    pub(crate) fn mostly_signed(&self, index: u16) -> bool {
        self.counts
            .get(&index)
            .is_none_or(|(signed, unsigned)| signed >= unsigned)
    }

    fn compare(&mut self, cond: vlk_ir::ir::Cond, lhs: &vlk_ir::ir::Expr, rhs: &vlk_ir::ir::Expr) {
        use vlk_ir::ir::Cond;
        match cond {
            Cond::Lt | Cond::Le | Cond::Gt | Cond::Ge => self.note(true, &[lhs, rhs]),
            Cond::Cc | Cond::Cs | Cond::Hi | Cond::Ls => {
                self.note(false, &[lhs, rhs]);
                for (value, bound) in [(lhs, rhs), (rhs, lhs)] {
                    if matches!(bound, vlk_ir::ir::Expr::Const(_))
                        && let vlk_ir::ir::Expr::Reg { index, .. } =
                            crate::passes::memory::strip_mask(value)
                    {
                        self.range_checked.insert(*index);
                    }
                }
            }
            _ => {}
        }
    }

    fn walk(&mut self, expr: &vlk_ir::ir::Expr) {
        self.walk_demanded(expr, u64::MAX);
    }

    /// Notes what `expr` tells of the signs of the registers it reads,
    /// where only the bits of it in `demanded` are used: a shift right
    /// whose used bits are the same whether it is arithmetic or logical,
    /// as in a field taken from the top of a word, tells nothing.
    fn walk_demanded(&mut self, expr: &vlk_ir::ir::Expr, demanded: u64) {
        use vlk_ir::ir::{BinOp, Expr};
        let shifted_in = |lhs: &Expr, rhs: &Expr| match rhs {
            Expr::Const(count @ 1..64) => {
                let width = vlk_ir::ir::semantics::width(lhs).clamp(1, 64);
                let count = (*count as u32).min(width);
                Some(demanded & (low_bits(width) & !low_bits(width - count)) != 0)
            }
            _ => None,
        };
        match expr {
            Expr::Bin { op, lhs, rhs } => {
                if vlk_ir::ir::semantics::operand_width(lhs, rhs) >= 32 {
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
                    BinOp::Sar | BinOp::Shr if shifted_in(lhs, rhs) == Some(false) => {}
                    BinOp::Sar => self.note(true, &[lhs]),
                    // Shifting the top bit down tests the sign.
                    BinOp::Shr
                        if !self.variables && matches!(rhs.as_ref(), Expr::Const(31 | 63)) =>
                    {
                        self.note(true, &[lhs])
                    }
                    BinOp::Shr => self.note(false, &[lhs]),
                    BinOp::Shl if self.variables => self.note(false, &[lhs]),
                    _ => {}
                }
            }
            Expr::SignExtend { value, .. } => self.note(true, &[value]),
            Expr::Select { cond, lhs, rhs, .. } => self.compare(*cond, lhs, rhs),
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
            Expr::Bin { op, lhs, rhs } => {
                let (left, right) = match (op, rhs.as_ref()) {
                    (BinOp::And, Expr::Const(mask)) => (demanded & mask, u64::MAX),
                    (BinOp::Or | BinOp::Xor, _) => (demanded, demanded),
                    // Carries only move up.
                    (BinOp::Add | BinOp::Sub | BinOp::Mul, _) => {
                        let below = low_bits(64 - demanded.leading_zeros());
                        (below, below)
                    }
                    (BinOp::Shl, Expr::Const(count @ 0..64)) => (demanded >> count, u64::MAX),
                    (BinOp::Shr | BinOp::Sar, Expr::Const(count @ 0..64)) => {
                        // An arithmetic shift copies the top bit into the bits it shifts in.
                        let width = vlk_ir::ir::semantics::width(lhs).clamp(1, 64);
                        let top = if *op == BinOp::Sar && shifted_in(lhs, rhs) == Some(true) {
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
                self.walk_demanded(value, low_bits(u32::from(*width) * 8));
            }
            _ => {
                for child in vlk_ir::ir::visit::children(expr) {
                    self.walk(child);
                }
            }
        }
    }

    /// Notes the registers `expr`, an operand of wrapping arithmetic, reads,
    /// past the bits a mask below bit 31 takes from one: those are the
    /// same whatever its sign, and C computes on them without a cast.
    fn wrap(&mut self, expr: &vlk_ir::ir::Expr) {
        use vlk_ir::ir::{BinOp, Expr};
        match expr {
            Expr::Bin {
                op: BinOp::And,
                rhs,
                ..
            } if matches!(rhs.as_ref(), Expr::Const(mask) if *mask < 1 << 31) => {}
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

/// The value a rotation `x >> k | x << (w - k)` of a `w`-bit `x` turns,
/// and its shift left.
fn rotation(expr: &vlk_ir::ir::Expr) -> Option<(&vlk_ir::ir::Expr, &vlk_ir::ir::Expr)> {
    use vlk_ir::ir::{BinOp, Expr};
    let Expr::Bin {
        op: BinOp::Or,
        lhs,
        rhs,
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
                },
                Expr::Bin {
                    op: BinOp::Shl,
                    lhs: other,
                    rhs: up,
                },
            ) = (right.as_ref(), left.as_ref())
            else {
                return None;
            };
            let (Expr::Const(down), Expr::Const(up)) = (down.as_ref(), up.as_ref()) else {
                return None;
            };
            (value == other
                && *down > 0
                && down.checked_add(*up) == Some(u64::from(vlk_ir::ir::semantics::width(value))))
            .then_some((value.as_ref(), left.as_ref()))
        })
}

/// The low `bits` bits, all of them from 64 on.
fn low_bits(bits: u32) -> u64 {
    if bits >= 64 {
        u64::MAX
    } else {
        (1 << bits) - 1
    }
}

/// The values assigned to `index`, each with the width it is kept to.
fn definitions(ir: &FunctionIr, index: u16) -> impl Iterator<Item = (u8, &vlk_ir::ir::Expr)> {
    ir.blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter_map(move |stmt| match stmt {
            vlk_ir::ir::Stmt::Assign { dest, value, .. } if dest.index == index => {
                Some((dest.width, value))
            }
            _ => None,
        })
}

/// Whether `expr`, computed at 64 bits, is a sum, difference, product or left shift
/// that may pass bit 31 though its operands fit below it, or is made of such a value
/// and may still pass it. A 32-bit operation is masked, and so never does.
fn carries(expr: &vlk_ir::ir::Expr) -> bool {
    use vlk_ir::ir::{BinOp, Expr};
    let from_operands = match expr {
        Expr::Select { then, els, .. } => return carries(then) || carries(els),
        Expr::Bin { op, lhs, rhs } => match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Shl => true,
            BinOp::And | BinOp::Or | BinOp::Xor => carries(lhs) || carries(rhs),
            _ => carries(lhs),
        },
        _ => false,
    };
    from_operands && crate::ssa::ranges::of(expr).possible() >> 32 != 0
}

/// Returns an address the output names, such as that of a string, at the
/// width of a pointer: the lowest addresses fit 32 bits as numbers do.
pub(crate) fn widen_returned_address(ir: &mut FunctionIr) {
    let named = vlk_ir::ir::cfg::own_returns(&ir.blocks).any(|value| {
        super::value_width::address(value, &ir.addresses)
            || matches!(value, vlk_ir::ir::Expr::Reg { index, .. }
                if definitions(ir, *index)
                    .any(|(_, value)| super::value_width::address(value, &ir.addresses)))
    });
    if named && vlk_arch::arch::pointer_bytes(ir.isa) == 8 && ir.ret_type.is_32_bit_int() {
        ir.ret_type = CType::U64;
    }
}

fn returns_wide(
    ir: &FunctionIr,
    narrow_return: crate::passes::widths::NarrowReturn<'_>,
    outputs: &LiveCallOutputs,
    entry: Option<&rustc_hash::FxHashMap<u16, u64>>,
    demands: &std::cell::OnceCell<Option<rustc_hash::FxHashMap<u16, u64>>>,
) -> bool {
    use vlk_ir::ir::{BinOp, Expr, Stmt};
    // A result passed on from a call is as wide as the callee's.
    let passed_on = ir.blocks.iter().any(|block| {
        vlk_ir::ir::cfg::returns_call(&block.stmts)
            && matches!(block.stmts.as_slice(),
                [.., Stmt::Call { target, .. }, Stmt::Ret { value: Expr::Reg { width, .. }, .. }]
                    if *width > 32 && !target.is_some_and(narrow_return))
    });
    // Any return is enough: one returning a constant that fits says nothing
    // of another returning a pointer.
    passed_on || vlk_ir::ir::cfg::own_returns(&ir.blocks).any(|value| {
        // Look through a wide register read to what it is assigned: a 32-bit
        // division is not wide just because it lands in a 64-bit register.
        // Which assignment reaches the return is not followed, so any counts.
        let returned = match value {
            Expr::Reg { index, width } if *width > 32 => Some(*index),
            _ => None,
        };
        let mut values: Vec<(u8, &Expr)> = returned
            .map(|index| definitions(ir, index).collect())
            .unwrap_or_default();
        let mut wide: Vec<u16> = Vec::new();
        // What a call leaves in the register is returned as well, at the
        // width the register is read at, unless the callee returns 32 bits.
        let from_call = returned.is_some_and(|index| {
            ir.blocks
                .iter()
                .flat_map(|block| &block.stmts)
                .filter(|stmt| {
                    !matches!(stmt, vlk_ir::ir::Stmt::Call { target: Some(target), .. }
                        if narrow_return(*target))
                })
                .flat_map(vlk_ir::ir::Stmt::call_outputs)
                .any(|output| output.dest.index == index)
        });
        if values.is_empty() || from_call {
            values.push((64, value));
        }
        // A constant with bit 31 its highest was written as a negative 32-bit value.
        let negative_word = values
            .iter()
            .any(|(_, value)| matches!(value, Expr::Const(number) if number >> 31 == 1));
        for (width, value) in values {
            // A counter stepping by a constant does not carry by that alone:
            // it is as wide as what it counts from and to.
            let steps = matches!(
                value,
                Expr::Bin { op: BinOp::Add | BinOp::Sub, lhs, rhs }
                    if matches!(lhs.as_ref(), Expr::Reg { index, .. } if Some(*index) == returned)
                        && matches!(rhs.as_ref(), Expr::Const(_))
            );
            if !steps && width > 32 && carries(value) {
                wide.push(WIDE_VALUE);
            }
            collect_wide_registers(value, false, ir.isa, &mut wide);
        }
        wide.contains(&WIDE_VALUE)
            || (!negative_word
                && wide
                    .iter()
                    .any(|index| !narrow_only(ir, *index, outputs, entry, demands)))
    })
}

/// A value that is wide on its own, without naming a register (an 8-byte
/// load, or a sign extension to 64 bits).
const WIDE_VALUE: u16 = u16::MAX;

fn collect_wide_registers(
    expr: &vlk_ir::ir::Expr,
    narrow: bool,
    isa: vlk_base::target::Isa,
    wide: &mut Vec<u16>,
) {
    use vlk_ir::ir::Expr;
    match expr {
        Expr::Reg { index, width } => {
            if !narrow && *width > 32 {
                wide.push(*index);
            }
        }
        Expr::Const(value) => {
            if !narrow && *value > u64::from(u32::MAX) {
                wide.push(WIDE_VALUE);
            }
        }
        Expr::Bin { op, lhs, rhs } => {
            if matches!(op, vlk_ir::ir::BinOp::And)
                && matches!(rhs.as_ref(), Expr::Const(mask) if *mask <= 0xffff_ffff)
            {
                collect_wide_registers(lhs, true, isa, wide);
                return;
            }
            // A division or remainder is as wide as its dividend.
            if matches!(
                op,
                vlk_ir::ir::BinOp::DivS
                    | vlk_ir::ir::BinOp::DivU
                    | vlk_ir::ir::BinOp::ModS
                    | vlk_ir::ir::BinOp::ModU
            ) {
                let dividend_narrow = matches!(
                    lhs.as_ref(),
                    Expr::SignExtend { width, .. } if *width <= 4
                ) || matches!(
                    lhs.as_ref(),
                    Expr::Bin { op: vlk_ir::ir::BinOp::And, rhs, .. }
                        if matches!(rhs.as_ref(), Expr::Const(0xffff_ffff))
                );
                collect_wide_registers(lhs, narrow || dividend_narrow, isa, wide);
                return;
            }
            collect_wide_registers(lhs, narrow, isa, wide);
            collect_wide_registers(rhs, narrow, isa, wide);
        }
        // The address width says nothing about the loaded value's width.
        Expr::Load { width, .. } => {
            if *width > 4 {
                wide.push(WIDE_VALUE);
            }
        }
        // The extension fills all 64 bits unless a mask narrows it again.
        Expr::SignExtend { value, width } => {
            // PowerPC's 64-bit ABIs return an `int` that way.
            let word = arch::extends_words(isa) || isa == vlk_base::target::Isa::PowerPc64;
            if !narrow && !(word && *width <= 4) {
                wide.push(WIDE_VALUE);
            }
            collect_wide_registers(value, true, isa, wide);
        }
        // What is compared says nothing about the width of what is chosen.
        Expr::Select { then, els, .. } => {
            collect_wide_registers(then, narrow, isa, wide);
            collect_wide_registers(els, narrow, isa, wide);
        }
        // An operation's result is as wide as it says, whatever it reads.
        Expr::Apply { .. } => {
            if !narrow && vlk_ir::ir::semantics::width(expr) > 32 {
                wide.push(WIDE_VALUE);
            }
        }
    }
}

type LiveCallOutputs = Option<rustc_hash::FxHashSet<(usize, usize, u16)>>;

fn call_output_entry_demands(
    ir: &FunctionIr,
    outputs: &LiveCallOutputs,
) -> Option<rustc_hash::FxHashMap<u16, u64>> {
    let Some(outputs) = outputs.as_ref() else {
        return None;
    };
    let excluded = ir.blocks.iter().enumerate().any(|(block, body)| {
        body.stmts.iter().enumerate().any(|(position, stmt)| {
            stmt.call_outputs().iter().any(|output| {
                output.dest.width > 32 && !outputs.contains(&(block, position, output.dest.index))
            })
        })
    });
    if excluded {
        crate::ssa::entry_demands(ir, &[])
    } else {
        None
    }
}

fn live_call_outputs(ir: &FunctionIr) -> LiveCallOutputs {
    use rustc_hash::FxHashSet;
    use vlk_ir::ir::cfg;
    use vlk_ir::ir::visit::statement_registers;
    let mut outputs = FxHashSet::default();
    if !ir
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| !stmt.call_outputs().is_empty())
    {
        return Some(outputs);
    }
    if !cfg::closed(&ir.blocks, &ir.landing_pads, cfg::Closure::Function) {
        return None;
    }
    let outgoing = cfg::live_out(ir);
    for ((block, body), mut live) in ir.blocks.iter().enumerate().zip(outgoing) {
        let reversed_statements = body.stmts.iter().enumerate().rev();
        for (position, stmt) in reversed_statements {
            for output in stmt.call_outputs() {
                if live.contains(&output.dest.index) {
                    outputs.insert((block, position, output.dest.index));
                }
            }
            let (writes, reads) = statement_registers(stmt);
            live.retain(|register| writes.binary_search(register).is_err());
            live.extend(reads);
        }
    }
    Some(outputs)
}

fn narrow_only(
    ir: &FunctionIr,
    register: u16,
    outputs: &LiveCallOutputs,
    entry: Option<&rustc_hash::FxHashMap<u16, u64>>,
    demands: &std::cell::OnceCell<Option<rustc_hash::FxHashMap<u16, u64>>>,
) -> bool {
    let mut uses = WidthUses {
        reads_narrow: true,
        ..WidthUses::default()
    };
    let mut excluded_wide = false;
    for (block_index, block) in ir.blocks.iter().enumerate() {
        // A tail call's return reads the callee's result, not this register's value.
        let tail_call = vlk_ir::ir::cfg::returns_call(&block.stmts);
        let own = block.stmts.len() - usize::from(tail_call);
        for (position, stmt) in block.stmts[..own].iter().enumerate() {
            let output_live = outputs
                .as_ref()
                .is_none_or(|outputs| outputs.contains(&(block_index, position, register)));
            excluded_wide |= !output_live
                && stmt
                    .call_outputs()
                    .iter()
                    .any(|output| output.dest.index == register && output.dest.width > 32);
            collect_uses(stmt, register, output_live, &mut uses);
        }
    }
    if !uses.seen {
        return false;
    }
    if uses.writes
        && !uses.wide_write
        && !uses.reads_narrow
        && ir.params.iter().any(|param| param.index == register)
    {
        let entry = entry.or_else(|| {
            demands
                .get_or_init(|| crate::ssa::entry_demands(ir, &[]))
                .as_ref()
        });
        if entry.is_none_or(|entry| entry.get(&register).copied().unwrap_or(0) >> 32 != 0) {
            return false;
        }
    }
    if excluded_wide
        && entry.is_none_or(|entry| entry.get(&register).copied().unwrap_or(0) >> 32 != 0)
    {
        return false;
    }
    if uses.writes {
        !uses.wide_write
    } else {
        // A parameter read whole, as a store of it to a slot only its low
        // half is read back from, still needs no more than that half.
        uses.reads_narrow
            || ir.params.iter().any(|param| param.index == register)
                && entry
                    .or_else(|| {
                        demands
                            .get_or_init(|| crate::ssa::entry_demands(ir, &[]))
                            .as_ref()
                    })
                    .is_some_and(|entry| entry.get(&register).copied().unwrap_or(0) >> 32 == 0)
    }
}

/// Whether some statement may read more of `register` than its low half. A
/// call whose arguments are not known may.
pub(super) fn reads_wide(blocks: &[vlk_ir::ir::Block], register: u16) -> bool {
    use vlk_ir::ir::Stmt;
    let (mut narrow, mut seen) = (true, false);
    for stmt in blocks.iter().flat_map(|block| &block.stmts) {
        if matches!(stmt, Stmt::Call { args: None, .. }) {
            return true;
        }
        for value in stmt.operands() {
            scan_reads(value, register, false, &mut narrow, &mut seen);
        }
    }
    !narrow
}

#[derive(Default)]
struct WidthUses {
    writes: bool,
    wide_write: bool,
    reads_narrow: bool,
    seen: bool,
}

fn collect_uses(stmt: &vlk_ir::ir::Stmt, register: u16, output_live: bool, uses: &mut WidthUses) {
    use vlk_ir::ir::Stmt;
    match stmt {
        Stmt::Assign { dest, value, .. } => {
            if dest.index == register {
                uses.writes = true;
                uses.seen = true;
                if dest.width > 32 && !masked_wide(value) {
                    uses.wide_write = true;
                }
            }
            // A 64-bit read feeding a 32-bit result uses only its low half.
            scan_reads(
                value,
                register,
                dest.width <= 32,
                &mut uses.reads_narrow,
                &mut uses.seen,
            );
        }
        Stmt::Store {
            addr, value, width, ..
        } => {
            scan_reads(
                addr,
                register,
                false,
                &mut uses.reads_narrow,
                &mut uses.seen,
            );
            scan_reads(
                value,
                register,
                *width <= 4,
                &mut uses.reads_narrow,
                &mut uses.seen,
            );
        }
        Stmt::Brif { lhs, rhs, .. } => {
            scan_reads(lhs, register, false, &mut uses.reads_narrow, &mut uses.seen);
            scan_reads(rhs, register, false, &mut uses.reads_narrow, &mut uses.seen);
        }
        Stmt::Ret { value, .. } => scan_reads(
            value,
            register,
            false,
            &mut uses.reads_narrow,
            &mut uses.seen,
        ),
        Stmt::BrIndirect { target, .. } => scan_reads(
            target,
            register,
            false,
            &mut uses.reads_narrow,
            &mut uses.seen,
        ),
        Stmt::Switch { index, .. } => scan_reads(
            index,
            register,
            false,
            &mut uses.reads_narrow,
            &mut uses.seen,
        ),
        // A register passed whole takes the width the callee gives it.
        Stmt::Call { .. } => {
            for output in stmt.call_outputs() {
                if output.dest.index == register && output_live {
                    uses.writes = true;
                    uses.seen = true;
                    uses.wide_write |= output.dest.width > 32;
                }
            }
            for value in stmt.operands() {
                if !matches!(value, vlk_ir::ir::Expr::Reg { .. }) {
                    scan_reads(
                        value,
                        register,
                        false,
                        &mut uses.reads_narrow,
                        &mut uses.seen,
                    );
                }
            }
        }
        _ => {}
    }
}

pub(crate) fn scan_reads(
    expr: &vlk_ir::ir::Expr,
    register: u16,
    narrow: bool,
    reads_narrow: &mut bool,
    seen: &mut bool,
) {
    use vlk_ir::ir::{BinOp, Expr};
    match expr {
        Expr::Reg { index, width } => {
            if *index != register {
                return;
            }
            *seen = true;
            if !narrow && *width > 32 {
                *reads_narrow = false;
            }
        }
        Expr::Const(_) => {}
        Expr::Bin { op, lhs, rhs } => {
            // Everything under a mask within 32 bits reads at most 32 bits.
            if *op == BinOp::And
                && matches!(rhs.as_ref(), Expr::Const(mask) if *mask <= 0xffff_ffff)
            {
                scan_reads(lhs, register, true, reads_narrow, seen);
                return;
            }
            // The low half of these results depends on the operands' low halves
            // alone; that of a right shift or a division, or of anything shifted
            // by a register, on every bit.
            let low = matches!(
                op,
                BinOp::Add
                    | BinOp::Sub
                    | BinOp::Mul
                    | BinOp::And
                    | BinOp::Or
                    | BinOp::Xor
                    | BinOp::Shl
            );
            scan_reads(lhs, register, narrow && low, reads_narrow, seen);
            scan_reads(
                rhs,
                register,
                narrow && low && *op != BinOp::Shl,
                reads_narrow,
                seen,
            );
        }
        Expr::Load { addr, .. } => scan_reads(addr, register, false, reads_narrow, seen),
        // An extension reads only its value's low bytes.
        Expr::SignExtend { value, .. } => scan_reads(value, register, true, reads_narrow, seen),
        Expr::Select {
            lhs,
            rhs,
            then,
            els,
            ..
        } => {
            scan_reads(lhs, register, false, reads_narrow, seen);
            scan_reads(rhs, register, false, reads_narrow, seen);
            scan_reads(then, register, narrow, reads_narrow, seen);
            scan_reads(els, register, narrow, reads_narrow, seen);
        }
        // An operation reads the bits it names, whatever masks its result.
        Expr::Apply { op, args } => {
            let narrow = vlk_ir::ir::semantics::argument_bits(*op) <= 32;
            for arg in args {
                scan_reads(arg, register, narrow, reads_narrow, seen);
            }
        }
    }
}

fn masked_wide(value: &vlk_ir::ir::Expr) -> bool {
    use vlk_ir::ir::Expr;
    if matches!(
        value,
        Expr::Bin { op: vlk_ir::ir::BinOp::And, rhs, .. }
            if matches!(rhs.as_ref(), Expr::Const(mask) if *mask <= 0xffff_ffff)
    ) {
        return true;
    }
    fits_32_bits(value)
}

fn fits_32_bits(value: &vlk_ir::ir::Expr) -> bool {
    use vlk_ir::ir::Expr;
    match value {
        Expr::Const(number) => (*number >> 32) == 0,
        Expr::Reg { width, .. } => u32::from(*width) <= 32,
        Expr::Load { width, .. } => u32::from(*width) * 8 <= 32,
        Expr::Bin { op, lhs, rhs } => match op {
            vlk_ir::ir::BinOp::And | vlk_ir::ir::BinOp::Or | vlk_ir::ir::BinOp::Xor => {
                fits_32_bits(lhs) && fits_32_bits(rhs)
            }
            // A quotient and a remainder are bounded by their operands, and
            // a right shift only ever loses bits.
            vlk_ir::ir::BinOp::DivS
            | vlk_ir::ir::BinOp::DivU
            | vlk_ir::ir::BinOp::ModS
            | vlk_ir::ir::BinOp::ModU
            | vlk_ir::ir::BinOp::Shr
            | vlk_ir::ir::BinOp::Sar => fits_32_bits(lhs) && fits_32_bits(rhs),
            _ => false,
        },
        Expr::Select { then, els, .. } => fits_32_bits(then) && fits_32_bits(els),
        Expr::SignExtend { .. } => false,
        Expr::Apply { .. } => vlk_ir::ir::semantics::width(value) <= 32,
    }
}

fn reads_register(expr: &vlk_ir::ir::Expr, register: u16) -> bool {
    use vlk_ir::ir::Expr;
    matches!(expr, Expr::Reg { index, .. } if *index == register)
        || vlk_ir::ir::visit::children(expr)
            .into_iter()
            .any(|child| reads_register(child, register))
}

pub fn apply_pointer_return(ir: &mut FunctionIr) {
    let bits = 8 * vlk_arch::arch::pointer_bytes(ir.isa);
    if ir.blocks.iter().flat_map(|block| &block.stmts).any(|stmt| {
        matches!(stmt, vlk_ir::ir::Stmt::Ret { value, .. } if !matches!(value,
            vlk_ir::ir::Expr::Reg { index, width }
            if *width == bits
                && ir.params.iter().any(|param| param.index == *index && param.ty.is_pointer())))
    }) {
        return;
    }
    apply_pointer_return_with(ir, &|_| None);
}

pub(crate) fn apply_pointer_return_with(
    ir: &mut FunctionIr,
    callees: super::signature::CalleePrototypeLookup<'_>,
) {
    use rustc_hash::FxHashMap;
    use vlk_ir::ir::{Expr, Stmt};

    /// The type of a pointer, or none for a null one, which has any.
    type Pointer = Option<CType>;

    fn joined(one: Pointer, other: Pointer) -> Option<Pointer> {
        match (one, other) {
            (None, ty) | (ty, None) => Some(ty),
            (Some(one), Some(other)) => (one == other).then_some(Some(one)),
        }
    }

    fn known(value: &Expr, types: &FxHashMap<u16, Pointer>, bits: u8) -> Option<Pointer> {
        match value {
            Expr::Const(0) => Some(None),
            Expr::Reg { index, width } if *width == bits => types.get(index).cloned(),
            Expr::Select { then, els, .. } => {
                joined(known(then, types, bits)?, known(els, types, bits)?)
            }
            _ => None,
        }
    }

    let bytes = vlk_arch::arch::pointer_bytes(ir.isa);
    let bits = 8 * bytes;
    if ir.declared_signature.is_some()
        || !matches!(ir.ret_type, CType::Int { bytes: size, .. } if size == bytes)
        || ir.blocks.is_empty()
    {
        return;
    }
    if !vlk_ir::ir::cfg::closed(
        &ir.blocks,
        &ir.landing_pads,
        vlk_ir::ir::cfg::Closure::Function,
    ) {
        return;
    }
    if !vlk_ir::ir::cfg::cyclic_blocks(ir).is_empty() {
        return;
    }
    let Some(ssa) = crate::ssa::build(ir) else {
        return;
    };
    let mut types = FxHashMap::default();
    for param in &ir.params {
        if param.ty.is_pointer()
            && let Some(value) = ssa.entry.get(&param.index)
        {
            let ty = Some(param.ty.clone());
            if types.get(value).is_some_and(|known| *known != ty) {
                return;
            }
            types.insert(*value, ty);
        }
    }
    for (original, renamed) in ir.blocks.iter().zip(&ssa.ir.blocks) {
        for (stmt, renamed) in original.stmts.iter().zip(&renamed.stmts) {
            let Some(prototype) = callees(stmt) else {
                continue;
            };
            if prototype.ret.is_pointer()
                && let Some(output) =
                    vlk_prototypes::prototypes::scalar_call_output(renamed, &prototype.ret)
                && output.dest.width == bits
            {
                types.insert(output.dest.index, Some(prototype.ret.clone()));
            }
        }
    }
    loop {
        let before = types.len();
        for stmt in ssa.ir.blocks.iter().flat_map(|block| &block.stmts) {
            if let Stmt::Assign {
                dest: vlk_ir::ir::RegRef { index, width },
                value,
                ..
            } = stmt
                && *width == bits
                && let Some(ty) = known(value, &types, bits)
            {
                types.insert(*index, ty);
            }
        }
        for phi in ssa.phis.iter().flatten() {
            if let Some(ty) = phi
                .args
                .iter()
                .try_fold(None, |ty, arg| joined(ty, types.get(arg)?.clone()))
            {
                types.insert(phi.value, ty);
            }
        }
        if types.len() == before {
            break;
        }
    }
    let mut returned: Pointer = None;
    for stmt in ssa.ir.blocks.iter().flat_map(|block| &block.stmts) {
        let Stmt::Ret { value, .. } = stmt else {
            continue;
        };
        let Some(ty) = known(value, &types, bits).and_then(|ty| joined(returned.take(), ty)) else {
            return;
        };
        returned = ty;
    }
    if let Some(ty) = returned {
        ir.ret_type = ty;
    }
}

pub(crate) fn apply_void_return(ir: &mut FunctionIr) {
    use vlk_ir::ir::{Expr, Stmt};
    let mut written = false;
    let mut side_effect = false;
    let mut used_elsewhere = false;
    let mut saw_ret = false;
    for block in &ir.blocks {
        for stmt in &block.stmts {
            match stmt {
                Stmt::Assign { dest, value, .. } => {
                    if dest.index == arch::RETURN {
                        written = true;
                    }
                    used_elsewhere |= reads_register(value, arch::RETURN);
                }
                Stmt::Store { addr, value, .. } => {
                    side_effect = true;
                    used_elsewhere |= reads_register(addr, arch::RETURN);
                    used_elsewhere |= reads_register(value, arch::RETURN);
                }
                Stmt::Call { .. } | Stmt::Machine { .. } => {
                    side_effect = true;
                    let (definitions, reads) = vlk_ir::ir::visit::statement_registers(stmt);
                    written |= definitions.contains(&arch::RETURN);
                    used_elsewhere |= reads.contains(&arch::RETURN);
                }
                Stmt::Ret { value, .. } => {
                    saw_ret = true;
                    // Only a bare return of the register is allowed; returning
                    // anything else, a value folded into the return included,
                    // means the function produces a value.
                    used_elsewhere |=
                        !matches!(value, Expr::Reg { index, .. } if *index == arch::RETURN);
                }
                Stmt::Brif { lhs, rhs, .. } => {
                    used_elsewhere |= reads_register(lhs, arch::RETURN);
                    used_elsewhere |= reads_register(rhs, arch::RETURN);
                }
                Stmt::BrifFlags { .. }
                | Stmt::Br { .. }
                | Stmt::Trap { .. }
                | Stmt::ExceptionReturn { .. } => {}
                Stmt::BrIndirect { target, .. } => {
                    used_elsewhere |= reads_register(target, arch::RETURN)
                }
                Stmt::Switch { index, .. } => used_elsewhere |= reads_register(index, arch::RETURN),
                // An unsupported instruction may write the return register.
                Stmt::Unsupported { .. } => return,
            }
        }
    }
    let carries_argument = ir.convention.arguments().contains(&arch::RETURN);
    if !saw_ret
        || written
        || (carries_argument
            && (matches!(
                ir.convention,
                vlk_types::types::Convention::Aapcs64
                    | vlk_types::types::Convention::Lp64
                    | vlk_types::types::Convention::Ilp32
            ) || !side_effect))
        || used_elsewhere
    {
        return;
    }
    ir.ret_type = CType::Void;
    ir.params.retain(|param| param.index != arch::RETURN);
}

/// A function whose every return writes only the low byte or half-word of its return
/// register (`sete al; ret`) returns that narrow value: the rest is undefined.
pub(crate) fn apply_partial_return(ir: &mut FunctionIr) {
    use vlk_ir::ir::{BinOp, Expr, Stmt};
    if !ir.blocks.iter().flat_map(|block| &block.stmts).any(|stmt| {
        matches!(
            stmt,
            Stmt::Assign {
                value: Expr::Bin { op: BinOp::Or, .. },
                ..
            } | Stmt::Ret {
                value: Expr::Bin { op: BinOp::Or, .. },
                ..
            }
        )
    }) {
        return;
    }
    // The new bits and their width in bytes, for `(r & keep) | value`, the
    // rest being the register's earlier value.
    let partial = |value: &Expr| -> Option<(Expr, u8)> {
        let Expr::Bin {
            op: BinOp::Or,
            lhs,
            rhs,
        } = value
        else {
            return None;
        };
        let Expr::Bin {
            op: BinOp::And,
            lhs: kept,
            rhs: keep,
        } = lhs.as_ref()
        else {
            return None;
        };
        if !matches!(kept.as_ref(), Expr::Reg { .. }) {
            return None;
        }
        let bytes = match keep.as_ref() {
            Expr::Const(0xffff_ffff_ffff_ff00) => 1,
            Expr::Const(0xffff_ffff_ffff_0000) => 2,
            _ => return None,
        };
        Some((rhs.as_ref().clone(), bytes))
    };
    let returned = |value: &Expr| -> Option<(u16, u64)> {
        match value {
            Expr::Reg { index, .. } => Some((*index, u64::MAX)),
            Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
            } => match (lhs.as_ref(), rhs.as_ref()) {
                (Expr::Reg { index, .. }, Expr::Const(mask)) => Some((*index, *mask)),
                _ => None,
            },
            _ => None,
        }
    };
    // A tail call returns its callee's value, whatever its width.
    let tail_call = vlk_ir::ir::cfg::returns_call;
    let Some(ssa) = crate::ssa::build(ir) else {
        return;
    };
    let definitions: rustc_hash::FxHashMap<u16, &Expr> = ssa
        .ir
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter_map(|stmt| match stmt {
            Stmt::Assign { dest, value, .. } => Some((dest.index, value)),
            _ => None,
        })
        .collect();
    let phis: rustc_hash::FxHashMap<u16, &[u16]> = ssa
        .phis
        .iter()
        .flatten()
        .map(|phi| (phi.value, phi.args.as_slice()))
        .collect();
    let mut width = None;
    for block in &ssa.ir.blocks {
        if tail_call(&block.stmts) {
            continue;
        }
        let Some(Stmt::Ret { value, .. }) = block.stmts.last() else {
            continue;
        };
        let mut values = Vec::new();
        match returned(value) {
            Some((register, mask)) if crate::ssa::Ssa::is_value(register) && mask >= 0xffff => {
                let mut pending = vec![register];
                let mut seen = rustc_hash::FxHashSet::default();
                while let Some(value) = pending.pop() {
                    if !seen.insert(value) {
                        continue;
                    }
                    if let Some(args) = phis.get(&value) {
                        pending.extend(args.iter());
                    } else if let Some(definition) = definitions.get(&value) {
                        // A copy of another register, as `mov eax, r15d`
                        // makes, returns what that one holds.
                        match returned(definition) {
                            Some((copied, mask))
                                if crate::ssa::Ssa::is_value(copied) && mask >= 0xffff =>
                            {
                                pending.push(copied)
                            }
                            _ => values.push(*definition),
                        }
                    } else {
                        return;
                    }
                }
            }
            _ => values.push(value),
        }
        for value in values {
            // A small constant, as `xor eax, eax` makes, fits whatever
            // width the other returns show.
            if matches!(value, Expr::Const(constant) if *constant <= 0xff) {
                continue;
            }
            let Some((_, bytes)) = partial(value) else {
                return;
            };
            if width.is_some_and(|width| width != bytes) {
                return;
            }
            width = Some(bytes);
        }
    }
    let Some(bytes) = width else {
        return;
    };
    let mask = (1u64 << (u32::from(bytes) * 8)) - 1;
    for block in &mut ir.blocks {
        if tail_call(&block.stmts) {
            continue;
        }
        if let Some(Stmt::Ret { value, .. }) = block.stmts.last_mut() {
            if let Some((low, _)) = partial(value) {
                *value = Expr::bin(BinOp::And, low, Expr::Const(mask));
            } else if let Some((register, _)) = returned(value) {
                *value = Expr::bin(BinOp::And, Expr::reg(register, 64), Expr::Const(mask));
            }
        }
    }
    ir.ret_type = CType::int(bytes, false);
}

/// Places a scalar declaration without changing aggregate physical inputs.
fn place_parameters(types: &vlk_loader::loader::dwarf::FunctionTypes, ir: &mut FunctionIr) {
    let convention = ir.convention;
    if ir.isa == vlk_base::target::Isa::I386 {
        super::pairs32::place_parameters(types, ir);
        return;
    }
    if placed_in_words(types, ir) {
        super::pairs32::place_parameters(types, ir);
        return;
    }
    let Some((params, stack_params)) = placed_parameters(types, ir.isa, convention, ir.float_abi)
    else {
        return;
    };
    let mut params: Vec<Param> = params.into_iter().map(|(_, param)| param).collect();
    let integers = convention.arguments();
    let floats = convention.float_arguments();
    let recovered: rustc_hash::FxHashMap<u16, Param> = ir
        .params
        .iter()
        .map(|param| (param.index, param.clone()))
        .collect();
    // Registers the body reads that the declaration does not name keep
    // their recovered parameter, unless the function is variadic, whose
    // further arguments those are.
    if !types.variadic {
        for param in recovered.values() {
            if !params.iter().any(|placed| placed.index == param.index)
                && !integers.contains(&param.index)
                && !floats.contains(&param.index)
            {
                params.push(param.clone());
            }
        }
    }
    ir.params = params;
    ir.stack_params = stack_params;
    super::pairs32::settle_narrow_slots(ir);
}

/// Whether some parameter or the result of `types` takes two registers or
/// slots of a word, or a float register of the 32-bit Arm conventions.
fn placed_in_words(types: &vlk_loader::loader::dwarf::FunctionTypes, ir: &FunctionIr) -> bool {
    ir.convention.splits_wide_arguments()
        && types
            .params
            .iter()
            .chain([&(None, types.ret.clone())])
            .any(|(_, ty)| {
                ty.as_ref().is_some_and(|ty| {
                    let passed = crate::lift::pairs32::passed_as(ty, ir.float_abi);
                    crate::lift::pairs32::wide(&passed)
                        || crate::lift::pairs32::float_register(ir.isa, &passed).is_some()
                        || crate::lift::pairs32::o32_float(ir.isa, &passed).is_some()
                })
            })
}

/// The stack slots of the parameters of a declaration whose every parameter
/// has a scalar type the debug information reads: the offset of each from
/// the stack pointer on entry, its size and the parameter's type.
pub(crate) fn declared_stack_slots(
    types: &vlk_loader::loader::dwarf::FunctionTypes,
    ir: &FunctionIr,
) -> Vec<(i64, u64, CType)> {
    use crate::lift::pairs32::{Location, locations};
    if super::abi::has_aggregate(types) {
        return Vec::new();
    }
    let Some(params) = types
        .params
        .iter()
        .map(|(_, ty)| ty.clone())
        .collect::<Option<Vec<_>>>()
    else {
        return Vec::new();
    };
    if ir.isa == vlk_base::target::Isa::I386 || placed_in_words(types, ir) {
        let abi = super::pairs32::named_float_abi(ir, types.variadic);
        let Some(places) = locations(ir.isa, ir.convention, abi, &params, ir.stack_removed) else {
            return Vec::new();
        };
        return places
            .into_iter()
            .zip(params)
            .filter_map(|((location, pair), ty)| match location {
                Location::Stack(offset) => Some((offset, if pair { 8 } else { 4 }, ty)),
                _ => None,
            })
            .collect();
    }
    placed_parameters(types, ir.isa, ir.convention, ir.float_abi).map_or_else(
        Vec::new,
        |(_, stack)| {
            stack
                .into_iter()
                .map(|param| (param.offset, param.size, param.ty))
                .collect()
        },
    )
}

/// The register parameters, each by its place in the declaration, and the
/// stack ones.
type Placed = (Vec<(usize, Param)>, Vec<vlk_types::types::StackParam>);

/// Where the function's convention places the parameters of `types`: those
/// in registers, each by its place in the declaration, then those on the
/// stack. None where it is not placed
/// parameter by parameter, as for Go's register ABI, the x86-32
/// conventions, or a 64-bit value in two o32 registers.
fn placed_parameters(
    types: &vlk_loader::loader::dwarf::FunctionTypes,
    isa: vlk_base::target::Isa,
    convention: vlk_types::types::Convention,
    float_abi: vlk_base::target::FloatAbi,
) -> Option<Placed> {
    use vlk_types::types::{Convention, StackParam};
    if convention.go_registers() {
        return None;
    }
    let integers = convention.arguments();
    let floats = convention.float_arguments();
    let (mut next_int, mut next_float) = (0usize, 0usize);
    let mut stack = match convention {
        Convention::Cdecl
        | Convention::Stdcall
        | Convention::Fastcall
        | Convention::Thiscall
        | Convention::Regparm => {
            return None;
        }
        Convention::SysV | Convention::PowerPc => 8,
        Convention::Elfv2 => 96,
        Convention::Win64 => 40,
        Convention::O32 => 16,
        Convention::Aapcs32
        | Convention::Aapcs64
        | Convention::Lp64
        | Convention::Ilp32
        | Convention::N64
        | Convention::GoAmd64
        | Convention::GoArm64 => 0,
        Convention::SyscallI386
        | Convention::SyscallX86
        | Convention::SyscallArm
        | Convention::SyscallRiscv
        | Convention::SyscallMips
        | Convention::SyscallMips64
        | Convention::SyscallPowerPc
        | Convention::SyscallPowerPc64
        | Convention::GoWriteBarrier
        | Convention::GoWriteBarrierArm64
        | Convention::Wasm => return None,
        Convention::GoAbi0 | Convention::GoAbi0Arm64 => 8,
    };
    let slot_bytes = u64::from(vlk_arch::arch::pointer_bytes(isa));
    let mut params = Vec::new();
    let mut stack_params = Vec::new();
    // Under o32 the words of the arguments so far, and whether every one
    // of them was a float: only then does the next float go in a float
    // register.
    let (mut words, mut leading_floats) = (0usize, true);
    for (index, (name, ty)) in types.params.iter().enumerate() {
        let float = ty.as_ref().is_some_and(|ty| {
            ty.is_sse_float() && crate::lift::pairs32::passed_as(ty, float_abi) == *ty
        });
        let name = name.clone().unwrap_or_else(|| format!("a{index}"));
        let mut ty = ty.clone().unwrap_or(CType::U64);
        let mut size = slot_bytes;
        let register = match convention {
            Convention::O32 => {
                let double = ty.precision() == Some(vlk_types::types::Precision::Double);
                let pair = double || crate::lift::pairs32::wide(&ty);
                if pair {
                    words = (words + 1) & !1;
                    size = 8;
                }
                let at = words;
                words += if pair { 2 } else { 1 };
                let in_float = float && leading_floats && next_float < floats.len();
                leading_floats &= float;
                if in_float {
                    next_float += 1;
                    Some(floats[next_float - 1])
                } else if at >= integers.len() {
                    stack = at as i64 * 4;
                    None
                } else if pair {
                    // Two general registers hold the value: the registers
                    // the body reads stay its parameters.
                    return None;
                } else {
                    // A float in a general register is its bits there.
                    if float {
                        ty = CType::U32;
                    }
                    Some(integers[at])
                }
            }
            // The extended format is passed in memory, aligned to its size.
            Convention::SysV if ty.is_long_double() => {
                size = 16;
                stack = ((stack + 7) & !15) + 8;
                None
            }
            // Each argument has its place, in a general or a float
            // register of that place.
            Convention::Win64 | Convention::N64 => (index < integers.len()).then(|| {
                if float {
                    floats[index]
                } else {
                    integers[index]
                }
            }),
            // Each argument has a doubleword place: an integer goes in
            // the general register of its place, a float in the next float
            // register, and past them the stack holds the place.
            Convention::Elfv2 => {
                if float && next_float < floats.len() {
                    next_float += 1;
                    Some(floats[next_float - 1])
                } else if !float && index < integers.len() {
                    Some(integers[index])
                } else {
                    stack = 32 + 8 * index as i64;
                    None
                }
            }
            _ if float => (next_float < floats.len()).then(|| {
                next_float += 1;
                floats[next_float - 1]
            }),
            _ => (next_int < integers.len()).then(|| {
                next_int += 1;
                integers[next_int - 1]
            }),
        };
        match register {
            Some(register) => params.push((
                index,
                Param {
                    index: register,
                    name,
                    ty,
                },
            )),
            None => {
                stack_params.push(StackParam {
                    offset: stack,
                    size,
                    name,
                    ty,
                    position: index,
                });
                stack += size as i64;
            }
        }
    }
    Some((params, stack_params))
}

/// The register parameters a declaration whose every parameter has a
/// scalar type the debug information reads places, each by its place in the
/// declaration, with those types; none for any other declaration.
pub(crate) fn declared_parameters(
    types: &vlk_loader::loader::dwarf::FunctionTypes,
    ir: &FunctionIr,
) -> Vec<(usize, Param)> {
    if super::abi::has_aggregate(types) || types.params.iter().any(|(_, ty)| ty.is_none()) {
        return Vec::new();
    }
    placed_parameters(types, ir.isa, ir.convention, ir.float_abi)
        .map_or_else(Vec::new, |(params, _)| params)
}

/// The registers a definition printed with the declaration `types` has
/// parameters in, and how many words of the stack; none where the
/// definition does not take its parameters from the declaration one by one.
pub(crate) fn declared_places(
    types: &vlk_loader::loader::dwarf::FunctionTypes,
    isa: vlk_base::target::Isa,
    convention: vlk_types::types::Convention,
    float_abi: vlk_base::target::FloatAbi,
) -> Option<(vlk_types::types::Registers, usize)> {
    if types.variadic
        || super::abi::has_aggregate(types)
        || types.params.iter().any(|(_, ty)| ty.is_none())
        || (vlk_arch::arch::register_pairs(isa)
            && types.params.iter().any(|(_, ty)| {
                ty.as_ref().is_some_and(|ty| {
                    let passed = crate::lift::pairs32::passed_as(ty, float_abi);
                    crate::lift::pairs32::wide(&passed) || passed.precision().is_some()
                })
            }))
    {
        return None;
    }
    let (params, stack) = placed_parameters(types, isa, convention, float_abi)?;
    Some((
        params.iter().map(|(_, param)| param.index).collect(),
        stack.len(),
    ))
}

/// Cuts what the function returns to its low byte, all a `_Bool` defines of
/// its register: C makes one of a value by testing every bit of it.
fn return_low_byte(ir: &mut FunctionIr) {
    use vlk_ir::ir::{BinOp, Expr, Stmt};
    for stmt in ir.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
        if let Stmt::Ret { value, .. } = stmt {
            let whole = std::mem::replace(value, Expr::Const(0));
            *value = Expr::bin(BinOp::And, low_byte(whole), Expr::Const(0xff));
        }
    }
}

/// `expr` without the terms that set only bits above its low byte.
fn low_byte(expr: vlk_ir::ir::Expr) -> vlk_ir::ir::Expr {
    use vlk_ir::ir::{BinOp, Expr};
    match expr {
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
        } if matches!(*rhs, Expr::Const(mask) if matches!(mask & 0xff, 0 | 0xff)) => {
            if matches!(*rhs, Expr::Const(mask) if mask & 0xff == 0) {
                Expr::Const(0)
            } else {
                low_byte(*lhs)
            }
        }
        Expr::Bin {
            op: op @ (BinOp::And | BinOp::Or | BinOp::Xor),
            lhs,
            rhs,
        } => Expr::bin(op, low_byte(*lhs), low_byte(*rhs)),
        expr => expr,
    }
}

pub(crate) fn apply_dwarf_types(
    types: Option<vlk_loader::loader::dwarf::FunctionTypes>,
    ir: &mut FunctionIr,
) {
    let Some(types) = types else {
        return;
    };
    ir.members = types.members.clone();
    ir.embedded_members = types.embedded_members.clone();
    ir.union_members = types.union_members.clone();
    ir.debug_globals = types.globals.clone();
    ir.definitions = types.definitions.clone();
    // An aggregate result is returned as its pieces or through memory the
    // caller provides, which no one value of the body has the type of.
    if let Some(ret) = &types.ret
        && types.ret_aggregate_size.is_none()
    {
        ir.ret_type = ret.clone();
        if matches!(ret, CType::Named(name) if matches!(name.as_str(), "_Bool" | "bool")) {
            return_low_byte(ir);
        }
    }
    if ir.convention == vlk_types::types::Convention::Aapcs32
        && !super::abi::aapcs32_words(&types, ir.float_abi)
    {
        if super::abi::has_aggregate(&types) {
            super::pairs32::place_composites(&types, ir);
        }
        return;
    }
    if super::abi::has_aggregate(&types) {
        return;
    }
    // Only a declaration whose every parameter has a type the debug info
    // could read replaces the recovered signature; otherwise its names go
    // onto the recovered parameters in order.
    if types.params.iter().all(|(_, ty)| ty.is_some()) {
        ir.variadic = types.variadic;
        if !types.params.is_empty() || types.ret_aggregate_size.is_some() {
            place_parameters(&types, ir);
        }
    } else {
        for (param, (name, ty)) in ir.params.iter_mut().zip(&types.params) {
            if let Some(name) = name {
                param.name = name.clone();
            }
            if let Some(ty) = ty {
                param.ty = ty.clone();
            }
        }
    }
    // A PowerPC float register holds a float argument or result as a
    // double, which is what the code reads.
    if ir.isa.powerpc() && ir.float_abi.in_registers(4) {
        let promoted = |ty: &mut CType| {
            if ty.precision() == Some(vlk_types::types::Precision::Single) {
                *ty = CType::Named("double".to_owned());
            }
        };
        let floats = ir.convention.float_arguments();
        for param in ir
            .params
            .iter_mut()
            .filter(|param| floats.contains(&param.index))
        {
            promoted(&mut param.ty);
        }
        promoted(&mut ir.ret_type);
    }
}

/// Library prototypes type the values the body passes and receives, and
/// parameters passed on unchanged where a variadic format takes them, or
/// stack parameters that the body reads only to pass on unchanged.
pub(crate) fn apply_prototypes(ir: &mut FunctionIr, image: &vlk_loader::loader::Image) {
    use vlk_ir::ir::{Expr, Stmt};
    use vlk_prototypes::prototypes::{called, conversion_types, preferred};
    let held = |expr: &Expr| match expr {
        Expr::Reg { index, .. } => Some(*index),
        Expr::Bin {
            op: vlk_ir::ir::BinOp::And,
            lhs,
            rhs,
        } if matches!(rhs.as_ref(), Expr::Const(0xffff_ffff)) => match lhs.as_ref() {
            Expr::Reg { index, .. } => Some(*index),
            _ => None,
        },
        _ => None,
    };
    fn offer<K: Ord + Copy>(types: &mut std::collections::BTreeMap<K, CType>, key: K, ty: &CType) {
        let ty = match types.remove(&key) {
            Some(first) => preferred(first, ty),
            None => ty.clone(),
        };
        types.insert(key, ty);
    }
    let mut values = std::collections::BTreeMap::new();
    let mut variadic = std::collections::BTreeMap::new();
    let mut variadic_stack = std::collections::BTreeMap::new();
    let mut named_stack = std::collections::BTreeMap::new();
    let mut passed = std::collections::BTreeMap::<usize, usize>::new();
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        let Stmt::Call {
            args: Some(args),
            convention,
            ..
        } = stmt
        else {
            continue;
        };
        let Some(prototype) = called(image, stmt) else {
            continue;
        };
        let mut types: Vec<CType> = prototype.integer_params().cloned().collect();
        let fixed = types.len();
        if let Some(Expr::Const(address)) = prototype.format.and_then(|format| args.get(format))
            && let Some(format) = crate::ssa::c_string(image, *address)
        {
            types.extend(conversion_types(
                &format,
                prototype.scans,
                vlk_prototypes::prototypes::Dialect::of(image),
                *convention,
                vlk_arch::arch::DataModel::of(image.isa, image.format),
            ));
        }
        let typed_arguments = args.iter().zip(&types).enumerate();
        for (position, (arg, ty)) in typed_arguments {
            if let Some(slot) = stack_parameter(ir, arg) {
                if position >= fixed {
                    offer(&mut variadic_stack, slot, ty);
                } else {
                    offer(&mut named_stack, slot, ty);
                    *passed.entry(slot).or_default() += 1;
                }
                continue;
            }
            let Some(index) = held(arg) else {
                continue;
            };
            // A 32-bit target's register pair parameter is numbered among
            // the temporaries, but it is the parameter.
            if position >= fixed && ir.params.iter().any(|param| param.index == index) {
                offer(&mut variadic, index, ty);
            } else if (vlk_ir::ir::TEMP_BASE..vlk_ir::ir::VALUE_BASE).contains(&index) {
                offer(&mut values, index, ty);
            }
        }
        if let Some(output) = vlk_prototypes::prototypes::scalar_call_output(stmt, &prototype.ret) {
            offer(&mut values, output.dest.index, &prototype.ret);
        }
    }
    let mut written_through = rustc_hash::FxHashSet::default();
    let mut store_addresses = Vec::new();
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        if let Stmt::Store { addr, .. } = stmt {
            vlk_ir::ir::visit::collect_reads(addr, &mut written_through);
            store_addresses.push(addr.clone());
        }
    }
    // A pointer the body writes through points to what it may change.
    let mutable = |ty: &CType, written: bool| {
        let mut ty = ty.clone();
        if written
            && let CType::Pointer(target) = &mut ty
            && let CType::Named(name) = target.as_mut()
            && let Some(mutable) = name.strip_prefix("const ")
        {
            *name = mutable.to_owned();
        }
        ty
    };
    for param in &mut ir.params {
        if let Some(ty) = variadic.get(&param.index) {
            settle_param(param, &mutable(ty, written_through.contains(&param.index)));
        }
    }
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let reads = |offset: i64| {
        ir.blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .flat_map(Stmt::operands)
            .map(|operand| stack_slot_loads(operand, sp, offset))
            .sum::<usize>()
    };
    for (slot, ty) in named_stack {
        if !variadic_stack.contains_key(&slot)
            && reads(ir.stack_params[slot].offset) == passed[&slot]
        {
            variadic_stack.insert(slot, ty);
        }
    }
    for (slot, ty) in variadic_stack {
        let param = &mut ir.stack_params[slot];
        let written = store_addresses
            .iter()
            .any(|addr| loads_stack_slot(addr, sp, param.offset));
        settle_type(&mut param.ty, &mutable(&ty, written));
    }
    // A structure the body's accesses gave a variable says more than a
    // prototype's pointer.
    for (variable, ty) in values {
        let ty = mutable(&ty, written_through.contains(&variable));
        ir.value_types.entry(variable).or_insert(ty);
    }
}

/// The stack parameter `arg` reads whole, where the body never writes its
/// slot, so that the value is the one the caller passed.
fn stack_parameter(ir: &FunctionIr, arg: &vlk_ir::ir::Expr) -> Option<usize> {
    use vlk_ir::ir::{Expr, Stmt};
    let Expr::Load { addr, width, .. } = arg else {
        return None;
    };
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let offset = vlk_ir::ir::memory::sp_offset(addr, sp)?;
    let slot = ir
        .stack_params
        .iter()
        .position(|param| param.offset == offset && param.size == u64::from(*width))?;
    if vlk_ir::ir::memory::frame_addresses_escape(&ir.blocks, sp) {
        return None;
    }
    let end = offset.saturating_add(i64::from(*width));
    let written = ir
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| match stmt {
            Stmt::Store {
                addr, width: bytes, ..
            } => vlk_ir::ir::memory::sp_offset(addr, sp).is_some_and(|start| {
                start < end && offset < start.saturating_add(i64::from(*bytes))
            }),
            _ => false,
        });
    (!written).then_some(slot)
}

/// Whether `expr` reads the stack slot at `offset` from the stack pointer.
/// How many loads in `expr` read the stack slot at `offset`.
fn stack_slot_loads(expr: &vlk_ir::ir::Expr, sp: u16, offset: i64) -> usize {
    let own = matches!(expr, vlk_ir::ir::Expr::Load { addr, .. }
        if vlk_ir::ir::memory::sp_offset(addr, sp) == Some(offset));
    usize::from(own)
        + vlk_ir::ir::visit::children(expr)
            .into_iter()
            .map(|child| stack_slot_loads(child, sp, offset))
            .sum::<usize>()
}

fn loads_stack_slot(expr: &vlk_ir::ir::Expr, sp: u16, offset: i64) -> bool {
    if let vlk_ir::ir::Expr::Load { addr, .. } = expr
        && vlk_ir::ir::memory::sp_offset(addr, sp) == Some(offset)
    {
        return true;
    }
    vlk_ir::ir::visit::children(expr)
        .into_iter()
        .any(|child| loads_stack_slot(child, sp, offset))
}

/// Gives a parameter the type a prototype gives it, unless what the body
/// does with it says more: the elements a pointer's accesses read, rather
/// than `void *`, or that it is a pointer at all.
pub(crate) fn settle_param(param: &mut Param, ty: &CType) {
    settle_type(&mut param.ty, ty);
}

fn settle_type(current: &mut CType, ty: &CType) {
    let keep = current.is_sse_float()
        || (current.is_pointer()
            && (vlk_prototypes::prototypes::void_pointer(ty) || !ty.is_pointer()));
    if !keep {
        *current = ty.clone();
    }
}

/// The value `expr` offsets by a constant, under a mask to its width.
fn constant_offset(expr: &vlk_ir::ir::Expr) -> Option<&vlk_ir::ir::Expr> {
    use vlk_ir::ir::{BinOp, Expr};
    match crate::passes::memory::strip_mask(expr) {
        Expr::Bin {
            op: BinOp::Add | BinOp::Sub,
            lhs,
            rhs,
        } if matches!(rhs.as_ref(), Expr::Const(_)) => Some(lhs),
        _ => None,
    }
}

#[cfg(test)]
mod tests;
