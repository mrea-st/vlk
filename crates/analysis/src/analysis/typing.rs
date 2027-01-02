use vlk_arch::arch;
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::semantics::mask;
use vlk_ir::ir::{BinOp, Expr, FunctionIr, Stmt};
use vlk_types::types::{CType, Param};

use crate::types::signs::{SMALL_NEGATIVE, SignEvidence, signed_operation, sums_signed};

/// Whether the callee of a call needs the upper half of the argument at a position.
type NeedsWhole<'a> = &'a dyn Fn(&Stmt, usize) -> bool;

pub(crate) fn apply_width_types(
    ir: &mut FunctionIr,
    uniform_32: &rustc_hash::FxHashSet<RegisterIndex>,
    returned: Option<&super::returned_width::Returned>,
    needs_whole: NeedsWhole<'_>,
) {
    use super::returned_width::Width;
    let outputs = live_call_outputs(ir);
    let entry = call_output_entry_demands(ir, &outputs);
    let demands = std::cell::OnceCell::new();
    // A register only ever written, or only ever read, at 32 bits holds a 32-bit value.
    let narrow = |ir: &FunctionIr, index: RegisterIndex| -> bool {
        uniform_32.contains(&index)
            || narrow_only(ir, index, &outputs, entry.as_ref(), &demands, needs_whole)
    };
    let wide_return = returned.map(|returned| {
        returned.width == Width::Wide
            || returned
                .entered
                .iter()
                .any(|register| !narrow(ir, *register))
    });
    let narrow_return = wide_return == Some(false) && ir.declaration.ret_type == CType::U64;
    let widen_return = wide_return == Some(true) && ir.declaration.ret_type.is_32_bit_int();
    let decided: Vec<bool> = ir
        .declaration
        .params
        .iter()
        .map(|param| narrow(ir, param.index) && !param.ty.is_pointer() && param.ty != CType::I32)
        .collect();
    let mut evidence = SignEvidence::of(ir);
    evidence.follow_names(ir);
    for param in &mut ir.declaration.stack_params {
        let bytes = param.size as u8;
        if param.ty == CType::int(bytes, false)
            && evidence.signed_slots.contains(&(param.offset, bytes))
        {
            param.ty = CType::int(bytes, true);
        }
    }
    // Without an unsigned operation on it, an integer is most likely signed,
    // as C's `int` and `long` are.
    let signed: Vec<bool> = ir
        .declaration
        .params
        .iter()
        .map(|param| {
            !param.ty.is_pointer()
                && (ir.types.signed_params.contains(&param.index)
                    || evidence.signed.contains(&param.index)
                    || (!evidence.unsigned.contains(&param.index)
                        && !(evidence.wrapping.contains(&param.index)
                            && param.ty.integer().is_some_and(|(bits, _)| bits >= 32))))
        })
        .collect();
    for ((param, narrow), signed) in ir
        .declaration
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
    if narrow_return {
        ir.declaration.ret_type = CType::U32;
    }
    if widen_return {
        ir.declaration.ret_type = if ir.declaration.ret_type == CType::I32 {
            CType::I64
        } else {
            CType::U64
        };
    }
    // The caller reads no more of a value than the result has.
    let bits = ir
        .declaration
        .ret_type
        .integer()
        .map_or(64, |(bits, _)| bits);
    let mut unsigned = false;
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        if let vlk_ir::ir::StmtKind::Ret { value, .. } = &stmt.kind {
            let mut returned = SignEvidence::default();
            returned.walk_demanded(value, mask(bits));
            // An unsigned operation on one term of a sum tells less of the sum than a
            // signed parameter among its terms.
            unsigned |= returned.any_unsigned
                && !sums_signed(ir, value, &evidence)
                && !signed_operation(value, bits);
            // Widening a zero-extended constant must not turn it negative.
            unsigned |= matches!(value, vlk_ir::ir::Expr::Const(value, _) if *value > i32::MAX as u64
                && *value <= u32::MAX as u64
                && !(bits == 32 && *value >= SMALL_NEGATIVE));
        }
    }
    if bits == 32
        && let Some(signed) = returned.and_then(|returned| returned.signed)
    {
        unsigned = !signed;
    }
    if !unsigned {
        if ir.declaration.ret_type == CType::U32 {
            ir.declaration.ret_type = CType::I32;
        } else if ir.declaration.ret_type == CType::U64 {
            ir.declaration.ret_type = CType::I64;
        }
    }
}

/// Returns an address the output names, such as that of a string, at the
/// width of a pointer: the lowest addresses fit 32 bits as numbers do.
pub(crate) fn widen_returned_address(ir: &mut FunctionIr) {
    if vlk_arch::arch::pointer_bytes(ir.isa) == 8
        && ir.declaration.ret_type.is_32_bit_int()
        && super::returned_width::returns_address(ir)
    {
        ir.declaration.ret_type = CType::U64;
    }
}

type LiveCallOutputs = Option<rustc_hash::FxHashSet<(usize, usize, RegisterIndex)>>;

fn call_output_entry_demands(
    ir: &FunctionIr,
    outputs: &LiveCallOutputs,
) -> Option<rustc_hash::FxHashMap<RegisterIndex, u64>> {
    let outputs = outputs.as_ref()?;
    let excluded = ir.code.blocks.iter().enumerate().any(|(block, body)| {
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
    let mut outputs = FxHashSet::default();
    if !ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| !stmt.call_outputs().is_empty())
    {
        return Some(outputs);
    }
    if !cfg::closed(
        &ir.code.blocks,
        &ir.code.landing_pads,
        cfg::Closure::Function,
    ) {
        return None;
    }
    let liveness = cfg::Liveness::of(ir);
    for (block, body) in ir.code.blocks.iter().enumerate() {
        let mut live = liveness.at_end(block);
        let reversed_statements = body.stmts.iter().enumerate().rev();
        for (position, stmt) in reversed_statements {
            for output in stmt.call_outputs() {
                if live.contains(output.dest.index) {
                    outputs.insert((block, position, output.dest.index));
                }
            }
            live.before(position, stmt);
        }
    }
    Some(outputs)
}

fn narrow_only(
    ir: &FunctionIr,
    register: RegisterIndex,
    outputs: &LiveCallOutputs,
    entry: Option<&rustc_hash::FxHashMap<RegisterIndex, u64>>,
    demands: &std::cell::OnceCell<Option<rustc_hash::FxHashMap<RegisterIndex, u64>>>,
    needs_whole: NeedsWhole<'_>,
) -> bool {
    let mut uses = WidthUses {
        reads_narrow: true,
        ..WidthUses::default()
    };
    let mut excluded_wide = false;
    for (block_index, block) in ir.code.blocks.iter().enumerate() {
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
            collect_uses(stmt, register, output_live, needs_whole, &mut uses);
        }
    }
    if !uses.seen || uses.unknown_write && !uses.reads_narrow {
        return false;
    }
    if uses.writes
        && !uses.wide_write
        && !uses.reads_narrow
        && ir
            .declaration
            .params
            .iter()
            .any(|param| param.index == register)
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
            || ir
                .declaration
                .params
                .iter()
                .any(|param| param.index == register)
                && entry
                    .or_else(|| {
                        demands
                            .get_or_init(|| crate::ssa::entry_demands(ir, &[]))
                            .as_ref()
                    })
                    .is_some_and(|entry| entry.get(&register).copied().unwrap_or(0) >> 32 == 0)
    }
}

#[derive(Default)]
struct WidthUses {
    writes: bool,
    wide_write: bool,
    /// Whether code that is not modeled may leave it changed.
    unknown_write: bool,
    reads_narrow: bool,
    seen: bool,
}

fn collect_uses(
    stmt: &vlk_ir::ir::Stmt,
    register: RegisterIndex,
    output_live: bool,
    needs_whole: NeedsWhole<'_>,
    uses: &mut WidthUses,
) {
    use vlk_ir::ir::{Expr, StmtKind};
    uses.unknown_write |= matches!(&stmt.kind, StmtKind::Unsupported { .. })
        && vlk_ir::ir::visit::statement_writes_register(stmt, register);
    let call = matches!(&stmt.kind, StmtKind::Call(_));
    for dest in vlk_ir::ir::visit::statement_destinations(stmt) {
        if dest.index != register || call && !output_live {
            continue;
        }
        uses.writes = true;
        uses.seen = true;
        let narrow = matches!(&stmt.kind, StmtKind::Assign { value, .. }
            if vlk_ir::ir::semantics::value_width_in(value, &Default::default()) <= 32);
        uses.wide_write |= dest.width > 32 && !narrow;
    }
    let needs = crate::ssa::statement_demand(stmt, |_| u64::MAX);
    for (value, needed) in stmt.operands().into_iter().zip(needs) {
        if call && let Expr::Reg { index, width: 33.. } = value {
            // A register passed whole takes the width the callee gives it.
            let position = || {
                let args = stmt.call()?.args.as_ref()?;
                args.iter().position(|arg| std::ptr::eq(arg, value))
            };
            if *index == register
                && uses.reads_narrow
                && position().is_some_and(|position| needs_whole(stmt, position))
            {
                uses.reads_narrow = false;
            }
            continue;
        }
        if let Some(read) = crate::ssa::read_for(value, register, needed) {
            uses.seen = true;
            uses.reads_narrow &= read >> 32 == 0;
        }
    }
}

/// Types as `void` the result of a function that returns none; one that `never_returns`
/// has no caller that reads a result.
pub(crate) fn apply_void_return(ir: &mut FunctionIr, never_returns: bool) {
    use vlk_ir::ir::{Expr, StmtKind};
    let returns = |stmt: &vlk_ir::ir::Stmt| matches!(stmt.kind, StmtKind::Ret { .. });
    if !ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(returns)
    {
        if never_returns {
            ir.declaration.ret_type = CType::Void;
        }
        return;
    }
    let mut written = false;
    let mut side_effect = false;
    let mut used_elsewhere = false;
    for block in &ir.code.blocks {
        for stmt in &block.stmts {
            match &stmt.kind {
                StmtKind::Ret { value, .. } => {
                    // Only a bare return of the register is allowed; returning
                    // anything else, a value folded into the return included,
                    // means the function produces a value.
                    used_elsewhere |=
                        !matches!(value, Expr::Reg { index, .. } if *index == arch::RETURN);
                }
                // An unsupported instruction may write the return register.
                StmtKind::Unsupported { .. } => return,
                _ => {
                    side_effect |= matches!(
                        &stmt.kind,
                        StmtKind::Store { .. } | StmtKind::Call(_) | StmtKind::Machine { .. }
                    );
                    let (definitions, reads) = vlk_ir::ir::visit::statement_registers(stmt);
                    written |= definitions.contains(&arch::RETURN);
                    used_elsewhere |= reads.contains(&arch::RETURN);
                }
            }
        }
    }
    let carries_argument = ir
        .declaration
        .convention
        .arguments()
        .contains(&arch::RETURN);
    if written
        || (carries_argument
            && (super::signature::results_take_first_arguments(ir.declaration.convention)
                || !side_effect))
        || used_elsewhere
    {
        return;
    }
    let declaration = &mut ir.declaration;
    declaration.ret_type = CType::Void;
    // Arguments are passed in order, so one after it shows that the register holds one too.
    let arguments = declaration.convention.arguments();
    let passes = |param: &Param| param.index != arch::RETURN && arguments.contains(&param.index);
    if declaration.stack_params.is_empty() && !declaration.params.iter().any(passes) {
        declaration
            .params
            .retain(|param| param.index != arch::RETURN);
    }
}

/// What the bits around a returned byte or half-word show of the result's width.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Kept {
    /// Nothing.
    Unknown,
    /// What a register that is no argument held on entry, which is no result.
    Entered,
    /// An address in the frame, which no function returns part of.
    Frame,
}

/// What is kept, the new bits and their width in bytes, for `(kept & keep) | value`.
fn partial_write(value: &Expr) -> Option<(&Expr, &Expr, u8)> {
    let Expr::Bin {
        op: BinOp::Or,
        lhs,
        rhs,
        ..
    } = value
    else {
        return None;
    };
    let Expr::Bin {
        op: BinOp::And,
        lhs: kept,
        rhs: keep,
        ..
    } = lhs.as_ref()
    else {
        return None;
    };
    let bytes = match keep.as_ref() {
        Expr::Const(0xffff_ffff_ffff_ff00, _) => 1,
        Expr::Const(0xffff_ffff_ffff_0000, _) => 2,
        _ => return None,
    };
    Some((kept.as_ref(), rhs.as_ref(), bytes))
}

/// The same where a copy of the register's low half, as `mov eax, ebx` makes, holds it.
fn copied_partial_write(value: &Expr) -> Option<(&Expr, &Expr, u8)> {
    match value {
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } if matches!(rhs.as_ref(), Expr::Const(mask, _) if !mask & 0xffff == 0) => {
            partial_write(lhs)
        }
        value => partial_write(value),
    }
}

/// [`apply_partial_return_with`] for the callers `program` has.
pub(super) fn apply_partial_return(ir: &mut FunctionIr, program: &vlk_program::program::Program) {
    use super::results::read_past;
    use crate::lift::transfers::callers;
    let addr = ir.addr;
    apply_partial_return_with(ir, &|low, unknown| {
        !(unknown && callers(program, addr).is_empty()) && !read_past(program, addr, low, unknown)
    });
}

/// A function whose every return writes only the low byte or half-word of its return
/// register (`sete al; ret`) returns that narrow value: the rest is what other code
/// left there. Only x86 writes part of a register; elsewhere the merge is computed.
/// `read_alone` tells whether every caller reads no more than some bits of the result, and
/// takes whether callers that are not known count as reading more.
fn apply_partial_return_with(ir: &mut FunctionIr, read_alone: &dyn Fn(u64, bool) -> bool) {
    use vlk_base::target::Isa;
    use vlk_ir::ir::{Stmt, StmtKind};
    if !matches!(ir.isa, Isa::I386 | Isa::X86_64) {
        return;
    }
    if !ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| {
            matches!(
                &stmt.kind,
                StmtKind::Assign {
                    value: Expr::Bin { op: BinOp::Or, .. },
                    ..
                } | StmtKind::Ret {
                    value: Expr::Bin {
                        op: BinOp::And | BinOp::Or | BinOp::Xor,
                        ..
                    },
                    ..
                }
            )
        })
    {
        return;
    }
    let returned = |value: &Expr| -> Option<(RegisterIndex, u64)> {
        match value {
            Expr::Reg { index, .. } => Some((*index, u64::MAX)),
            Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
                ..
            } => match (lhs.as_ref(), rhs.as_ref()) {
                (Expr::Reg { index, .. }, mask) => Some((*index, mask.known_bits()?)),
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
    let definitions: rustc_hash::FxHashMap<RegisterIndex, &Expr> = ssa
        .ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter_map(|stmt| match &stmt.kind {
            StmtKind::Assign { dest, value, .. } => Some((dest.index, value)),
            _ => None,
        })
        .collect();
    let phis: rustc_hash::FxHashMap<RegisterIndex, &[RegisterIndex]> = ssa
        .phis
        .iter()
        .flatten()
        .map(|phi| (phi.value, phi.args.as_slice()))
        .collect();
    let mut used = rustc_hash::FxHashSet::default();
    for stmt in ssa.ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        for operand in stmt.operands() {
            let read = match copied_partial_write(operand) {
                Some((Expr::Reg { .. }, new, _)) => new,
                _ => operand,
            };
            vlk_ir::ir::visit::collect_reads(read, &mut used);
        }
    }
    let arguments = ir.declaration.convention.arguments();
    let pointer = ssa.entry.get(&vlk_arch::arch::stack_pointer(ir.isa));
    // The address may go through the frame pointer, or a stack pointer that was aligned.
    let in_frame = |address: &Expr| {
        let mut value = address;
        let mut seen = rustc_hash::FxHashSet::default();
        loop {
            value = match value {
                Expr::Bin {
                    op: BinOp::Add | BinOp::Sub,
                    lhs,
                    rhs,
                    ..
                } if matches!(rhs.as_ref(), Expr::Const(..)) => lhs,
                Expr::Bin {
                    op: BinOp::And,
                    lhs,
                    rhs,
                    ..
                } if matches!(rhs.as_ref(), Expr::Const(mask, _) if *mask as i64 <= -16) => lhs,
                Expr::Reg { index, .. } if Some(index) == pointer => return true,
                Expr::Reg { index, .. } if seen.insert(*index) => match definitions.get(index) {
                    Some(definition) => definition,
                    None => return false,
                },
                _ => return false,
            };
        }
    };
    // Whether a kept value was in the register for another reason than to be returned:
    // it is used elsewhere, or no assignment made it. No compiler computes what nothing
    // reads, so one that only the merge reads is part of the result. If so, what it is,
    // and whether only its other uses speak against a result.
    let left_over = |kept: RegisterIndex| -> Option<(Kept, bool)> {
        let (mut sure, mut guessed) = (Kept::Unknown, false);
        let mut pending = vec![(kept, false)];
        let mut seen = rustc_hash::FxHashSet::default();
        while let Some((value, read)) = pending.pop() {
            if !seen.insert((value, read)) {
                continue;
            }
            if definitions.get(&value).is_some_and(|value| in_frame(value)) {
                sure = Kept::Frame;
                continue;
            }
            let register = ssa.register_of(value);
            let entered = ssa.entry.get(&register) == Some(&value);
            if entered
                && !arguments.contains(&register)
                && !ir
                    .declaration
                    .params
                    .iter()
                    .any(|param| param.index == register)
            {
                sure = sure.max(Kept::Entered);
                continue;
            }
            let read = read || used.contains(&value);
            if let Some(args) = phis.get(&value) {
                pending.extend(args.iter().map(|arg| (*arg, read)));
                continue;
            }
            let computed = match definitions.get(&value) {
                Some(Expr::Const(0..=0xff, _)) if read => false,
                Some(definition) => match copied_partial_write(definition) {
                    Some((Expr::Reg { index, .. }, ..)) => {
                        pending.push((*index, read));
                        false
                    }
                    Some((kept, ..)) if in_frame(kept) => {
                        sure = Kept::Frame;
                        false
                    }
                    _ => true,
                },
                None => entered,
            };
            if computed && !read {
                return None;
            }
            guessed |= computed;
        }
        Some((sure, guessed))
    };
    // The width of the new bits where `value` is made of such merges alone by bitwise
    // operations, and one of them keeps what is sure to be no result: neither is then what
    // the operations make of it.
    let combined = |value: &Expr| -> Option<u8> {
        let mut pending = vec![value];
        let mut seen = rustc_hash::FxHashSet::default();
        let (mut width, mut unset, mut merges) = (None, false, 0);
        while let Some(value) = pending.pop() {
            if let Some((kept, _, bytes)) = copied_partial_write(value) {
                if width.is_some_and(|width| width != bytes) {
                    return None;
                }
                width = Some(bytes);
                merges += 1;
                unset |= match kept {
                    Expr::Reg { index, .. } if crate::ssa::Ssa::is_value(*index) => {
                        let register = ssa.register_of(*index);
                        ssa.entry.get(&register) == Some(index)
                            && !ir
                                .declaration
                                .params
                                .iter()
                                .any(|param| param.index == register)
                            || left_over(*index).is_some_and(|(sure, _)| sure != Kept::Unknown)
                    }
                    kept => in_frame(kept),
                };
                continue;
            }
            match value {
                Expr::Bin {
                    op: BinOp::And,
                    lhs,
                    rhs,
                    ..
                } if matches!(rhs.as_ref(), Expr::Const(mask, _) if !mask & 0xffff == 0) => {
                    pending.push(lhs)
                }
                Expr::Bin {
                    op: BinOp::And | BinOp::Or | BinOp::Xor,
                    lhs,
                    rhs,
                    ..
                } => pending.extend([lhs.as_ref(), rhs.as_ref()]),
                Expr::Reg { index, .. } => {
                    if seen.insert(*index) {
                        pending.push(definitions.get(index)?);
                    }
                }
                _ => return None,
            }
        }
        width.filter(|_| unset && merges > 1)
    };
    let result = ir.declaration.convention.results().first().copied();
    let mut width = None;
    // What the merges keep that is sure to be no result, and whether something else
    // returned may be wider, as the result of a callee.
    let (mut unset, mut passed) = (Kept::Unknown, false);
    let mut computed_whole = false;
    for block in &ssa.ir.code.blocks {
        if tail_call(&block.stmts) {
            continue;
        }
        let Some(Stmt {
            kind: StmtKind::Ret { value, .. },
            ..
        }) = block.stmts.last()
        else {
            continue;
        };
        let mut values = Vec::new();
        match returned(value) {
            Some((register, mask))
                if crate::ssa::Ssa::is_value(register) && !mask & 0xffff == 0 =>
            {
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
                                if crate::ssa::Ssa::is_value(copied) && !mask & 0xffff == 0 =>
                            {
                                pending.push(copied)
                            }
                            _ => values.push((Some(ssa.register_of(value)), *definition)),
                        }
                    } else if ssa.entry.get(&ssa.register_of(value)) == Some(&value) {
                        return;
                    } else {
                        passed = true;
                    }
                }
            }
            _ => values.push((result, value)),
        }
        for (written, value) in values {
            // A small constant, as `xor eax, eax` makes, fits whatever
            // width the other returns show.
            if matches!(value, Expr::Const(constant, _) if *constant <= 0xff) {
                continue;
            }
            let Some((kept, _, bytes)) = copied_partial_write(value) else {
                match combined(value) {
                    Some(bytes) if width.is_none_or(|width| width == bytes) => {
                        width = Some(bytes);
                        continue;
                    }
                    _ => return,
                }
            };
            if width.is_some_and(|width| width != bytes) {
                return;
            }
            let sure = match kept {
                Expr::Reg { index, .. } if crate::ssa::Ssa::is_value(*index) => {
                    let Some((sure, guessed)) = left_over(*index) else {
                        return;
                    };
                    // A merge in another register may be computed as a whole.
                    if written != Some(ssa.register_of(*index)) {
                        computed_whole |= guessed;
                        passed = true;
                    }
                    sure
                }
                kept if in_frame(kept) => Kept::Frame,
                _ => return,
            };
            unset = unset.max(sure);
            width = Some(bytes);
        }
    }
    let Some(bytes) = width else {
        return;
    };
    let mask = (1u64 << (u32::from(bytes) * 8)) - 1;
    let alone = || match unset {
        Kept::Unknown => false,
        Kept::Entered => read_alone(mask, true),
        Kept::Frame => read_alone(mask, false),
    };
    // Part of a frame address on one path shows the width of the result on all.
    if computed_whole && unset != Kept::Frame || passed && !alone() {
        return;
    }
    for block in &mut ir.code.blocks {
        if tail_call(&block.stmts) {
            continue;
        }
        if let Some(Stmt {
            kind: StmtKind::Ret { value, .. },
            ..
        }) = block.stmts.last_mut()
        {
            if let Some((_, low, _)) = copied_partial_write(value) {
                *value = Expr::bin(BinOp::And, low.clone(), Expr::number(mask));
            } else if let Some((register, _)) = returned(value) {
                *value = Expr::bin(BinOp::And, Expr::reg(register, 64), Expr::number(mask));
            } else if !matches!(value, Expr::Const(..)) {
                *value = Expr::bin(BinOp::And, value.clone(), Expr::number(mask));
            }
        }
    }
    ir.declaration.ret_type = CType::int(bytes, false);
}

/// Places a scalar declaration without changing aggregate physical inputs.
fn place_parameters(types: &vlk_loader::loader::dwarf::FunctionTypes, ir: &mut FunctionIr) {
    let convention = ir.declaration.convention;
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
    // Registers the body reads that the declaration does not name keep
    // their recovered parameter, unless the function is variadic, whose
    // further arguments those are.
    if !types.variadic {
        for param in &ir.declaration.params {
            if !params.iter().any(|placed| placed.index == param.index)
                && !integers.contains(&param.index)
                && !floats.contains(&param.index)
            {
                params.push(param.clone());
            }
        }
    }
    ir.declaration.params = params;
    ir.declaration.stack_params = stack_params;
    super::pairs32::settle_narrow_slots(ir);
}

/// Whether some parameter or the result of `types` takes two registers or
/// slots of a word, or a float register of the 32-bit Arm conventions.
fn placed_in_words(types: &vlk_loader::loader::dwarf::FunctionTypes, ir: &FunctionIr) -> bool {
    ir.declaration.convention.splits_wide_arguments()
        && types
            .params
            .iter()
            .chain([&(None, types.ret.clone())])
            .any(|(_, ty)| {
                ty.as_ref().is_some_and(|ty| {
                    let passed = crate::conventions::words::passed_as(ty, ir.float_abi);
                    crate::conventions::words::wide(&passed)
                        || crate::conventions::words::float_register(ir.isa, &passed).is_some()
                        || crate::conventions::words::whole_float(ir.isa, &passed).is_some()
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
    use crate::conventions::words::{Location, locations};
    if crate::conventions::declared::has_aggregate(types) {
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
        let Some(places) = locations(
            ir.isa,
            ir.declaration.convention,
            abi,
            &params,
            ir.declaration.stack_removed,
        ) else {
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
    placed_parameters(types, ir.isa, ir.declaration.convention, ir.float_abi).map_or_else(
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

/// [`place_each`] for the parameters of `types`.
fn placed_parameters(
    types: &vlk_loader::loader::dwarf::FunctionTypes,
    isa: vlk_base::target::Isa,
    convention: vlk_types::types::Convention,
    float_abi: vlk_base::target::FloatAbi,
) -> Option<Placed> {
    let abi = abi_of(types, convention, float_abi);
    place_each(&types.params, types.variadic, isa, abi)
}

/// Where `abi` places the parameters of a declaration: those in registers,
/// each by its place in the declaration, then those on the stack. None where
/// some parameter takes several places, as a 64-bit value in two o32
/// registers, and on i386.
pub(super) fn place_each(
    params: &[(Option<String>, Option<CType>)],
    variadic: bool,
    isa: vlk_base::target::Isa,
    abi: vlk_types::types::Abi,
) -> Option<Placed> {
    use vlk_types::types::{AbiLocation, Passing, StackParam};
    if isa == vlk_base::target::Isa::I386 {
        return None;
    }
    let slot = vlk_arch::arch::pointer_bytes(isa);
    let types: Vec<CType> = params
        .iter()
        .map(|(_, ty)| ty.clone().unwrap_or(CType::U64))
        .collect();
    let layouts = parameter_layouts(&types, isa, abi)?;
    let names = params
        .iter()
        .enumerate()
        .map(|(index, (name, _))| name.clone().unwrap_or_else(|| format!("a{index}")));
    let named = variadic.then_some(layouts.len());
    let placed = abi.place(&layouts, named, None).ok()?;
    let mut registers = Vec::new();
    let mut stack = Vec::new();
    for (position, ((name, ty), value)) in names.zip(types).zip(placed.arguments).enumerate() {
        let Passing::Direct(pieces) = value.passing else {
            return None;
        };
        let [piece] = pieces.as_slice() else {
            return None;
        };
        match piece.location {
            AbiLocation::Register(_) if ty.is_long_double() && value.size > 8 => return None,
            AbiLocation::Register(index) => registers.push((position, Param { index, name, ty })),
            AbiLocation::Stack(offset) => stack.push(StackParam {
                offset,
                size: if packs_stack(abi.convention) {
                    value.size
                } else {
                    value.size.next_multiple_of(u64::from(slot))
                },
                name,
                ty,
                position,
            }),
        }
    }
    Some((registers, stack))
}

/// Whether the convention gives a stack argument its own size, not a slot.
fn packs_stack(convention: vlk_types::types::Convention) -> bool {
    convention == vlk_types::types::Convention::AppleArm64 || convention.go_assembly()
}

/// The layout of each parameter as a call under `abi` passes it.
pub(super) fn parameter_layouts(
    params: &[CType],
    isa: vlk_base::target::Isa,
    abi: vlk_types::types::Abi,
) -> Option<Vec<vlk_types::types::abi::TypeLayout>> {
    use vlk_types::types::abi::{LayoutKind, TypeLayout};
    params
        .iter()
        .map(|ty| {
            if ty.is_long_double() {
                let size = u64::from(vlk_arch::arch::DataModel::of(isa, abi.format).long_double);
                return Some(TypeLayout {
                    size,
                    alignment: Some(size),
                    kind: if size == 8 {
                        LayoutKind::Float(vlk_types::types::Precision::Double)
                    } else {
                        abi.long_double()
                    },
                    trivial: true,
                });
            }
            let word = vlk_arch::arch::pointer_bytes(isa);
            let mut layout = crate::conventions::words::scalar_layout(ty, word)?;
            if packs_stack(abi.convention)
                && let Some((bits, _)) = ty.integer()
            {
                layout.size = u64::from(bits / 8);
                layout.alignment = Some(layout.size);
            }
            Some(layout)
        })
        .collect()
}

/// The convention and the float ABI of a function declared with `types`.
fn abi_of(
    types: &vlk_loader::loader::dwarf::FunctionTypes,
    convention: vlk_types::types::Convention,
    floats: vlk_base::target::FloatAbi,
) -> vlk_types::types::Abi {
    use vlk_types::types::Abi;
    Abi {
        convention,
        floats,
        ..types
            .abi
            .unwrap_or_else(|_| Abi::new(convention, vlk_base::target::Format::Elf))
    }
}

/// The register parameters a declaration whose every parameter has a
/// scalar type the debug information reads places, each by its place in the
/// declaration, with those types; none for any other declaration.
pub(crate) fn declared_parameters(
    types: &vlk_loader::loader::dwarf::FunctionTypes,
    ir: &FunctionIr,
) -> Vec<(usize, Param)> {
    if crate::conventions::declared::has_aggregate(types)
        || types.params.iter().any(|(_, ty)| ty.is_none())
    {
        return Vec::new();
    }
    placed_parameters(types, ir.isa, ir.declaration.convention, ir.float_abi)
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
    if types.variadic || crate::conventions::declared::has_aggregate(types) {
        return None;
    }
    places_one_by_one(&types.params, isa, abi_of(types, convention, float_abi))
}

/// The registers and the words of the stack that `abi` places `params` in,
/// where each has a type and takes one of them.
pub(super) fn places_one_by_one(
    params: &[(Option<String>, Option<CType>)],
    isa: vlk_base::target::Isa,
    abi: vlk_types::types::Abi,
) -> Option<(vlk_types::types::Registers, usize)> {
    let pairs = vlk_arch::arch::register_pairs(isa);
    let single = |ty: &CType| {
        let passed = crate::conventions::words::passed_as(ty, abi.floats);
        !pairs || !crate::conventions::words::wide(&passed) && passed.precision().is_none()
    };
    if !params.iter().all(|(_, ty)| ty.as_ref().is_some_and(single)) {
        return None;
    }
    let (registers, stack) = place_each(params, false, isa, abi)?;
    Some((
        registers.iter().map(|(_, param)| param.index).collect(),
        stack.len(),
    ))
}

/// Cuts what the function returns to its low byte, all a `_Bool` defines of
/// its register: C makes one of a value by testing every bit of it.
fn return_low_byte(ir: &mut FunctionIr) {
    use vlk_ir::ir::{BinOp, Expr, StmtKind};
    for stmt in ir.code.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
        if let StmtKind::Ret { value, .. } = &mut stmt.kind {
            let whole = std::mem::replace(value, Expr::number(0));
            *value = Expr::bin(BinOp::And, low_byte(whole), Expr::number(0xff));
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
            ..
        } if matches!(*rhs, Expr::Const(mask, _) if matches!(mask & 0xff, 0 | 0xff)) => {
            if matches!(*rhs, Expr::Const(mask, _) if mask & 0xff == 0) {
                Expr::number(0)
            } else {
                low_byte(*lhs)
            }
        }
        Expr::Bin {
            op: op @ (BinOp::And | BinOp::Or | BinOp::Xor),
            width,
            lhs,
            rhs,
            ..
        } => Expr::op(op, width, low_byte(*lhs), low_byte(*rhs)),
        expr => expr,
    }
}

pub(crate) fn apply_dwarf_types(
    declared: Option<crate::analysis::word_calls::Declared>,
    ir: &mut FunctionIr,
) {
    let Some(declared) = declared else {
        return;
    };
    let (types, unit) = (&declared.types, &declared.unit);
    ir.types.members = unit.members.clone();
    ir.types.embedded_members = unit.embedded_members.clone();
    ir.types.union_members = unit.union_members.clone();
    ir.types.debug_globals = unit.globals.clone();
    ir.types.definitions = unit.definitions.clone();
    // An aggregate result is returned as its pieces or through memory the
    // caller provides, which no one value of the body has the type of.
    if let Some(ret) = &types.ret
        && types.ret_aggregate_size.is_none()
    {
        ir.declaration.ret_type = ret.clone();
        if ret.is_bool() {
            return_low_byte(ir);
        }
    }
    if crate::conventions::declared::has_aggregate(types) {
        if ir.declaration.convention.splits_wide_arguments() {
            super::pairs32::place_composites(&declared, ir);
        } else if types.variadic {
            name_registers(ir);
        }
        ir.declaration.variadic |= types.variadic;
        return;
    }
    if ir.declaration.convention.platform() == vlk_types::types::Convention::Aapcs32
        && !crate::conventions::declared::aapcs32_words(types, ir.float_abi)
    {
        return;
    }
    // Only a declaration whose every parameter has a type the debug info
    // could read replaces the recovered signature; otherwise its names go
    // onto the recovered parameters in order.
    if types.params.iter().all(|(_, ty)| ty.is_some()) {
        ir.declaration.variadic = types.variadic;
        if !types.params.is_empty() || types.ret_aggregate_size.is_some() {
            place_parameters(types, ir);
        }
    } else {
        for (param, (name, ty)) in ir.declaration.params.iter_mut().zip(&types.params) {
            if let Some(name) = name {
                param.name = name.clone();
            }
            if let Some(ty) = ty {
                param.ty = ty.clone();
            }
        }
    }
}

/// Gives a variadic function the registers its declaration takes named parameters and the
/// address of a result in, read or not: its further arguments follow them. One the code reads
/// keeps the type found for it.
fn name_registers(ir: &mut FunctionIr) {
    use vlk_types::types::{AbiLocation, Passing};
    let signature = ir.declaration.signature.as_ref();
    let Some(abi) = signature.and_then(|signature| signature.abi.as_ref().ok()) else {
        return;
    };
    let address = abi.result.as_ref().map(|value| &value.passing);
    let address = address.filter(|passing| matches!(passing, Passing::Indirect { .. }));
    let passed = abi.arguments.iter().map(|value| &value.passing);
    let named: Vec<RegisterIndex> = (passed.chain(address))
        .flat_map(|passing| match passing {
            Passing::Direct(pieces) => pieces.iter().map(|piece| piece.location).collect(),
            Passing::Indirect { pointer, .. } => vec![*pointer],
        })
        .filter_map(|location| match location {
            AbiLocation::Register(register) => Some(register),
            AbiLocation::Stack(_) => None,
        })
        .collect();
    let convention = ir.declaration.convention;
    let general = convention.arguments().iter().copied();
    let general: Vec<_> = general
        .filter(|register| named.contains(register))
        .collect();
    let others = named.iter().filter(|register| !general.contains(register));
    let read = std::mem::take(&mut ir.declaration.params);
    ir.declaration.params = (general.iter().chain(others).enumerate())
        .map(|(position, register)| {
            let known = read.iter().find(|param| param.index == *register);
            Param {
                index: *register,
                name: format!("a{position}"),
                ty: known.map_or(CType::U64, |param| param.ty.clone()),
            }
        })
        .collect();
}

/// The types of the arguments `call` passes to a function of `prototype`, with those its
/// format asks for.
pub(super) fn passed_types(
    image: &vlk_loader::loader::Image,
    call: &Stmt,
    prototype: &vlk_prototypes::prototypes::Prototype,
) -> Vec<CType> {
    let mut types: Vec<CType> = prototype.passed_params().cloned().collect();
    if let Some(call) = call.call()
        && let Some(args) = &call.args
        && let Some(Expr::Const(address, _)) = prototype.format.and_then(|format| args.get(format))
        && let Some(format) = crate::lift::format_string(image, *address)
    {
        types.extend(vlk_prototypes::prototypes::conversion_types(
            &format,
            prototype.scans,
            vlk_prototypes::prototypes::Dialect::of(image),
            call.convention,
            vlk_arch::arch::DataModel::of(image.isa, image.format),
        ));
    }
    types
}

/// Library prototypes type the values the body passes and receives, and
/// parameters passed on unchanged where a variadic format takes them, or
/// stack parameters that the body reads only to pass on unchanged.
pub(crate) fn apply_prototypes(ir: &mut FunctionIr, image: &vlk_loader::loader::Image) {
    use vlk_ir::ir::StmtKind;
    use vlk_prototypes::prototypes::{called, preferred};
    let held = crate::types::variables::copied;
    let stack_parameters = std::cell::OnceCell::new();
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
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        let Some(call) = stmt.call() else {
            continue;
        };
        let Some(args) = &call.args else {
            continue;
        };
        let declared = called(image, stmt);
        // Of a message only the format tells types.
        let message = match declared {
            Some(_) => None,
            None => crate::lift::messages::with_format(image, call),
        };
        let Some(prototype) = declared.or(message.as_ref()) else {
            continue;
        };
        let types: Vec<CType> = passed_types(image, stmt, prototype)
            .iter()
            .map(|ty| ty.held(ir.isa, ir.float_abi))
            .collect();
        let fixed = prototype.params.len();
        let untyped = if message.is_some() { fixed } else { 0 };
        let typed_arguments = args.iter().zip(&types).enumerate().skip(untyped);
        for (position, (arg, ty)) in typed_arguments {
            if let Some((offset, width)) = stack_load(ir, arg) {
                let slots = stack_parameters.get_or_init(|| kept_stack_parameters(ir));
                let Some(slot) = slots.iter().copied().find(|slot| {
                    let param = &ir.declaration.stack_params[*slot];
                    param.offset == offset && param.size == u64::from(width)
                }) else {
                    continue;
                };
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
            if position >= fixed
                && ir
                    .declaration
                    .params
                    .iter()
                    .any(|param| param.index == index)
            {
                offer(&mut variadic, index, ty);
            } else if (vlk_ir::ir::TEMP_BASE..vlk_ir::ir::VALUE_BASE).contains(&index) {
                offer(&mut values, index, ty);
            }
        }
        if message.is_none()
            && let Some(output) =
                vlk_prototypes::prototypes::scalar_call_output(stmt, &prototype.ret)
        {
            let ret = prototype.ret.held(ir.isa, ir.float_abi);
            offer(&mut values, output.dest.index, &ret);
        }
    }
    let mut written_through = rustc_hash::FxHashSet::default();
    let mut store_addresses = Vec::new();
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        if let StmtKind::Store { addr, .. } = &stmt.kind {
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
    for param in &mut ir.declaration.params {
        if let Some(ty) = variadic.get(&param.index) {
            settle_param(param, &mutable(ty, written_through.contains(&param.index)));
        }
    }
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let reads = |offset: i64| {
        ir.code
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .flat_map(Stmt::operands)
            .map(|operand| stack_slot_loads(operand, sp, offset))
            .sum::<usize>()
    };
    for (slot, ty) in named_stack {
        if !variadic_stack.contains_key(&slot)
            && reads(ir.declaration.stack_params[slot].offset) == passed[&slot]
        {
            variadic_stack.insert(slot, ty);
        }
    }
    for (slot, ty) in variadic_stack {
        let param = &mut ir.declaration.stack_params[slot];
        let written = store_addresses
            .iter()
            .any(|addr| stack_slot_loads(addr, sp, param.offset) != 0);
        settle_type(&mut param.ty, &mutable(&ty, written));
    }
    // A structure the body's accesses gave a variable says more than a
    // prototype's pointer.
    for (variable, ty) in values {
        let ty = mutable(&ty, written_through.contains(&variable));
        ir.types.value_types.entry(variable).or_insert(ty);
    }
}

/// The offset and width of the stack slot `arg` reads.
fn stack_load(ir: &FunctionIr, arg: &vlk_ir::ir::Expr) -> Option<(i64, u8)> {
    let vlk_ir::ir::Expr::Load { addr, width, .. } = arg else {
        return None;
    };
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    Some((vlk_ir::ir::memory::sp_offset(addr, sp)?, *width))
}

/// The stack parameters whose slots the body never writes, so that they hold what the
/// caller passed.
fn kept_stack_parameters(ir: &FunctionIr) -> Vec<usize> {
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    if vlk_ir::ir::memory::frame_addresses_escape(&ir.code.blocks, sp) {
        return Vec::new();
    }
    let stores: Vec<(i64, i64)> = ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter_map(|stmt| match &stmt.kind {
            vlk_ir::ir::StmtKind::Store { addr, width, .. } => {
                let start = vlk_ir::ir::memory::sp_offset(addr, sp)?;
                Some((start, start.saturating_add(i64::from(*width))))
            }
            _ => None,
        })
        .collect();
    (0..ir.declaration.stack_params.len())
        .filter(|slot| {
            let param = &ir.declaration.stack_params[*slot];
            let end = param.offset.saturating_add_unsigned(param.size);
            stores
                .iter()
                .all(|(from, to)| *from >= end || param.offset >= *to)
        })
        .collect()
}

/// How many loads in `expr` read the stack slot at `offset`.
fn stack_slot_loads(expr: &vlk_ir::ir::Expr, sp: RegisterIndex, offset: i64) -> usize {
    vlk_ir::ir::visit::loads(expr)
        .into_iter()
        .filter(|(addr, _)| vlk_ir::ir::memory::sp_offset(addr, sp) == Some(offset))
        .count()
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

#[cfg(test)]
mod tests;
