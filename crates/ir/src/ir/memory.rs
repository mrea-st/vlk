//! What statements and addresses say about memory: shared by the passes and
//! the validator, which checks them.

use super::{BinOp, Block, Call, Expr, MachineInstruction, Stmt, StmtKind};
use vlk_arch::arch::RegisterIndex;

/// How much of the caller's stack a callee may write.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CallReach {
    /// The bytes below the stack pointer at the call plus `past`, but for those
    /// from `kept.0` to `kept.1` past it.
    Stack { past: i64, kept: (i64, i64) },
    /// The bytes below the caller's stack pointer on entry.
    Entry,
}

impl CallReach {
    /// Whether a callee that reaches only the stack leaves the bytes from `start` to
    /// `end` past the stack pointer at the call alone; None for one that reaches the
    /// caller's whole frame.
    #[must_use]
    pub fn keeps(self, start: i64, end: i64) -> Option<bool> {
        match self {
            Self::Stack { past, kept } => Some(start >= past || (kept.0 <= start && end <= kept.1)),
            Self::Entry => None,
        }
    }
}

/// The offset of `addr` from the stack pointer `sp`, when it is one.
pub fn sp_offset(addr: &Expr, sp: RegisterIndex) -> Option<i64> {
    match split_offset(addr) {
        (Expr::Reg { index, .. }, offset) if *index == sp => Some(offset),
        _ => None,
    }
}

/// What of a caller's stack the callee of `call` may write, for a caller of
/// convention `caller` that hands no frame address out; None when the callee
/// may write any memory. The callee writes from the stack pointer to past
/// its stack arguments: a slot of the convention for each argument past those
/// it passes in registers, or the eight bytes of one that may be a 64-bit
/// value, counted from where it places them, which
/// covers the home slots some conventions reserve for register arguments,
/// and at least to the end of the aligned slot holding each stack argument
/// read where it lies, at the offset `past_sp` gives from the stack pointer at
/// the call; a callee of Go's assembly ABI writes the arguments and results its
/// function table gives, wherever its caller read them. All of this is from where the call was made, which
/// lies the call's `stack_depth` below where the stack pointer stands; the
/// bytes returned are from where it stands.
pub fn call_reach(
    call: &Stmt,
    caller: vlk_types::types::Convention,
    past_sp: impl Fn(&Expr) -> Option<i64>,
) -> Option<CallReach> {
    use vlk_types::types::Convention;
    let Call {
        args,
        convention,
        stack_depth,
        argument_bytes,
        ..
    } = call.call()?;
    let depth = i64::try_from(*stack_depth).ok()?;
    let Some(args) = args else {
        let aapcs64 = caller == *convention
            && matches!(
                caller,
                Convention::Aapcs64 | Convention::AppleArm64 | Convention::WindowsArm64
            );
        return aapcs64.then_some(CallReach::Entry);
    };
    // Go's write barrier takes its arguments in registers and keeps to its own frame.
    let args = if convention.go_write_barrier() {
        &[][..]
    } else {
        args
    };
    let start = match convention.stack_arguments() {
        Some(start) => start - convention.pushed_by_call(),
        None if convention.go_write_barrier() => 0,
        None => return None,
    };
    let slot = convention.stack_slot_bytes();
    // A callee of Go's register convention spills its register arguments to
    // the caller's frame, where a caller of the same convention keeps
    // nothing it reads after the call.
    let written = if convention.go_registers() && *convention != caller {
        0
    } else {
        convention.register_arguments()
    };
    let mut reach = start;
    for arg in args.iter().skip(written) {
        let bytes = if (1..=32).contains(&super::semantics::width(arg)) {
            4
        } else {
            8
        };
        reach = reach.checked_add(bytes.max(slot))?;
    }
    if convention.go_assembly() {
        reach = reach.max(start.checked_add(i64::from((*argument_bytes)?))?);
    }
    // Past the bytes the function table gives, a word read off the frame is a value passed.
    let words = args
        .iter()
        .filter(|_| !convention.go_assembly())
        .skip(convention.register_arguments())
        .flat_map(argument_words);
    for (addr, width) in words {
        let end = past_sp(addr)
            .and_then(|offset| offset.checked_add(depth))
            .and_then(|offset| offset.checked_add(i64::from(width)));
        if let Some(end) = end {
            reach = reach.max(end.saturating_add(slot - 1) & !(slot - 1));
        }
    }
    let kept = convention.kept_at_call();
    Some(CallReach::Stack {
        past: reach.checked_sub(depth)?,
        kept: (kept.0.checked_sub(depth)?, kept.1.checked_sub(depth)?),
    })
}

/// The memory an argument is passed in when it travels on the stack: the
/// load it is, or the two halves of a 64-bit value joined from 32-bit words.
pub fn argument_words(arg: &Expr) -> Vec<(&Expr, u8)> {
    fn word(expr: &Expr) -> Option<(&Expr, u8)> {
        match expr {
            Expr::Load { addr, width, .. } => Some((addr, *width)),
            Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
                ..
            } if **rhs == Expr::number(0xffff_ffff) => word(lhs),
            _ => None,
        }
    }
    if let Some((low, high)) = super::visit::halves(arg) {
        return word(low).into_iter().chain(word(high)).collect();
    }
    match arg {
        Expr::Bin {
            op: BinOp::Or, lhs, ..
        } => word(lhs).into_iter().collect(),
        Expr::Load { addr, width, .. } => vec![(addr, *width)],
        _ => Vec::new(),
    }
}

/// True for the machine statements no memory access may move across.
pub fn memory_ordering_barrier(stmt: &Stmt) -> bool {
    if let StmtKind::Machine {
        instruction: MachineInstruction::X86System(system),
        ..
    } = &stmt.kind
    {
        return !system.only_reads();
    }
    matches!(
        &stmt.kind,
        StmtKind::Machine {
            instruction: MachineInstruction::Atomic { .. }
                | MachineInstruction::ArmSystem { .. }
                | MachineInstruction::RiscvCsr { .. }
                | MachineInstruction::MipsFloatControl { .. }
                | MachineInstruction::ArmFloatStatus { .. }
                | MachineInstruction::ArmFloatSystem { .. }
                | MachineInstruction::ArmSpecial { .. }
                | MachineInstruction::ArmStateChange(_)
                | MachineInstruction::ArmCoprocessor { .. }
                | MachineInstruction::ArmPrivilegedCall { .. }
                | MachineInstruction::PowerPcFloatStatus(_)
                | MachineInstruction::ArmBarrier { .. }
                | MachineInstruction::ArmHint { .. }
                | MachineInstruction::ArmState { .. }
                | MachineInstruction::ArmMaintenance { .. }
                | MachineInstruction::Fence(_)
                | MachineInstruction::X86Fence { .. }
                | MachineInstruction::ArmExclusive { .. }
                | MachineInstruction::ArmCacheZero
                | MachineInstruction::ArmSemihost { .. }
                | MachineInstruction::WasmMemory { grow: true }
                | MachineInstruction::WasmWait { .. }
                | MachineInstruction::WasmNotify,
            ..
        }
    )
}

/// The memory a statement may write; it need not write all of it.
#[derive(Debug, Clone, Copy)]
pub enum MayWrite<'a> {
    Nothing,
    Bytes(&'a Expr, u8),
    Anything,
}

/// What `stmt` may write. What orders memory for other threads counts as writing what
/// they may write.
pub fn may_write(stmt: &Stmt) -> MayWrite<'_> {
    if memory_ordering_barrier(stmt) {
        return MayWrite::Anything;
    }
    match &stmt.kind {
        StmtKind::Store { addr, width, .. } => MayWrite::Bytes(addr, *width),
        StmtKind::Machine { .. } => match (stmt.machine_access(), stmt.machine_memory()) {
            (_, Some((addr, accessed))) if accessed.writes => MayWrite::Bytes(addr, accessed.bytes),
            (super::MachineAccess::None, _) | (_, Some(_)) => MayWrite::Nothing,
            _ => MayWrite::Anything,
        },
        StmtKind::Call(_) | StmtKind::Unsupported { .. } => MayWrite::Anything,
        _ => MayWrite::Nothing,
    }
}

/// How far a frame address may lie from the stack pointer's entry value on a
/// 32-bit architecture, whose stack pointer starts farther than this from
/// both ends of the address space.
pub const NARROW_FRAME: i64 = 1 << 20;

/// Whether an address in the frame is used as a value: stored, passed, or
/// computed with, rather than only loaded and stored through.
pub fn frame_addresses_escape(blocks: &[Block], sp: RegisterIndex) -> bool {
    fn escapes(expr: &Expr, sp: RegisterIndex) -> bool {
        match expr {
            Expr::Reg { index, .. } => *index == sp,
            Expr::Load { addr, .. } => {
                let (base, _) = split_offset(addr);
                if matches!(base, Expr::Reg { index, .. } if *index == sp) {
                    false
                } else {
                    escapes(addr, sp)
                }
            }
            list if super::va_list::is_list(list) => false,
            other => super::visit::children(other)
                .into_iter()
                .any(|child| escapes(child, sp)),
        }
    }
    blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| match stmt {
            Stmt {
                kind: StmtKind::Assign { dest, .. },
                ..
            } if dest.index == sp => false,
            _ if super::va_list::is_list_access(stmt) => false,
            Stmt {
                kind: StmtKind::Store { addr, value, .. },
                ..
            } => {
                let (base, _) = split_offset(addr);
                escapes(value, sp)
                    || (!matches!(base, Expr::Reg { index, .. } if *index == sp)
                        && escapes(addr, sp))
            }
            other => {
                // An address that is only read or written through stays here.
                let through = usize::from(other.plain_machine_memory().is_some());
                other
                    .operands()
                    .into_iter()
                    .skip(through)
                    .any(|value| escapes(value, sp))
            }
        })
}

/// Whether two ranges, each an address and a number of bytes, share no byte where
/// addresses have `bits` bits and go on at zero past the last one.
pub fn apart(bits: u32, (one, bytes): (u64, u8), (other, other_bytes): (u64, u8)) -> bool {
    let distance = |from: u64, to: u64| to.wrapping_sub(from) & super::semantics::mask(bits);
    distance(one, other) >= u64::from(bytes) && distance(other, one) >= u64::from(other_bytes)
}

/// True when the two accesses provably touch different bytes: the same base
/// at constant offsets whose ranges do not meet.
pub fn disjoint(a: &Expr, a_width: u8, b: &Expr, b_width: u8) -> bool {
    // Two addresses wrapped to 32 bits from one base lie a constant apart modulo 2^32.
    fn wrapped(addr: &Expr) -> Option<(&Expr, i64)> {
        match addr {
            Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
                ..
            } if matches!(rhs.as_ref(), Expr::Const(0xffff_ffff, _)) => Some(split_offset(lhs)),
            Expr::Reg { width: ..=32, .. } => Some((addr, 0)),
            _ => None,
        }
    }
    if let (Some((a_base, a_offset)), Some((b_base, b_offset))) = (wrapped(a), wrapped(b)) {
        return a_base == b_base
            && apart(32, (a_offset as u64, a_width), (b_offset as u64, b_width));
    }
    let (a_base, a_offset) = split_offset(a);
    let (b_base, b_offset) = split_offset(b);
    if a_base != b_base {
        return false;
    }
    let (Some(a_end), Some(b_end)) = (
        a_offset.checked_add(i64::from(a_width)),
        b_offset.checked_add(i64::from(b_width)),
    ) else {
        return false;
    };
    a_end <= b_offset || b_end <= a_offset
}

/// True when every load in the value provably reads other bytes than the
/// `width` bytes at `addr`.
pub fn loads_avoid(value: &Expr, addr: &Expr, width: u8) -> bool {
    match value {
        Expr::Load {
            addr: read,
            width: read_width,
            ..
        } => disjoint(read, *read_width, addr, width) && loads_avoid(read, addr, width),
        _ => super::visit::children(value)
            .into_iter()
            .all(|child| loads_avoid(child, addr, width)),
    }
}

/// The address `offset` bytes past `register`, as [`split_offset`] takes it apart.
pub fn address(register: RegisterIndex, offset: i64) -> Expr {
    let base = Expr::reg(register, 64);
    if offset == 0 {
        base
    } else {
        Expr::bin(BinOp::Add, base, Expr::number(offset as u64))
    }
}

pub fn split_offset(addr: &Expr) -> (&Expr, i64) {
    match addr {
        Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
            ..
        } => match rhs.as_ref() {
            Expr::Const(offset, _) => (lhs, *offset as i64),
            _ => (addr, 0),
        },
        _ => (addr, 0),
    }
}

#[cfg(test)]
mod tests;
