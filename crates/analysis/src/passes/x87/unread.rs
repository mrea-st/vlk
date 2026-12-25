//! Drops what is written on the x87 register stack and never read.

use rustc_hash::FxHashSet;
use vlk_arch::arch::RegisterIndex;

use vlk_arch::arch::x86::{RSP, ST0, X87_RESULT};
use vlk_base::target::Isa;
use vlk_ir::ir::temporaries::X86_HELD;
use vlk_ir::ir::visit::{collect_reads, for_each_write};
use vlk_ir::ir::{Block, Expr, Stmt, StmtKind};

use vlk_ir::ir::frame::reads_outside_frame;

const STACK: std::ops::Range<RegisterIndex> = ST0..X87_RESULT;
const HELD: std::ops::Range<RegisterIndex> = X86_HELD..X86_HELD + 4;
const _: () =
    assert!(STACK.end - STACK.start + HELD.end - HELD.start <= u64::BITS as RegisterIndex);

/// The registers of the stack, then the places its values are held in while an
/// instruction writes it, each as a bit; zero for any other register.
fn bit(register: RegisterIndex) -> u64 {
    if STACK.contains(&register) {
        1 << (register - STACK.start)
    } else if HELD.contains(&register) {
        1 << (STACK.end - STACK.start + register - HELD.start)
    } else {
        0
    }
}

fn read(value: &Expr) -> u64 {
    let mut reads = FxHashSet::default();
    collect_reads(value, &mut reads);
    reads
        .into_iter()
        .fold(0, |bits, register| bits | bit(register))
}

/// Whether `stmt` stays where the bits of `live` are read after it; if so `live` becomes
/// what is read from it on.
fn keep(stmt: &Stmt, live: &mut u64, outside: &dyn Fn(&Expr) -> bool) -> bool {
    if let StmtKind::Assign { dest, value, .. } = &stmt.kind
        && bit(dest.index) != 0
        && *live & bit(dest.index) == 0
        && !outside(value)
    {
        return false;
    }
    for_each_write(stmt, |register| *live &= !bit(register));
    for operand in stmt.operands() {
        *live |= read(operand);
    }
    true
}

/// An unmodeled instruction is printed as a note that names no value, so what only one of
/// those reads goes too; a load from memory other than the frame stays.
pub(crate) fn drop_unread(blocks: &mut [Block]) {
    let written =
        |stmt: &Stmt| matches!(&stmt.kind, StmtKind::Assign { dest, .. } if bit(dest.index) != 0);
    let leaves = |stmt: &Stmt| matches!(&stmt.kind, StmtKind::BrIndirect { .. });
    let mut stmts = blocks.iter().flat_map(|block| &block.stmts);
    if !stmts.clone().any(written) || stmts.any(leaves) {
        return;
    }
    let frame_pointer = frame_pointer(blocks);
    let outside = |value: &Expr| {
        reads_outside_frame(value, RSP)
            && frame_pointer.is_none_or(|register| reads_outside_frame(value, register))
    };
    let cfg = vlk_ir::ir::cfg::Cfg::normal(blocks);
    let after = |entries: &[u64], index: usize| {
        cfg.successors[index]
            .iter()
            .fold(0, |live, next| live | entries[*next])
    };
    let entries = vlk_ir::ir::cfg::backward(&cfg, &0, |index, known, live| {
        *live = after(known, index);
        for stmt in blocks[index].stmts.iter().rev() {
            keep(stmt, live, &outside);
        }
    });
    for (index, block) in blocks.iter_mut().enumerate() {
        let mut live = after(&entries, index);
        let mut kept: Vec<Stmt> = std::mem::take(&mut block.stmts)
            .into_iter()
            .rev()
            .filter(|stmt| keep(stmt, &mut live, &outside))
            .collect();
        kept.reverse();
        block.stmts = kept;
    }
}

/// The frame pointer, where everything it is set to but the caller's value put back comes
/// from the stack pointer.
fn frame_pointer(blocks: &[Block]) -> Option<RegisterIndex> {
    let register = vlk_arch::arch::frame_pointer(Isa::X86_64);
    let mut set = blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter_map(|stmt| match &stmt.kind {
            StmtKind::Assign { dest, value, .. } if dest.index == register => Some(value),
            _ => None,
        })
        .filter(|value| !matches!(value, Expr::Load { .. }))
        .peekable();
    let from_stack = |value: &Expr| {
        let mut reads = FxHashSet::default();
        collect_reads(value, &mut reads);
        reads.contains(&RSP)
    };
    (set.peek().is_some() && set.all(from_stack)).then_some(register)
}
