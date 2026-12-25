use rustc_hash::FxHashSet;
use vlk_arch::arch::RegisterIndex;

use vlk_arch::arch::x86::{FS_BASE, XMM0};
use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, Block, Call, Expr, RegRef, Stmt, StmtKind};
use vlk_loader::loader::Image;

/// The register Go code on x86-64 holds the running goroutine in.
pub(super) const GOROUTINE: RegisterIndex = 14;

/// Whether `addr` is where Go code on x86-64 keeps the running goroutine of the thread.
pub(super) fn goroutine_slot(addr: &Expr) -> bool {
    matches!(addr, Expr::Bin { op: BinOp::Add, lhs, rhs, .. }
        if matches!(lhs.as_ref(), Expr::Reg { index: FS_BASE, .. })
            && matches!(rhs.as_ref(), Expr::Const(0xffff_ffff_ffff_fff8, _)))
}

/// Whether Go code on x86-64 loads the running goroutine from its slot again.
fn reloads_goroutine(dest: &RegRef, value: &Expr) -> bool {
    matches!(
        dest,
        RegRef {
            index: GOROUTINE,
            width: 64
        }
    ) && matches!(value, Expr::Load { addr, width: 8, .. } if goroutine_slot(addr))
}

/// Drops the loads of [`reloads_goroutine`]: what a call left in r14 is read again after it.
pub(super) fn drop_goroutine_reloads(blocks: &mut [Block], isa: Isa) {
    if isa != Isa::X86_64 {
        return;
    }
    for block in blocks.iter_mut() {
        block.stmts.retain(|stmt| {
            !matches!(&stmt.kind, StmtKind::Assign { dest, value }
                if reloads_goroutine(dest, value))
        });
    }
}

/// Sets xmm15 to zero at the start of Go code on x86-64, where every caller has it so.
pub(super) fn initialize_zero_register(blocks: &mut [Block], isa: Isa) {
    if isa != Isa::X86_64 {
        return;
    }
    let Some(first) = blocks.first_mut() else {
        return;
    };
    let zero = [XMM0 + 31, XMM0 + 30].map(|index| {
        let half = RegRef { index, width: 64 };
        Stmt::assign(half, Expr::number(0))
    });
    first.stmts.splice(..0, zero);
}

/// Drops the stack-growth check a Go function starts with, and the blocks that grow
/// the stack and restart.
pub(super) fn drop_stack_growth_check(blocks: &mut Vec<Block>, image: &Image) {
    let grows = |target: u64| {
        image
            .functions
            .get(&target)
            .and_then(|function| function.name.as_deref())
            .is_some_and(|name| name.starts_with("runtime.morestack"))
    };
    let Some(entry) = blocks.first().map(|block| block.start) else {
        return;
    };
    let mut dropped = FxHashSet::default();
    for index in 0..blocks.len() {
        let Some(Stmt {
            kind: StmtKind::Brif { target, .. },
            ..
        }) = blocks[index].stmts.last()
        else {
            continue;
        };
        let target = *target;
        let Some(growth) = blocks.iter().position(|block| block.start == target) else {
            continue;
        };
        let calls_growth = blocks[growth]
            .stmts
            .iter()
            .any(|stmt| matches!(&stmt.kind, StmtKind::Call(Call { target: Some(callee), .. }) if grows(*callee)));
        let Some(next) = blocks.get(index + 1).map(|block| block.start) else {
            continue;
        };
        if !calls_growth {
            continue;
        }
        // What the check compares is read for it alone: the stack limit,
        // which AArch64 loads into a scratch register first, and for a
        // large frame the stack pointer less the frame.
        let Some(Stmt {
            kind: StmtKind::Brif { lhs, rhs, .. },
            ..
        }) = blocks[index].stmts.last()
        else {
            continue;
        };
        let sp = vlk_arch::arch::stack_pointer(image.isa);
        let mut compared = rustc_hash::FxHashSet::default();
        vlk_ir::ir::visit::collect_reads(lhs, &mut compared);
        vlk_ir::ir::visit::collect_reads(rhs, &mut compared);
        compared.remove(&sp);
        let stmts = &mut blocks[index].stmts;
        let mut kept = stmts.len() - 1;
        while kept > 0
            && let StmtKind::Assign { dest, value, .. } = &stmts[kept - 1].kind
            && compared.contains(&dest.index)
        {
            vlk_ir::ir::visit::collect_reads(value, &mut compared);
            compared.remove(&sp);
            kept -= 1;
        }
        stmts.drain(kept..stmts.len() - 1);
        *blocks[index].stmts.last_mut().expect("a branch") = Stmt::branch(next);
        dropped.insert(growth);
        if let Some(next) = blocks.get(growth + 1)
            && matches!(next.stmts.last(), Some(Stmt { kind: StmtKind::Br { target: start, .. }, .. }) if *start == entry)
        {
            dropped.insert(growth + 1);
        }
    }
    let mut index = 0;
    blocks.retain(|_| {
        index += 1;
        !dropped.contains(&(index - 1))
    });
}
