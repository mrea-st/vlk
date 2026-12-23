use rustc_hash::FxHashSet;

use vlk_ir::ir::{Call, Stmt, StmtKind};
use vlk_loader::loader::Image;

/// Go code on x86-64 keeps xmm15 zero: it holds zero as a function starts
/// and after every call. It keeps the goroutine in r14 too, and reloading it
/// from thread-local storage after a call changes nothing.
pub(super) fn initialize_go_registers(
    blocks: &mut [vlk_ir::ir::Block],
    isa: vlk_base::target::Isa,
) {
    if isa != vlk_base::target::Isa::X86_64 {
        return;
    }
    for block in blocks.iter_mut() {
        block.stmts.retain(|stmt| {
            !matches!(&stmt.kind, vlk_ir::ir::StmtKind::Assign {
                dest: vlk_ir::ir::RegRef { index: 14, width: 64 },
                value: vlk_ir::ir::Expr::Load { addr, width: 8, .. },
                ..
            } if matches!(addr.as_ref(), vlk_ir::ir::Expr::Bin {
                    op: vlk_ir::ir::BinOp::Add,
                    lhs,
                    rhs, ..
                } if matches!(lhs.as_ref(), vlk_ir::ir::Expr::Reg { index: vlk_arch::arch::x86::FS_BASE, .. })
                    && matches!(rhs.as_ref(), vlk_ir::ir::Expr::Const(0xffff_ffff_ffff_fff8, _))))
        });
    }
    let Some(first) = blocks.first_mut() else {
        return;
    };
    for half in [
        vlk_arch::arch::x86::XMM0 + 30,
        vlk_arch::arch::x86::XMM0 + 31,
    ] {
        first.stmts.insert(
            0,
            vlk_ir::ir::Stmt::assign(
                vlk_ir::ir::RegRef {
                    index: half,
                    width: 64,
                },
                vlk_ir::ir::Expr::number(0),
            ),
        );
    }
}

/// Drops the stack-growth check a Go function starts with, and the blocks that grow
/// the stack and restart.
pub(super) fn drop_stack_growth_check(blocks: &mut Vec<vlk_ir::ir::Block>, image: &Image) {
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
