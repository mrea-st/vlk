use vlk_arch::arch::x86::{ST0, ZMM_UPPER};
use vlk_ir::ir::visit::named_wide_x86_registers;
use vlk_ir::ir::{Block, Expr, Operation, RegRef, Stmt, StmtKind};
use vlk_types::types::CallKind;

/// Every convention lets a function called change the zmm bits above ymm, zmm16 to zmm31
/// and the mask registers, which the kernel keeps; only functions that name them get the
/// change made explicit. A clearing alone, as each VEX write does, is dropped: no caller
/// relies on it.
pub(in crate::lift) fn clobber_wide_registers(blocks: &mut [Block]) {
    let wide = ZMM_UPPER..ST0;
    let clears = |stmt: &Stmt| matches!(&stmt.kind, StmtKind::Assign { dest, value: Expr::Const(0, _), .. } if wide.contains(&dest.index));
    let named = named_wide_x86_registers(
        blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .filter(|stmt| !clears(stmt)),
    );
    if named.is_empty() {
        for block in blocks {
            block.stmts.retain(|stmt| !clears(stmt));
        }
        return;
    }
    for block in blocks {
        let mut statements = Vec::with_capacity(block.stmts.len());
        for stmt in std::mem::take(&mut block.stmts) {
            let call = matches!(&stmt.kind, StmtKind::Call(call) if call.kind != CallKind::Syscall);
            statements.push(stmt);
            if call {
                statements.extend(named.iter().map(|index| {
                    Stmt::assign(
                        RegRef {
                            index: *index,
                            width: 64,
                        },
                        Expr::apply(Operation::Undefined, Vec::new()),
                    )
                }));
            }
        }
        block.stmts = statements;
    }
}
