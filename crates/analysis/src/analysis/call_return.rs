use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::{Call, FunctionIr, Stmt, StmtKind};
use vlk_program::program::{Program, Returned};
use vlk_prototypes::prototypes;

use super::summary;

/// A function that only returns what its callees return returns as wide a value as
/// they do, or nothing.
pub(super) fn apply_call_return(ir: &mut FunctionIr, program: &Program) {
    let image = program.image();
    use vlk_ir::ir::{BinOp, Expr};
    use vlk_types::types::CType;
    // Each return must give a call's result, as the loop checks.
    if ir.declaration.ret_type == CType::Void {
        return;
    }
    let model = vlk_arch::arch::DataModel::of(image.isa, image.format);
    let mut width = None;
    for block in &ir.code.blocks {
        let Some(Stmt {
            kind: StmtKind::Ret { value, .. },
            ..
        }) = block.stmts.last()
        else {
            continue;
        };
        let value = match value {
            Expr::SignExtend { value, .. } => value.as_ref(),
            value => value,
        };
        let (register, offset) = match value {
            Expr::Reg { index, .. } => (*index, false),
            Expr::Bin {
                op: BinOp::Add | BinOp::Sub,
                lhs,
                rhs,
                ..
            } if matches!(rhs.as_ref(), Expr::Const(..)) => match lhs.as_ref() {
                Expr::Reg { index, .. } => (*index, true),
                _ => return,
            },
            _ => return,
        };
        let Some(
            call @ Stmt {
                kind: StmtKind::Call(Call { target, .. }),
                ..
            },
        ) = returning_call(ir, block, register)
        else {
            return;
        };
        let prototype = prototypes::called(image, call);
        // A sum computed in more bits than the callee returns is no value of its type.
        let bits = if ir.declaration.ret_type.is_32_bit_int() {
            32
        } else {
            u32::from(vlk_arch::arch::pointer_bits(ir.isa))
        };
        if offset
            && !prototype.is_some_and(|prototype| {
                prototype
                    .ret
                    .integer_in(model)
                    .is_some_and(|(width, _)| width == bits)
            })
        {
            return;
        }
        let returned = register;
        let returned_type = match (prototype, target) {
            (Some(prototype), _) => prototype.ret.clone(),
            // The structures a function names are its own.
            (None, Some(target)) => match summary::summary(program, *target).returned {
                Returned::Nothing => CType::Void,
                Returned::Integer(bytes) => CType::int(bytes, false),
                Returned::Pointer => CType::pointer_to(CType::Void),
                Returned::Never | Returned::Unknown => return,
            },
            (None, None) => return,
        };
        let output = if returned_type == CType::Void {
            call.primary_call_output()
        } else {
            prototypes::scalar_call_output(call, &returned_type)
        };
        let Some(carried) = output.map(|output| output.dest.index) else {
            return;
        };
        if returned != carried {
            return;
        }
        let pointer = vlk_arch::arch::pointer_bytes(ir.isa);
        let word = |ty: &CType| {
            ty.is_pointer() || matches!(ty, CType::Int { bytes, .. } if *bytes == pointer)
        };
        width = match width {
            None => Some(returned_type),
            Some(width) if width == returned_type => Some(width),
            // A pointer and an integer of its size are as wide as either.
            Some(width) if word(&width) && word(&returned_type) => Some(CType::int(pointer, false)),
            Some(_) => return,
        };
    }
    match (width, &ir.declaration.ret_type) {
        (Some(CType::Void), _) => {
            ir.declaration.ret_type = CType::Void;
            for block in &mut ir.code.blocks {
                if let Some(Stmt {
                    kind: StmtKind::Ret { value, .. },
                    ..
                }) = block.stmts.last_mut()
                {
                    *value = Expr::number(0);
                }
            }
        }
        // Callers read all of a result that is not known to be narrow, and what the callee
        // leaves above the low word need not be its extension.
        (Some(CType::Int { bytes: 4, .. }), CType::Int { bytes: 8, .. })
            if !summary::summary(program, ir.addr).narrow_return => {}
        (Some(CType::Int { bytes, .. }), CType::Int { signed, .. }) => {
            ir.declaration.ret_type = CType::int(bytes, *signed);
        }
        (Some(CType::Int { .. }) | None, _) => {}
        (Some(given), _) => ir.declaration.ret_type = given,
    }
}

/// The call whose result `block`, ending in a return, returns in `register`:
/// the call just before the return, or the only statement anywhere that
/// sets the variable, which nothing but returns reads, so that the function
/// passes the result on as the callee gives it.
fn returning_call<'a>(
    ir: &'a vlk_ir::ir::FunctionIr,
    block: &'a vlk_ir::ir::Block,
    register: RegisterIndex,
) -> Option<&'a Stmt> {
    if let [
        ..,
        call @ Stmt {
            kind: StmtKind::Call(_),
            ..
        },
        Stmt {
            kind: StmtKind::Ret { .. },
            ..
        },
    ] = block.stmts.as_slice()
    {
        return Some(call);
    }
    if register < vlk_ir::ir::VARIABLE_BASE {
        return None;
    }
    let stmts = || ir.code.blocks.iter().flat_map(|block| &block.stmts);
    let mut definitions =
        stmts().filter(|stmt| vlk_ir::ir::visit::statement_writes_register(stmt, register));
    let only = definitions.next()?;
    let read_elsewhere = stmts().any(|stmt| {
        !matches!(&stmt.kind, StmtKind::Ret { .. })
            && vlk_ir::ir::visit::statement_reads_register(stmt, register)
    });
    (definitions.next().is_none() && !read_elsewhere && matches!(&only.kind, StmtKind::Call(_)))
        .then_some(only)
}
