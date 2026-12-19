use rustc_hash::FxHashSet;

use vlk_ir::ir::{FunctionIr, Stmt};
use vlk_program::program::Program;
use vlk_prototypes::prototypes;

use super::analyze;

/// A function that only returns what its callees return returns as wide a value as
/// they do, or nothing.
pub(super) fn apply_call_return(ir: &mut FunctionIr, program: &Program) {
    let image = &program.image;
    use vlk_ir::ir::{BinOp, Expr};
    use vlk_types::types::CType;
    // Each return must give a call's result, as the loop checks.
    if ir.ret_type == CType::Void {
        return;
    }
    let mut width = None;
    for block in &ir.blocks {
        let Some(Stmt::Ret { value, .. }) = block.stmts.last() else {
            continue;
        };
        let (register, offset) = match value {
            Expr::Reg { index, .. } => (*index, false),
            Expr::Bin {
                op: BinOp::Add | BinOp::Sub,
                lhs,
                rhs,
            } if matches!(rhs.as_ref(), Expr::Const(_)) => match lhs.as_ref() {
                Expr::Reg { index, .. } => (*index, true),
                _ => return,
            },
            _ => return,
        };
        let Some(call @ Stmt::Call { target, .. }) = returning_call(ir, block, register) else {
            return;
        };
        let prototype = prototypes::called(image, call);
        if offset && !prototype.is_some_and(|prototype| prototype.ret.integer().is_some()) {
            return;
        }
        let returned = register;
        let returned_type = match (prototype, target) {
            (Some(prototype), _) => prototype.ret.clone(),
            (None, Some(target)) => match returned_type(program, *target) {
                Some(returned_type) => returned_type,
                None => return,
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
        if returned != carried || width.as_ref().is_some_and(|width| *width != returned_type) {
            return;
        }
        width = Some(returned_type);
    }
    match (width, &ir.ret_type) {
        (Some(CType::Void), _) => {
            ir.ret_type = CType::Void;
            for block in &mut ir.blocks {
                if let Some(Stmt::Ret { value, .. }) = block.stmts.last_mut() {
                    *value = Expr::constant(0);
                }
            }
        }
        (Some(CType::Int { bytes, .. }), CType::Int { signed, .. }) => {
            ir.ret_type = CType::int(bytes, *signed);
        }
        (Some(CType::Int { .. }) | None, _) => {}
        (Some(given), _) => ir.ret_type = given,
    }
}

/// The call whose result `block`, ending in a return, returns in `register`:
/// the call just before the return, or the only statement anywhere that
/// sets the variable, which nothing but returns reads, so that the function
/// passes the result on as the callee gives it.
fn returning_call<'a>(
    ir: &'a vlk_ir::ir::FunctionIr,
    block: &'a vlk_ir::ir::Block,
    register: u16,
) -> Option<&'a Stmt> {
    if let [.., call @ Stmt::Call { .. }, Stmt::Ret { .. }] = block.stmts.as_slice() {
        return Some(call);
    }
    if register < vlk_ir::ir::VARIABLE_BASE {
        return None;
    }
    let stmts = || ir.blocks.iter().flat_map(|block| &block.stmts);
    let mut definitions =
        stmts().filter(|stmt| vlk_ir::ir::visit::statement_writes_register(stmt, register));
    let only = definitions.next()?;
    let read_elsewhere = stmts().any(|stmt| {
        !matches!(stmt, Stmt::Ret { .. })
            && vlk_ir::ir::visit::statement_reads(stmt).contains(&register)
    });
    (definitions.next().is_none() && !read_elsewhere && matches!(only, Stmt::Call { .. }))
        .then_some(only)
}

/// `None` for anything but an integer or nothing, and for a function already being
/// analysed further up, as mutual tail calls are.
pub(super) fn returned_type(program: &Program, addr: u64) -> Option<vlk_types::types::CType> {
    let image = &program.image;
    thread_local! {
        static UNDER_WAY: std::cell::RefCell<FxHashSet<u64>> = Default::default();
        /// How many times a function already under way was asked for.
        static CUT: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    }
    let function = image.functions.get(&addr)?;
    if let Some(known) = program
        .returned_types
        .lock()
        .expect("returned types lock")
        .get(&addr)
    {
        return known.clone();
    }
    if !UNDER_WAY.with(|under_way| under_way.borrow_mut().insert(addr)) {
        CUT.set(CUT.get() + 1);
        return None;
    }
    let cut = CUT.get();
    let analysis = analyze(program, function, None);
    UNDER_WAY.with(|under_way| under_way.borrow_mut().remove(&addr));
    let returned = match analysis.map(|analysis| analysis.ir.ret_type) {
        Ok(vlk_types::types::CType::Int { bytes, .. }) => {
            Some(vlk_types::types::CType::int(bytes, false))
        }
        Ok(vlk_types::types::CType::Void) => Some(vlk_types::types::CType::Void),
        _ => None,
    };
    // An answer made while a function under way was left out holds only
    // below that function, so it is not kept.
    if CUT.get() == cut {
        program
            .returned_types
            .lock()
            .expect("returned types lock")
            .insert(addr, returned.clone());
    }
    returned
}
