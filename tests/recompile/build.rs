use super::*;
use vlk_arch::arch::RegisterIndex;

pub(super) fn byte_mask(bytes: u8) -> u64 {
    assert!((1..=8).contains(&bytes));
    u64::MAX >> (64 - u32::from(bytes) * 8)
}

pub(super) fn synthetic_ir(
    name: &str,
    params: Vec<Param>,
    ret_type: CType,
    stmts: Vec<Stmt>,
) -> FunctionIr {
    let mut ir = FunctionIr::single_block(Isa::X86_64, stmts);
    ir.name = Some(name.to_owned());
    ir.declaration.params = params;
    ir.declaration.ret_type = ret_type;
    ir
}

/// The stack slot `offset` bytes from the stack pointer on entry, on x86-64.
pub(super) fn slot(offset: i64) -> Expr {
    let sp = vlk::arch::stack_pointer(Isa::X86_64);
    Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset as u64))
}

pub(super) fn assign(index: RegisterIndex, width: u8, value: Expr) -> Stmt {
    Stmt::assign(vlk::ir::RegRef::new(index, width), value)
}

pub(super) fn call(
    convention: Convention,
    target: Option<u64>,
    args: Option<Vec<Expr>>,
    outputs: Vec<vlk::ir::CallOutput>,
    clobbers: Option<vlk::types::Registers>,
) -> Stmt {
    Stmt::from(Call {
        target,
        args,
        outputs,
        clobbers,
        ..Call::new(vlk::types::CallKind::Invoke, convention)
    })
}

/// What the whole pipeline prints of `original`, compared with `original` at the type
/// the printed function returns.
pub(super) fn optimized_candidate(original: FunctionIr, inputs: Vec<Vec<u64>>) -> Candidate {
    let mut candidate = printed_candidate(common::optimized(original.clone()), inputs);
    let printed = std::mem::replace(&mut candidate.ir, original);
    candidate.ir.declaration.ret_type = printed.declaration.ret_type;
    candidate
}

pub(super) fn printed_candidate(ir: FunctionIr, inputs: Vec<Vec<u64>>) -> Candidate {
    let rendered = vlk::render::render_with_dependencies(&ir, &[], &Default::default(), &[]);
    Candidate::new(ir, rendered, inputs)
}
