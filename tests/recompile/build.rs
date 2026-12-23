use super::*;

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
    FunctionIr {
        name: Some(name.to_owned()),
        params,
        ret_type,
        ..FunctionIr::single_block(Isa::X86_64, stmts)
    }
}

pub(super) fn call(
    convention: Convention,
    target: Option<u64>,
    args: Option<Vec<Expr>>,
    outputs: Vec<vlk::ir::CallOutput>,
    clobbers: Option<vlk::types::Registers>,
) -> Stmt {
    Stmt {
        at: None,
        kind: StmtKind::Call(Call {
            target,
            args,
            outputs,
            clobbers,
            ..Call::new(vlk::types::CallKind::Invoke, convention)
        }),
    }
}

pub(super) fn printed_candidate(ir: FunctionIr, inputs: Vec<Vec<u64>>) -> Candidate {
    let rendered = vlk::render::render_with_dependencies(&ir, &[], &Default::default(), &[]);
    let states = if rendered.segment_bases.is_empty() {
        Vec::new()
    } else {
        segment_states()
    };
    Candidate {
        marshalling: None,
        label: ir.name.clone().expect("a named synthetic function"),
        code: rendered.code,
        segment_bases: rendered.segment_bases,
        states,
        params: ir.params.iter().map(|param| param.ty.to_string()).collect(),
        inputs,
        void: ir.ret_type == CType::Void,
        member: 0,
        callees: BTreeMap::new(),
        ir,
    }
}
