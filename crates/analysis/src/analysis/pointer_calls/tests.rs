use crate::analysis::word_calls::{Declared, stack_word};
use std::sync::Arc;
use vlk_base::target::Isa;
use vlk_ir::ir::{Call, Expr, FunctionIr, Stmt, StmtKind};
use vlk_loader::loader::Image;
use vlk_loader::loader::dwarf::FunctionTypes;
use vlk_program::program::Program;
use vlk_types::types::calls::{FunctionSource, TypeSource};
use vlk_types::types::{AbiIssue, CType, Convention};

/// `sub esp, 8`, then `p(a, b)` with both arguments stored:
/// `mov eax, [esp+0x14]; mov [esp+4], eax; mov eax, [esp+0x10];
/// mov [esp], eax; call [esp+0xc]`.
const STORED: &[u8] = &[
    0x83, 0xec, 8, 0x8b, 0x44, 0x24, 0x14, 0x89, 0x44, 0x24, 4, 0x8b, 0x44, 0x24, 0x10, 0x89, 4,
    0x24, 0xff, 0x54, 0x24, 0x0c,
];
/// `mov edx, [esp+0xc]; mov ecx, [esp+8]; call [esp+4]`.
const IN_REGISTERS: &[u8] = &[
    0x8b, 0x54, 0x24, 0x0c, 0x8b, 0x4c, 0x24, 8, 0xff, 0x54, 0x24, 4,
];
const SUB_8: &[u8] = &[0x83, 0xec, 8];
const ADD_8: &[u8] = &[0x83, 0xc4, 8];
const RET: &[u8] = &[0xc3];

/// The body made of `code` of a function under `convention` that takes a
/// pointer to `function` and then what that takes, with its calls placed.
fn placed(isa: Isa, convention: Convention, function: CType, code: Vec<u8>) -> Vec<Stmt> {
    let size = code.len() as u64;
    let program = Program::new(Image::from_code(isa, 0x1000, code));
    let mut ir = FunctionIr::single_block(isa, Vec::new());
    ir.declaration.convention = convention;
    *ir.code.blocks =
        crate::analysis::lifts::lift(&program, 0x1000, size, &Default::default()).expect("code");
    let CType::Function { params, ret, .. } = &function else {
        panic!("a function type");
    };
    let types = FunctionTypes {
        params: [CType::pointer_to(function.clone())]
            .into_iter()
            .chain(params.iter().cloned())
            .map(|ty| (None, Some(ty)))
            .collect(),
        locals: Vec::new(),
        locals_from_body: Vec::new(),
        registers: Vec::new(),
        param_function_results: Vec::new(),
        ret: Some(ret.as_ref().clone()),
        ret_aggregate_size: None,
        param_aggregate_sizes: Vec::new(),
        variadic: false,
        param_layouts: Vec::new(),
        ret_layout: Ok(None),
        abi: Err(AbiIssue::UnknownLayout),
        source: FunctionSource {
            function: TypeSource { unit: 0, die: 0 },
            parameters: Vec::new(),
            result: None,
        },
    };
    super::super::realigned::choose_alignment(&mut ir);
    let declared = Declared {
        types: Arc::new(types),
        unit: Arc::default(),
    };
    super::place_arguments(&mut ir, program.image(), Some(&declared));
    ir.code
        .blocks
        .into_iter()
        .flat_map(|block| block.stmts)
        .collect()
}

/// The call in `f(int (*p)(int, int), int a, int b)` made of `code`, and the
/// bytes the callee removes from the stack, where `p` is declared under
/// `named`.
fn call(named: Convention, code: &[&[u8]]) -> (Convention, Option<Vec<Expr>>, u64) {
    let int = || CType::Named("int".to_owned());
    let function = CType::Function {
        params: vec![int(), int()],
        ret: Box::new(int()),
        variadic: false,
        convention: named,
    };
    let stmts = placed(Isa::I386, Convention::Cdecl, function, code.concat());
    let at = stmts
        .iter()
        .position(|stmt| matches!(&stmt.kind, StmtKind::Call(_)))
        .expect("a call");
    let Some(Call {
        convention, args, ..
    }) = stmts[at].call()
    else {
        unreachable!();
    };
    // The callee's move has no address of its own.
    let removed = match &stmts[at + 1] {
        Stmt {
            at: None,
            kind: StmtKind::Assign { dest, value },
        } if dest.index == vlk_arch::arch::stack_pointer(Isa::I386) => {
            match vlk_ir::ir::visit::low_word(value) {
                Expr::Bin { rhs, .. } => match rhs.as_ref() {
                    Expr::Const(bytes, _) => *bytes,
                    other => panic!("{other:?}"),
                },
                other => panic!("{other:?}"),
            }
        }
        _ => 0,
    };
    (*convention, args.clone(), removed)
}

#[test]
fn arguments_are_placed_below_a_rounded_stack_pointer() {
    // push ebp; mov ebp, esp; and esp, -16; sub esp, 16; mov eax, [ebp+0x10];
    // mov [esp+4], eax; mov eax, [ebp+0xc]; mov [esp], eax; call [ebp+8];
    // leave; ret
    let code: &[u8] = &[
        0x55, 0x89, 0xe5, 0x83, 0xe4, 0xf0, 0x83, 0xec, 0x10, 0x8b, 0x45, 0x10, 0x89, 0x44, 0x24,
        4, 0x8b, 0x45, 0x0c, 0x89, 4, 0x24, 0xff, 0x55, 8, 0xc9, 0xc3,
    ];
    assert_eq!(call(Convention::Cdecl, &[code]).1, stored());
}

/// The two words at the stack pointer.
fn stored() -> Option<Vec<Expr>> {
    Some([0, 4].map(|offset| stack_word(Isa::I386, offset)).to_vec())
}

#[test]
fn a_named_convention_places_the_arguments_and_says_what_the_callee_removes() {
    let (convention, args, removed) = call(Convention::Stdcall, &[STORED, SUB_8, ADD_8, RET]);
    assert_eq!(convention, Convention::Stdcall);
    assert_eq!(args, stored());
    assert_eq!(removed, 8);
    let (convention, args, removed) = call(Convention::Fastcall, &[IN_REGISTERS, RET]);
    assert_eq!(convention, Convention::Fastcall);
    assert_eq!(args, Some(vec![Expr::reg(1, 32), Expr::reg(2, 32)]));
    assert_eq!(removed, 0);
}

/// The type alone does not tell cdecl from stdcall where the compiler names
/// neither, but the stack pointer has to be back at the return.
#[test]
fn an_unnamed_convention_is_the_one_that_balances_the_stack() {
    let (convention, args, removed) = call(Convention::Cdecl, &[STORED, ADD_8, RET]);
    assert_eq!(convention, Convention::Cdecl);
    assert_eq!(args, stored());
    assert_eq!(removed, 0);
    let (convention, args, removed) = call(Convention::Cdecl, &[STORED, SUB_8, ADD_8, RET]);
    assert_eq!(convention, Convention::Stdcall);
    assert_eq!(args, stored());
    assert_eq!(removed, 8);
}

/// Arguments the caller stores nowhere, or a stack that neither convention
/// balances, leave the call as it is.
#[test]
fn a_call_that_does_not_fit_its_declaration_keeps_unknown_arguments() {
    let (_, args, removed) = call(Convention::Cdecl, &[IN_REGISTERS, RET]);
    assert_eq!((args, removed), (None, 0));
    let (_, args, removed) = call(Convention::Cdecl, &[STORED, SUB_8, SUB_8, RET]);
    assert_eq!((args, removed), (None, 0));
}

/// `long long f(long long (*p)(int, long long), int a, long long b)` is
/// `mov ip, r1; push {r4, lr}; mov r1, r0; mov r0, ip; blx r1;
/// pop {r4, pc}`: the 64-bit argument passes on in r2 and r3, and the
/// result comes back in r0 and r1.
#[test]
fn a_64_bit_value_takes_two_registers_of_a_call_through_a_pointer() {
    let code = [
        0xe1a0_c001u32,
        0xe92d_4010,
        0xe1a0_1000,
        0xe1a0_000c,
        0xe12f_ff31,
        0xe8bd_8010,
    ];
    let function = CType::Function {
        params: vec![CType::Named("int".to_owned()), CType::I64],
        ret: Box::new(CType::I64),
        variadic: false,
        convention: Convention::Cdecl,
    };
    let stmts = placed(
        Isa::Arm32,
        Convention::Aapcs32,
        function,
        code.into_iter().flat_map(u32::to_le_bytes).collect(),
    );
    let (args, outputs) = stmts
        .iter()
        .find_map(|stmt| match &stmt.kind {
            StmtKind::Call(call) => {
                let Call { args, outputs, .. } = &**call;
                Some((args.clone(), outputs))
            }
            _ => None,
        })
        .expect("a call");
    let pair = crate::conventions::words::join(Expr::reg(2, 32), Expr::reg(3, 32));
    assert_eq!(args, Some(vec![Expr::reg(0, 32), pair]));
    assert_eq!(outputs.len(), 1);
    assert_eq!(outputs[0].dest.width, 64);
}

#[test]
fn a_method_of_a_library_interface_takes_what_its_header_declares() {
    let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .join("tests/fixtures/com_i686.dll");
    let program = Program::new(crate::lift::load(&path).unwrap());
    let function = program
        .image()
        .functions
        .values()
        .find(|function| function.name.as_deref() == Some("_com_release"))
        .unwrap();
    let types = vlk_loader::loader::dwarf::function_types(program.image(), function.addr).unwrap();
    let mut lifted = FunctionIr::single_block(program.image().isa, Vec::new());
    lifted.declaration.convention = crate::lift::convention_of(&program, function.addr);
    *lifted.code.blocks = crate::analysis::lifts::lift(
        &program,
        function.addr,
        function.size.unwrap(),
        &Default::default(),
    )
    .unwrap();
    let methods = |ir: &FunctionIr, types: &FunctionTypes| {
        let mut ir = ir.clone();
        let declared = Declared {
            types: Arc::new(types.clone()),
            unit: vlk_loader::loader::dwarf::unit_types(program.image(), types),
        };
        super::place_arguments(&mut ir, program.image(), Some(&declared));
        ir.code.blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .filter(|stmt| {
                matches!(stmt.call(), Some(Call { convention: Convention::Stdcall, args: Some(args), .. })
                    if args.len() == 1)
            })
            .count()
    };
    assert_eq!(methods(&lifted, &types), 1);
    // After a branch too.
    let mut branching = lifted.clone();
    let skipped = Stmt::brif(
        vlk_ir::ir::Cond::Eq,
        Expr::reg(1, 32),
        Expr::number(0),
        function.addr,
    );
    branching.code.blocks.insert(
        0,
        vlk_ir::ir::Block {
            start: 0,
            stmts: vec![skipped],
        },
    );
    assert_eq!(methods(&branching, &types), 1);
    for ty in [CType::pointer_to(CType::Void), CType::U32] {
        let mut other = FunctionTypes::clone(&types);
        other.params[0].1 = Some(ty);
        // The parameter is listed there too.
        other.locals.clear();
        assert_eq!(methods(&lifted, &other), 0);
    }
}
