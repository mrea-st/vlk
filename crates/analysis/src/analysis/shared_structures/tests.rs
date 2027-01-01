use super::{Sharing, Summary};
use crate::testing::compile_and_run;
use vlk_arch::arch::RegisterIndex;
use vlk_base::target::Isa;
use vlk_ir::ir::{
    BinOp, Call, CallOutput, Cond, Expr, FunctionIr, RegRef, Stmt, StmtKind, VARIABLE_BASE,
};
use vlk_prototypes::prototypes;
use vlk_types::types::{CType, CallKind, Convention, Param};

pub(super) fn recover(ir: &mut FunctionIr) {
    super::super::structures::recover(ir, &|_| false);
}

/// Shares the layouts of whole pointer values whose register has a single definition
/// along the pointer flow between the functions. Nodes whose evidence conflicts stay
/// apart, each keeping its own layout.
fn share(functions: &mut [&mut FunctionIr], data_ranges: &[(u64, u64)]) {
    share_returning(functions, data_ranges, false);
}

fn share_returning(
    functions: &mut [&mut FunctionIr],
    data_ranges: &[(u64, u64)],
    returns_any: bool,
) {
    let summaries: Vec<Summary> = functions
        .iter()
        .map(|ir| Summary::of(ir, data_ranges, &[], returns_any, &|_| Vec::new()))
        .collect();
    let sharing = Sharing::of(&summaries.iter().collect::<Vec<_>>());
    for ir in functions.iter_mut() {
        sharing.apply(ir);
    }
}

pub(super) fn put(register: RegisterIndex, offset: u64, width: u8) -> Stmt {
    Stmt::store(
        Expr::bin(BinOp::Add, Expr::reg(register, 64), Expr::number(offset)),
        Expr::number(offset + 1),
        width,
    )
}

pub(super) fn function(addr: u64, fields: &[(u64, u8)]) -> FunctionIr {
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        fields
            .iter()
            .map(|(offset, width)| put(7, *offset, *width))
            .collect(),
    );
    ir.addr = addr;
    ir.name = Some(format!("f{addr}"));
    ir.declaration.ret_type = CType::Void;
    ir.declaration
        .params
        .push(Param::new(7, "a0", CType::pointer_to(CType::U32)));
    recover(&mut ir);
    ir
}

pub(super) fn call(target: u64, arg: Expr) -> Stmt {
    Stmt::from(Call {
        floats_named: true,
        ..Call::to(target, Convention::SysV).with_args(vec![arg])
    })
}

fn render(ir: &FunctionIr) -> String {
    vlk_render::render::render(ir, &[], &Default::default(), &[])
}

fn unit(ir: &FunctionIr) -> vlk_render::render::Unit {
    let symbols = vlk_render::render::Symbols::default();
    let symbols = vlk_render::render::FunctionSymbols::new(&symbols);
    vlk_render::render::render_with_symbols(ir, &[], &symbols, &[], None).unwrap()
}

#[test]
fn direct_recursive_calls_union_partial_fields_and_keep_padding() {
    let mut first = function(1, &[(0, 4), (8, 4)]);
    let mut middle = function(2, &[(16, 8)]);
    let mut last = function(3, &[(24, 4), (32, 8)]);
    first.code.blocks[0].stmts.push(call(2, Expr::reg(7, 64)));
    middle.code.blocks[0].stmts.push(call(3, Expr::reg(7, 64)));
    last.code.blocks[0].stmts.push(call(1, Expr::reg(7, 64)));
    share(&mut [&mut last, &mut middle, &mut first], &[]);
    for ir in [&first, &middle, &last] {
        let code = render(ir);
        assert!(
            code.contains(&format!("struct {} *a0", ir.types.structures[0].name)),
            "{code}"
        );
        assert_eq!(
            code.matches(&format!("struct {} {{", ir.types.structures[0].name))
                .count(),
            1,
            "{code}"
        );
        assert!(code.contains("gap_0xc[0x4]"), "{code}");
        assert!(code.contains("int64_t f_20;"), "{code}");
    }
    assert_eq!(first.types.structures[0].fields.len(), 5);
}

#[test]
fn conflicting_widths_overlaps_and_array_strides_stay_separate() {
    for (fields, size) in [
        (vec![(0, 8), (16, 4)], None),
        (vec![(2, 2), (16, 4)], None),
        (vec![(0, 4), (16, 4)], Some(24)),
    ] {
        let mut first = function(1, &[(0, 4), (8, 4)]);
        let mut second = function(2, &fields);
        second.types.structures[0].size = size;
        first.code.blocks[0].stmts.push(call(2, Expr::reg(7, 64)));
        let before = (
            first.types.structures.clone(),
            second.types.structures.clone(),
        );
        share(&mut [&mut first, &mut second], &[]);
        assert_ne!(
            first.declaration.params[0].ty,
            second.declaration.params[0].ty
        );
        for (after, before) in [
            (&first.types.structures, &before.0),
            (&second.types.structures, &before.1),
        ] {
            assert_eq!(after[0].fields, before[0].fields);
            assert_eq!(after[0].size, before[0].size);
        }
    }
}

#[test]
fn a_byte_only_tested_for_bits_does_not_tell_how_wide_its_field_is() {
    let at = |offset| Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::number(offset));
    let byte = || Expr::load(at(9), 1);
    let bits = |value| Expr::bin(BinOp::And, value, Expr::number(0x40));
    let variable = |at| RegRef::new(VARIABLE_BASE + at, 64);
    let read = |at| Expr::reg(VARIABLE_BASE + at, 64);
    let equal = |value, to| {
        let (one, zero) = (Expr::number(1), Expr::number(0));
        let value = Expr::select(Cond::Eq, 64, value, Expr::number(to), one, zero);
        Stmt::assign(variable(1), value)
    };
    let two = Expr::bin(BinOp::Or, bits(byte()), bits(Expr::load(at(11), 1)));
    let tested = [
        vec![equal(bits(byte()), 0)],
        vec![equal(two, 0)],
        vec![Stmt::assign(variable(0), byte()), equal(bits(read(0)), 0)],
        vec![Stmt::assign(variable(0), bits(byte())), equal(read(0), 0)],
        vec![Stmt::brif(Cond::Ne, bits(byte()), Expr::number(0), 0)],
    ];
    let told = [
        vec![equal(byte(), 0)],
        vec![equal(bits(byte()), 0x40)],
        vec![equal(bits(byte()), 0), put(7, 9, 1)],
        vec![equal(bits(byte()), 0), call(9, byte())],
        vec![
            Stmt::assign(variable(0), byte()),
            equal(bits(read(0)), 0),
            Stmt::store(at(32), read(0), 1),
        ],
    ];
    let cases =
        (tested.iter().map(|stmts| (stmts, true))).chain(told.iter().map(|stmts| (stmts, false)));
    for (stmts, joined) in cases {
        for (narrow_calls, more) in [(false, false), (false, true), (true, false), (true, true)] {
            let mut wide = function(1, &[(8, 4), (16, 8)]);
            let mut narrow = function(2, &[]);
            if more {
                narrow.code.blocks[0].stmts.push(put(7, 16, 8));
            }
            narrow.code.blocks[0].stmts.extend(stmts.iter().cloned());
            recover(&mut narrow);
            let (caller, target) = if narrow_calls {
                (&mut narrow, 1)
            } else {
                (&mut wide, 2)
            };
            let pass = call(target, Expr::reg(7, 64));
            caller.code.blocks[0].stmts.insert(0, pass);
            let before = wide.types.structures[0].fields.clone();
            share(&mut [&mut wide, &mut narrow], &[]);
            let types = [&wide, &narrow].map(|ir| &ir.declaration.params[0].ty);
            assert_eq!(
                types[0] == types[1],
                joined,
                "{stmts:?} {narrow_calls} {more}"
            );
            assert_eq!(wide.types.structures[0].fields, before);
        }
    }
}

#[test]
fn a_conflicting_single_field_prevents_the_whole_merge() {
    let mut first = function(1, &[(0, 8), (8, 4)]);
    let mut second = function(2, &[(4, 4)]);
    first.code.blocks[0].stmts.push(call(2, Expr::reg(7, 64)));
    let before = first.types.structures[0].fields.clone();
    share(&mut [&mut first, &mut second], &[]);
    assert_eq!(first.types.structures[0].fields, before);
    assert!(second.types.structures.is_empty());
    assert_eq!(
        second.declaration.params[0].ty,
        CType::pointer_to(CType::U32)
    );
}

#[test]
fn unknown_indirect_calls_and_offset_arguments_do_not_connect_types() {
    for indirect in [true, false] {
        let mut first = function(1, &[(0, 4), (8, 4)]);
        let mut second = function(2, &[(16, 8), (24, 4)]);
        let mut stmt = call(
            2,
            if indirect {
                Expr::reg(7, 64)
            } else {
                Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::number(8))
            },
        );
        if let Some(Call {
            target, through, ..
        }) = stmt.call_mut()
            && indirect
        {
            *target = None;
            *through = Some(Expr::reg(3, 64));
        }
        first.code.blocks[0].stmts.push(stmt);
        share(&mut [&mut first, &mut second], &[]);
        assert_ne!(
            first.declaration.params[0].ty,
            second.declaration.params[0].ty
        );
        assert_eq!(first.types.structures[0].fields.len(), 2);
    }
}

#[test]
fn a_function_declared_to_return_any_pointer_takes_no_type_from_its_callers() {
    for returns_any in [true, false] {
        let mut first = function(1, &[(0, 4), (8, 4)]);
        first.declaration.ret_type = CType::pointer_to(CType::Void);
        first.code.blocks[0].stmts.push(Stmt::ret(Expr::reg(7, 64)));
        let mut second = function(2, &[]);
        let mut stmt = call(1, Expr::reg(7, 64));
        if let Some(Call { outputs, .. }) = stmt.call_mut() {
            outputs.push(CallOutput {
                register: 0,
                dest: RegRef::new(VARIABLE_BASE, 64),
            });
        }
        second.code.blocks[0].stmts.extend([
            stmt,
            put(VARIABLE_BASE, 16, 8),
            put(VARIABLE_BASE, 24, 4),
        ]);
        recover(&mut second);
        share_returning(&mut [&mut first, &mut second], &[], returns_any);
        let void = prototypes::void_pointer(&first.declaration.ret_type);
        assert_eq!(void, returns_any, "{}", first.declaration.ret_type);
    }
}

#[test]
fn returned_pointers_and_same_global_connect_types() {
    for global in [true, false] {
        let mut first = function(1, &[(0, 4), (8, 4)]);
        let mut second = function(2, &[]);
        let variable = VARIABLE_BASE;
        second.code.blocks[0]
            .stmts
            .extend([put(variable, 16, 8), put(variable, 24, 4)]);
        if global {
            first.code.blocks[0]
                .stmts
                .push(Stmt::store(Expr::number(0x1000), Expr::reg(7, 64), 8));
            second.code.blocks[0].stmts.insert(
                0,
                Stmt::assign(
                    RegRef::new(variable, 64),
                    Expr::load(Expr::number(0x1000), 8),
                ),
            );
        } else {
            first.declaration.ret_type = first.declaration.params[0].ty.clone();
            first.code.blocks[0].stmts.push(Stmt::ret(Expr::reg(7, 64)));
            let mut stmt = call(1, Expr::reg(7, 64));
            if let Some(Call { outputs, .. }) = stmt.call_mut() {
                outputs.push(CallOutput {
                    register: 0,
                    dest: RegRef::new(variable, 64),
                });
            }
            second.code.blocks[0].stmts.insert(0, stmt);
        }
        recover(&mut second);
        share(&mut [&mut first, &mut second], &[(0x1000, 8)]);
        assert_eq!(
            first.types.structures[0].name,
            second.types.structures[0].name
        );
        let code = render(&second);
        assert!(code.contains("int64_t f_10;"), "{code}");
        assert!(code.contains("int32_t f_0;"), "{code}");
    }
}

#[test]
fn same_static_address_connects_but_null_does_not() {
    for address in [0, 0x1000] {
        let mut first = function(1, &[(0, 4), (8, 4)]);
        let mut second = function(2, &[(16, 8), (24, 4)]);
        let mut caller = function(3, &[]);
        caller.code.blocks[0].stmts.extend([
            call(1, Expr::number(address)),
            call(2, Expr::number(address)),
        ]);
        share(&mut [&mut first, &mut second, &mut caller], &[(0x1000, 32)]);
        assert_eq!(
            first.declaration.params[0].ty == second.declaration.params[0].ty,
            address != 0
        );
    }
}

#[test]
fn pointer_tail_returns_reach_the_callers_layout() {
    let mut first = function(1, &[(0, 4), (8, 4)]);
    first.declaration.ret_type = first.declaration.params[0].ty.clone();
    first.code.blocks[0].stmts.push(Stmt::ret(Expr::reg(7, 64)));
    let mut wrapper = function(2, &[]);
    wrapper.declaration.ret_type = CType::pointer_to(CType::Void);
    let mut tail = call(1, Expr::reg(7, 64));
    if let Some(Call { kind, .. }) = tail.call_mut() {
        *kind = CallKind::Tail;
    }
    wrapper.code.blocks[0].stmts.push(tail);
    let mut caller = function(3, &[]);
    let variable = VARIABLE_BASE;
    let mut invoke = call(2, Expr::reg(7, 64));
    if let Some(Call { outputs, .. }) = invoke.call_mut() {
        outputs.push(CallOutput {
            register: 0,
            dest: RegRef::new(variable, 64),
        });
    }
    caller.code.blocks[0]
        .stmts
        .extend([invoke, put(variable, 16, 8), put(variable, 24, 4)]);
    recover(&mut caller);
    share(&mut [&mut first, &mut wrapper, &mut caller], &[]);
    assert_eq!(
        first.types.structures[0].name,
        caller.types.structures[0].name
    );
    assert_eq!(wrapper.declaration.ret_type, first.declaration.ret_type);
    assert!(render(&wrapper).contains(&format!("struct {} *f2", wrapper.types.structures[0].name)));
}

#[test]
fn redefined_parameters_do_not_connect_other_functions() {
    let mut first = function(1, &[(0, 4), (8, 4)]);
    let mut second = function(2, &[(16, 8), (24, 4)]);
    first.code.blocks[0].stmts.extend([
        Stmt::assign(RegRef::new(7, 64), Expr::number(0)),
        call(2, Expr::reg(7, 64)),
    ]);
    share(&mut [&mut first, &mut second], &[]);
    assert_ne!(
        first.declaration.params[0].ty,
        second.declaration.params[0].ty
    );
}

/// Null passed in a register that holds a parameter elsewhere tells nothing of what the
/// callee takes; where the register may still hold the parameter, the call passes that.
#[test]
fn null_connects_a_parameter_only_where_it_meets_the_pointer() {
    for (meets, reset) in [(false, true), (true, true), (true, false)] {
        let mut first = function(1, &[(0, 4), (8, 4)]);
        let mut second = function(2, &[(16, 8), (24, 4)]);
        let block = |start, stmts| vlk_ir::ir::Block { start, stmts };
        let past = if meets { 0x30 } else { 0x20 };
        first.code.blocks[0].stmts.push(Stmt::brif(
            Cond::Ne,
            Expr::reg(6, 64),
            Expr::number(0),
            past,
        ));
        let null = reset.then(|| Stmt::assign(RegRef::new(7, 64), Expr::number(0)));
        first.code.blocks.extend([
            block(0x20, null.into_iter().collect()),
            block(
                0x30,
                vec![call(2, Expr::reg(7, 64)), Stmt::ret(Expr::number(0))],
            ),
        ]);
        share(&mut [&mut first, &mut second], &[]);
        assert_eq!(
            first.declaration.params[0].ty == second.declaration.params[0].ty,
            meets,
            "{meets} {reset}"
        );
    }
}

#[test]
fn two_single_field_functions_recover_their_combined_structure() {
    let mut first = function(1, &[(0, 4)]);
    let mut second = function(2, &[(8, 8)]);
    first.code.blocks[0].stmts.push(call(2, Expr::reg(7, 64)));
    share(&mut [&mut first, &mut second], &[]);
    for ir in [&first, &second] {
        let code = render(ir);
        assert!(
            code.contains(&format!("struct {} *a0", ir.types.structures[0].name)),
            "{code}"
        );
        assert!(code.contains("int32_t f_0;"), "{code}");
        assert!(code.contains("int64_t f_8;"), "{code}");
    }
}

#[test]
fn repeated_computed_pointer_arguments_share_the_pointed_to_type() {
    let mut first = function(1, &[(0, 4), (8, 4)]);
    let mut second = function(2, &[(16, 8), (24, 4)]);
    let mut caller = function(3, &[]);
    let address = Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::number(16));
    caller.code.blocks[0]
        .stmts
        .extend([call(1, address.clone()), call(2, address)]);
    share(&mut [&mut first, &mut second, &mut caller], &[]);
    assert_eq!(
        first.declaration.params[0].ty,
        second.declaration.params[0].ty
    );
    assert_eq!(first.types.structures[0].fields.len(), 4);
    // The original pointer can still denote a different layout.
    assert_eq!(
        caller.declaration.params[0].ty,
        CType::pointer_to(CType::U32)
    );
}

#[test]
fn declared_named_pointer_targets_are_preserved() {
    let mut first = function(1, &[(0, 4), (8, 4)]);
    let mut second = function(2, &[(16, 8), (24, 4)]);
    second.declaration.params[0].ty = CType::pointer_to(CType::Named("union choice".into()));
    first.code.blocks[0].stmts.push(call(2, Expr::reg(7, 64)));
    let (fields, before) = (first.types.structures[0].fields.clone(), render(&second));
    share(&mut [&mut first, &mut second], &[]);
    assert_eq!(first.types.structures[0].fields, fields);
    assert_eq!(render(&second), before);
}

#[test]
fn an_unshared_scalar_pointer_keeps_its_type() {
    let mut ir = function(1, &[]);
    ir.code.blocks[0]
        .stmts
        .extend([put(7, 0, 4), put(7, 8, 4), Stmt::ret(Expr::reg(7, 64))]);
    ir.declaration.ret_type = ir.declaration.params[0].ty.clone();
    let before = render(&ir);
    share(&mut [&mut ir], &[]);
    assert_eq!(render(&ir), before);
}

fn indexed_function(addr: u64, fields: &[(u64, u8)], scale: u64) -> FunctionIr {
    let mut ir = function(addr, &[]);
    ir.declaration.params.push(Param::new(6, "i", CType::I64));
    for (offset, width) in fields {
        let mut stmt = put(7, *offset, *width);
        if let StmtKind::Store { addr, .. } = &mut stmt.kind {
            *addr = Expr::bin(
                BinOp::Add,
                addr.clone(),
                Expr::bin(BinOp::Mul, Expr::reg(6, 64), Expr::number(scale)),
            );
        }
        ir.code.blocks[0].stmts.push(stmt);
    }
    recover(&mut ir);
    ir
}

#[test]
fn a_single_indexed_field_uses_the_connected_functions_stride() {
    let mut first = indexed_function(1, &[(0, 4), (8, 4)], 16);
    let mut second = indexed_function(2, &[(12, 4)], 16);
    assert!(second.types.structures.is_empty());
    first.code.blocks[0].stmts.push(call(2, Expr::reg(7, 64)));
    share(&mut [&mut first, &mut second], &[]);
    assert_eq!(
        first.declaration.params[0].ty,
        second.declaration.params[0].ty
    );
    assert_eq!(second.types.structures[0].size, Some(16));
    assert_eq!(second.types.structures[0].fields.len(), 3);
    let code = render(&second);
    assert!(code.contains("a0[i].f_c = 13;"), "{code}");
}

#[test]
fn partial_indexed_accesses_refuse_conflicting_scales_widths_and_alignment() {
    for (scale, offset, width) in [(12, 12, 4), (16, 0, 8), (16, 2, 4), (16, 14, 4)] {
        let mut first = indexed_function(1, &[(0, 4), (8, 4)], 16);
        let mut second = indexed_function(2, &[(offset, width)], scale);
        first.code.blocks[0].stmts.push(call(2, Expr::reg(7, 64)));
        let (fields, before) = (first.types.structures[0].fields.clone(), render(&second));
        share(&mut [&mut first, &mut second], &[]);
        assert_eq!(first.types.structures[0].fields, fields);
        assert_eq!(render(&second), before);
    }
}

#[test]
fn shared_array_fields_compile_and_match_byte_stores_on_many_elements() {
    let mut first = indexed_function(1, &[(0, 4), (8, 4)], 16);
    let mut second = indexed_function(2, &[(12, 4)], 16);
    first.code.blocks[0].stmts.push(call(2, Expr::reg(7, 64)));
    share(&mut [&mut first, &mut second], &[]);
    first.code.blocks[0].stmts.pop();
    let mut source =
        String::from("#include <stdint.h>\n#include <stddef.h>\n#include <string.h>\n");
    source.push_str(&vlk_render::render::join(&[unit(&first), unit(&second)]));
    assert_eq!(
        source
            .matches(&format!("struct {} {{", first.types.structures[0].name))
            .count(),
        1
    );
    source.push_str("\n_Static_assert(sizeof(struct S1_7) == 16, \"stride\");\n_Static_assert(offsetof(struct S1_7, f_c) == 12, \"offset\");\nint main(void) {\nstruct S1_7 values[257]; uint8_t expected[sizeof(values)];\nfor (unsigned seed=0; seed<256; seed++) {\nmemset(values, seed, sizeof(values)); memset(expected, seed, sizeof(expected));\nfor (int i=256; i>=0; i--) {\nf1(values, i); f2(values, i);\nuint32_t a=1,b=9,c=13; memcpy(expected+i*16,&a,4); memcpy(expected+i*16+8,&b,4); memcpy(expected+i*16+12,&c,4);\nif (memcmp(values, expected, sizeof(values))) return 1;\n}} return 0; }\n");
    let source = source.replace(
        "struct S1_7",
        &format!("struct {}", first.types.structures[0].name),
    );
    compile_and_run("shared-arrays", &source);
}

#[test]
fn two_single_indexed_fields_establish_a_shared_array() {
    for scale in [8, 24, 65536] {
        let mut first = indexed_function(1, &[(0, 4)], scale);
        let mut second = indexed_function(2, &[(4, 4)], scale);
        first.code.blocks[0].stmts.push(call(2, Expr::reg(7, 64)));
        assert!(first.types.structures.is_empty() && second.types.structures.is_empty());
        share(&mut [&mut first, &mut second], &[]);
        assert_eq!(
            first.declaration.params[0].ty,
            second.declaration.params[0].ty
        );
        assert_eq!(first.types.structures[0].size, Some(scale));
        assert!(render(&second).contains("a0[i].f_4"));
    }
}

#[test]
fn a_stride_a_multiple_of_the_connected_element_indexes_whole_elements() {
    // `a0[i * factor]` of the connected function's `size`-byte elements.
    for (size, factor) in [(8, 1), (16, 2), (24, 3), (65536, 17)] {
        let mut first = indexed_function(1, &[(0, 4), (4, 4)], size);
        let mut second = indexed_function(2, &[(size - 4, 4)], size * factor);
        first.code.blocks[0].stmts.push(call(2, Expr::reg(7, 64)));
        share(&mut [&mut first, &mut second], &[]);
        let layout = &second.types.structures[0];
        assert_eq!(layout.size, Some(size), "{size} {factor}");
        assert_eq!(
            layout.fields.last().map(|(offset, _)| *offset),
            Some(size - 4),
            "{size} {factor}"
        );
    }
}

#[test]
fn partial_array_layouts_follow_x86_64_and_aarch64_argument_registers() {
    use rustc_hash::FxHashMap;

    for (isa, convention) in [
        (Isa::X86_64, Convention::SysV),
        (Isa::X86_64, Convention::Win64),
        (Isa::AArch64, Convention::Aapcs64),
    ] {
        let mut first = indexed_function(1, &[(0, 4), (8, 4)], 16);
        let mut second = indexed_function(2, &[(12, 4)], 16);
        first.code.blocks[0].stmts.push(call(2, Expr::reg(7, 64)));
        let renamed = FxHashMap::from_iter([
            (7, convention.arguments()[0]),
            (6, convention.arguments()[1]),
        ]);
        for ir in [&mut first, &mut second] {
            ir.isa = isa;
            for param in &mut ir.declaration.params {
                param.index = renamed[&param.index];
            }
            for stmt in ir.code.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
                for value in stmt.operands_mut() {
                    vlk_ir::ir::visit::rename_registers(value, &renamed);
                }
                if let Some(Call {
                    convention: current,
                    ..
                }) = stmt.call_mut()
                {
                    *current = convention;
                }
            }
        }
        let before = format!("{:?}", second.code.blocks);
        share(&mut [&mut first, &mut second], &[]);
        assert_eq!(
            first.declaration.params[0].ty,
            second.declaration.params[0].ty
        );
        assert!(render(&second).contains("a0[i].f_c"));
        assert_eq!(format!("{:?}", second.code.blocks), before);
    }
}

#[test]
fn equal_layouts_that_no_pointer_connects_are_declared_apart() {
    let mut ir = function(1, &[(0, 4), (8, 4)]);
    ir.declaration
        .params
        .push(Param::new(6, "a1", CType::pointer_to(CType::U32)));
    ir.code.blocks[0].stmts.extend([put(6, 0, 4), put(6, 8, 4)]);
    recover(&mut ir);
    share(&mut [&mut ir], &[]);
    let code = render(&ir);
    assert_eq!(ir.types.structures.len(), 2, "{code}");
    for tag in ["S_1_a0", "S_1_a1"] {
        let declared = code.matches(&format!("struct {tag} {{")).count();
        assert_eq!(declared, 1, "{code}");
    }
    assert!(code.contains("a0->f_8 = 9;"), "{code}");
    assert!(code.contains("a1->f_8 = 9;"), "{code}");
}

#[test]
fn structures_that_no_pointer_connects_have_tags_of_their_own() {
    let reader = |addr, width| {
        let mut ir = function(addr, &[(8, 8)]);
        let pointer = RegRef::new(VARIABLE_BASE, 64);
        ir.code.blocks[0].stmts.extend([
            Stmt::assign(pointer, Expr::load(Expr::reg(7, 64), 8)),
            Stmt::ret(Expr::load(Expr::reg(VARIABLE_BASE, 64), width)),
        ]);
        ir.declaration.ret_type = CType::U64;
        recover(&mut ir);
        ir
    };
    let (mut bytes, mut words, mut others) = (reader(1, 1), reader(2, 4), reader(3, 1));
    share(&mut [&mut bytes, &mut words, &mut others], &[]);
    let [bytes, words, others] = [bytes, words, others].map(|ir| ir.types.structures[0].clone());
    assert_eq!(bytes.fields, others.fields);
    assert_eq!(
        [bytes.name, words.name, others.name],
        ["S_1_a0", "S_2_a0", "S_3_a0"]
    );
}

#[test]
fn a_field_shown_to_hold_a_pointer_is_declared_as_one_known_to() {
    let bytes = CType::pointer_to(CType::int(1, false));
    let reader = |addr, field: &CType| {
        let mut ir = function(addr, &[(8, 8)]);
        let pointer = RegRef::new(VARIABLE_BASE, 64);
        ir.code.blocks[0].stmts.extend([
            Stmt::assign(pointer, Expr::load(Expr::reg(7, 64), 8)),
            Stmt::ret(Expr::load(Expr::reg(VARIABLE_BASE, 64), 1)),
        ]);
        ir.declaration.ret_type = CType::U64;
        recover(&mut ir);
        ir.types.structures[0].fields[0].1 = field.clone();
        ir
    };
    let (mut known, mut shown) = (reader(1, &bytes), reader(2, &CType::U64));
    share(&mut [&mut known, &mut shown], &[]);
    let [known, shown] = [known, shown].map(|ir| ir.types.structures[0].clone());
    assert_eq!(shown.fields[0].1, bytes);
    assert_eq!(known.fields, shown.fields);
}

#[test]
fn adding_fields_keeps_the_tag() {
    let mut first = function(1, &[(0, 4), (8, 4)]);
    let mut middle = function(2, &[(16, 4)]);
    let mut last = function(3, &[(24, 4)]);
    first.code.blocks[0].stmts.push(call(2, Expr::reg(7, 64)));
    middle.code.blocks[0].stmts.push(call(3, Expr::reg(7, 64)));
    let mut partial = first.clone();
    let mut adjacent = middle.clone();
    share(&mut [&mut partial, &mut adjacent], &[]);
    share(&mut [&mut first, &mut middle, &mut last], &[]);
    assert_eq!(partial.types.structures[0].name, "S_1_a0");
    assert_eq!(
        partial.types.structures[0].name,
        first.types.structures[0].name
    );
    assert_eq!(
        first.types.structures[0].name,
        last.types.structures[0].name
    );
    let code = render(&last);
    assert!(code.contains("f3(struct S_1_a0 *a0)"), "{code}");
}

#[test]
fn tags_do_not_depend_on_the_order_and_give_way_to_declared_ones() {
    let mut first = function(1, &[(0, 4), (8, 4)]);
    let mut second = function(2, &[(0, 8), (8, 8)]);
    let mut reversed_first = first.clone();
    let mut reversed_second = second.clone();
    share(&mut [&mut first, &mut second], &[]);
    share(&mut [&mut reversed_second, &mut reversed_first], &[]);
    assert_eq!(first.types.structures[0].name, "S_1_a0");
    assert_eq!(second.types.structures[0].name, "S_2_a0");
    assert_eq!(render(&first), render(&reversed_first));
    assert_eq!(render(&second), render(&reversed_second));
    for name in ["struct S_3_a0", "union S_3_a0"] {
        let mut declared = function(3, &[(0, 4), (8, 4)]);
        declared
            .types
            .definitions
            .push(vlk_types::types::Definition {
                name: name.into(),
                members: vec!["int value;".into()],
                fields: vec!["value".into()],
                contains: Vec::new(),
                size: 4,
                alignment: None,
                compatible_with: Vec::new(),
            });
        share(&mut [&mut declared], &[]);
        assert_eq!(declared.types.structures[0].name, "S_3_a0_2");
    }
}

#[test]
fn a_parameter_names_a_structure_before_a_result_and_that_before_a_variable() {
    let pointer = |ir: &mut FunctionIr, from: Expr| {
        let held = RegRef::new(VARIABLE_BASE, 64);
        ir.code.blocks[0].stmts.extend([
            Stmt::assign(held, from),
            put(VARIABLE_BASE, 0, 4),
            put(VARIABLE_BASE, 8, 4),
        ]);
    };
    let through = |addr, stmts: Vec<Stmt>| {
        let mut ir = FunctionIr::single_block(Isa::X86_64, stmts);
        ir.addr = addr;
        ir.declaration.ret_type = CType::Void;
        ir
    };
    let global = || Expr::load(Expr::address(0x5000), 8);
    let mut variable = through(1, Vec::new());
    pointer(&mut variable, global());
    recover(&mut variable);
    let mut returning = through(2, vec![Stmt::ret(global())]);
    returning.declaration.ret_type = CType::pointer_to(CType::Void);
    let mut taking = function(3, &[(0, 4), (8, 4)]);
    let mut passing = through(4, vec![call(3, global())]);
    let ranges = [(0x5000, 0x100)];

    let mut alone = variable.clone();
    share(&mut [&mut alone], &ranges);
    assert_eq!(alone.types.structures[0].name, "S_1_s1");
    let mut read = variable.clone();
    share(&mut [&mut read, &mut returning], &ranges);
    assert_eq!(read.types.structures[0].name, "S_2_r");
    assert_eq!(
        returning.declaration.ret_type.pointee_struct(),
        Some("S_2_r")
    );
    share(
        &mut [&mut variable, &mut returning, &mut taking, &mut passing],
        &ranges,
    );
    assert_eq!(variable.types.structures[0].name, "S_3_a0");
    assert_eq!(taking.types.structures[0].name, "S_3_a0");
}

#[test]
fn repeated_field_loads_merge_only_observed_compatible_fields() {
    for conflicting in [false, true] {
        let base = 7;
        let first = VARIABLE_BASE;
        let second = VARIABLE_BASE + 1;
        let mut ir = function(1, &[]);
        for (register, offset, width) in
            [(first, 0, 8), (second, if conflicting { 4 } else { 16 }, 4)]
        {
            ir.code.blocks[0].stmts.push(Stmt::assign(
                RegRef::new(register, 64),
                Expr::load(
                    Expr::bin(BinOp::Add, Expr::reg(base, 64), Expr::number(8)),
                    8,
                ),
            ));
            ir.code.blocks[0].stmts.push(put(register, offset, width));
            ir.types.pointer_values.push(register);
        }
        let before = format!("{:?}", ir.code.blocks);
        share(&mut [&mut ir], &[]);
        let code = render(&ir);
        assert_eq!(format!("{:?}", ir.code.blocks), before);
        if conflicting {
            assert!(ir.types.structures.is_empty(), "{code}");
        } else {
            assert_eq!(
                ir.types.structures[0].fields,
                vec![(0, CType::U64), (16, CType::U32)]
            );
            assert!(code.contains("->f_0 = 1;"), "{code}");
            assert!(code.contains("->f_10 = 17;"), "{code}");
            assert!(!code.contains("f_8;"), "{code}");
        }
    }
}

/// A field two of whose pointers conflict holds pointers to anything: the others are not of
/// one type for being kept there.
#[test]
fn a_field_that_conflicting_pointers_are_kept_in_joins_none_of_them() {
    let structures = |fields: &[(u64, u8)]| {
        let mut ir = function(1, &[]);
        let held = Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::number(8));
        for (register, (offset, width)) in (VARIABLE_BASE..).zip(fields) {
            let load = Stmt::assign(RegRef::new(register, 64), Expr::load(held.clone(), 8));
            let stmts = &mut ir.code.blocks[0].stmts;
            stmts.extend([load, put(register, *offset, *width)]);
            ir.types.pointer_values.push(register);
        }
        share(&mut [&mut ir], &[]);
        let fields = ir
            .types
            .structures
            .first()
            .map(|shared| shared.fields.len());
        fields.unwrap_or(0)
    };
    assert_eq!(structures(&[(0, 8), (16, 4), (24, 4)]), 3);
    assert_eq!(structures(&[(0, 8), (16, 4), (4, 4)]), 0);
    assert_eq!(structures(&[(4, 4), (16, 4), (0, 8)]), 0);
}

/// Each function puts its parameter where a call tells it to, as a write barrier has it: what
/// is put there is of one type only where all of it can be.
#[test]
fn pointers_put_in_one_buffer_are_of_one_type_only_where_all_agree() {
    let types = |layouts: [&[(u64, u8)]; 3]| {
        let mut buffer = function(9, &[]);
        buffer.declaration.ret_type = buffer.declaration.params[0].ty.clone();
        let result = Stmt::ret(Expr::reg(7, 64));
        buffer.code.blocks[0].stmts.push(result);
        let mut users = [1, 2, 3].map(|addr| {
            let mut user = function(addr, layouts[addr as usize - 1]);
            let mut invoke = call(9, Expr::number(16));
            if let Some(Call { outputs, .. }) = invoke.call_mut() {
                outputs.push(CallOutput {
                    register: 0,
                    dest: RegRef::new(VARIABLE_BASE, 64),
                });
            }
            let place = Expr::reg(VARIABLE_BASE, 64);
            let kept = Stmt::store(place, Expr::reg(7, 64), 8);
            user.code.blocks[0].stmts.extend([invoke, kept]);
            user
        });
        let [first, second, third] = &mut users;
        share(&mut [first, second, third, &mut buffer], &[]);
        users.map(|user| user.declaration.params[0].ty.clone())
    };
    let long: &[(u64, u8)] = &[(0, 8), (8, 4)];
    let short: &[(u64, u8)] = &[(16, 4), (24, 8)];
    let [first, second, third] = types([long, short, &[(0, 8), (32, 4)]]);
    assert_eq!(first, second);
    assert_eq!(second, third);
    let [first, second, third] = types([long, short, &[(4, 4), (12, 4)]]);
    assert_ne!(first, second);
    assert_ne!(second, third);
    assert_ne!(first, third);
}

#[test]
fn changing_field_bases_and_narrow_loads_do_not_connect_layouts() {
    for narrow in [false, true] {
        let mut ir = function(1, &[]);
        for (register, offset) in [(VARIABLE_BASE, 0), (VARIABLE_BASE + 1, 16)] {
            ir.code.blocks[0].stmts.push(Stmt::assign(
                RegRef::new(register, 64),
                Expr::load(Expr::reg(7, 64), if narrow { 4 } else { 8 }),
            ));
            ir.code.blocks[0].stmts.push(put(register, offset, 4));
            ir.types.pointer_values.push(register);
        }
        if !narrow {
            ir.code.blocks[0]
                .stmts
                .push(Stmt::assign(RegRef::new(7, 32), Expr::number(0)));
        }
        let before = render(&ir);
        share(&mut [&mut ir], &[]);
        assert_eq!(render(&ir), before);
    }
}

#[test]
fn a_stored_pointer_carries_its_layout_to_a_field_load() {
    let mut ir = function(1, &[(0, 4), (8, 4)]);
    ir.declaration
        .params
        .push(Param::new(6, "a1", CType::pointer_to(CType::U64)));
    ir.code.blocks[0].stmts.extend([
        Stmt::store(Expr::reg(6, 64), Expr::reg(7, 64), 8),
        Stmt::assign(
            RegRef::new(VARIABLE_BASE, 64),
            Expr::load(Expr::reg(6, 64), 8),
        ),
        put(VARIABLE_BASE, 16, 8),
    ]);
    ir.types.pointer_values.push(VARIABLE_BASE);
    share(&mut [&mut ir], &[]);
    let code = render(&ir);
    assert_eq!(ir.types.structures[0].fields.len(), 3, "{code}");
    assert_eq!(
        ir.types.value_types[&VARIABLE_BASE],
        ir.declaration.params[0].ty
    );
    assert!(code.contains("->f_10 = 17;"), "{code}");
    let source = format!(
        "#include <stdint.h>\n#include <string.h>\n{code}\nint main(void) {{\n_Alignas(8) unsigned char actual[32], expected[32];\nuintptr_t pointer = 0;\nfor (unsigned seed=0; seed<256; seed++) {{\nmemset(actual,seed,sizeof(actual)); memset(expected,seed,sizeof(expected));\nf1((void *)actual,(void *)&pointer);\nuint32_t a=1,b=9; uint64_t c=17; memcpy(expected,&a,4); memcpy(expected+8,&b,4); memcpy(expected+16,&c,8);\nif (pointer != (uintptr_t)actual || memcmp(actual,expected,sizeof(actual))) return 1;\n}} return 0; }}\n"
    );
    compile_and_run("stored-fields", &source);
}

#[test]
fn field_loads_through_a_whole_pointer_copy_share_their_layout() {
    let mut ir = function(1, &[]);
    let copy = VARIABLE_BASE;
    ir.code.blocks[0]
        .stmts
        .push(Stmt::assign(RegRef::new(copy, 64), Expr::reg(7, 64)));
    for (register, base, offset) in [(copy + 1, 7, 0), (copy + 2, copy, 16)] {
        ir.code.blocks[0].stmts.push(Stmt::assign(
            RegRef::new(register, 64),
            Expr::load(Expr::reg(base, 64), 8),
        ));
        ir.code.blocks[0].stmts.push(put(register, offset, 4));
        ir.types.pointer_values.push(register);
    }
    share(&mut [&mut ir], &[]);
    let code = render(&ir);
    assert_eq!(
        ir.types.structures[0].fields,
        vec![(0, CType::U32), (16, CType::U32)],
        "{code}"
    );
    assert!(code.contains("->f_10 = 17;"), "{code}");
}

fn frame_slot(offset: u64) -> Expr {
    Expr::bin(
        BinOp::Add,
        Expr::reg(4, 64),
        Expr::number(offset.wrapping_neg()),
    )
}

fn kept(offset: u64) -> Expr {
    Expr::load(frame_slot(offset), 8)
}

fn spill(offset: u64, value: Expr) -> Stmt {
    Stmt::store(frame_slot(offset), value, 8)
}

/// A function as -O0 code has it: a0 kept in a frame slot and every field reached
/// through a load of the slot.
fn spilled_function(addr: u64, fields: &[(u64, u8)], signed: bool) -> FunctionIr {
    let mut stmts = vec![spill(8, Expr::reg(7, 64))];
    for (offset, width) in fields {
        let field = Expr::bin(BinOp::Add, kept(8), Expr::number(*offset));
        let value = Expr::load(field.clone(), *width);
        let value = if signed {
            Expr::SignExtend {
                value: Box::new(value),
                width: *width,
            }
        } else {
            value
        };
        stmts.push(Stmt::store(field, value, *width));
    }
    let mut ir = FunctionIr::single_block(Isa::X86_64, stmts);
    ir.addr = addr;
    ir.name = Some(format!("f{addr}"));
    ir.declaration.ret_type = CType::Void;
    ir.declaration
        .params
        .push(Param::new(7, "a0", CType::pointer_to(CType::U32)));
    recover(&mut ir);
    ir
}

#[test]
fn a_pointer_passed_from_its_frame_slot_unifies_the_callees_fields() {
    let mut first = spilled_function(1, &[(0, 8), (0xb4, 4)], false);
    let mut second = spilled_function(2, &[(0x10, 8), (0x1730, 2)], false);
    first.code.blocks[0].stmts.push(call(2, kept(8)));
    share(&mut [&mut first, &mut second], &[]);
    assert_eq!(
        first.declaration.params[0].ty,
        second.declaration.params[0].ty
    );
    assert_eq!(
        first.types.structures[0].fields,
        vec![
            (0, CType::U64),
            (0x10, CType::U64),
            (0xb4, CType::U32),
            (0x1730, CType::int(2, false))
        ]
    );
    for ir in [&first, &second] {
        let code = render(ir);
        assert!(!code.contains("(uint8_t *)"), "{code}");
    }
}

/// What a call returns in the register is no value of it where nothing reads it, and gives
/// its type to nothing.
#[test]
fn a_parameter_loaded_again_from_its_frame_slot_is_still_one_pointer() {
    let returned = |read: bool| {
        let mut first = function(1, &[]);
        let mut invoke = call(3, Expr::number(1));
        if let Some(Call { outputs, .. }) = invoke.call_mut() {
            outputs.push(CallOutput {
                register: 0,
                dest: RegRef::new(7, 64),
            });
        }
        let stmts = &mut first.code.blocks[0].stmts;
        stmts.extend([spill(8, Expr::reg(7, 64)), invoke]);
        if read {
            stmts.push(put(7, 0x20, 8));
        }
        stmts.extend([
            Stmt::assign(RegRef::new(7, 64), kept(8)),
            put(7, 8, 8),
            call(2, Expr::reg(7, 64)),
        ]);
        let mut second = function(2, &[(0x10, 8), (0x18, 4)]);
        let mut other = function(3, &[(0x30, 8), (0x38, 4)]);
        other.declaration.ret_type = other.declaration.params[0].ty.clone();
        let result = Stmt::ret(Expr::reg(7, 64));
        other.code.blocks[0].stmts.push(result);
        share(&mut [&mut first, &mut second, &mut other], &[]);
        (first, second)
    };
    let (first, second) = returned(false);
    let ty = |ir: &FunctionIr| ir.declaration.params[0].ty.clone();
    assert_eq!(ty(&first), ty(&second));
    assert_eq!(
        second.types.structures[0].fields,
        [(8, CType::U64), (0x10, CType::U64), (0x18, CType::U32)]
    );
    let (first, second) = returned(true);
    assert_ne!(ty(&first), ty(&second));
}

#[test]
fn a_sign_one_function_extends_makes_the_shared_field_signed() {
    let mut first = spilled_function(1, &[(0, 4), (8, 4)], true);
    let mut second = spilled_function(2, &[(0, 4), (16, 8)], false);
    first.code.blocks[0].stmts.push(call(2, kept(8)));
    share(&mut [&mut first, &mut second], &[]);
    assert_eq!(
        second.types.structures[0].fields,
        vec![(0, CType::I32), (8, CType::I32), (16, CType::U64)]
    );
}

#[test]
fn a_different_width_through_frame_slots_prevents_the_merge() {
    let mut first = spilled_function(1, &[(0, 4), (8, 4)], false);
    let mut second = spilled_function(2, &[(0, 8), (16, 8)], false);
    first.code.blocks[0].stmts.push(call(2, kept(8)));
    share(&mut [&mut first, &mut second], &[]);
    assert_ne!(
        first.declaration.params[0].ty,
        second.declaration.params[0].ty
    );
    assert_eq!(
        first.types.structures[0].fields,
        vec![(0, CType::U32), (8, CType::U32)]
    );
}

#[test]
fn a_loaded_pointer_kept_in_a_slot_joins_the_callees_layout() {
    // s = strm->state; f(s): the slot holds no register, yet passes the pointer on.
    let state = Expr::load(
        Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::number(0x38)),
        8,
    );
    let field = |offset: u64| {
        Stmt::store(
            Expr::bin(BinOp::Add, kept(0x10), Expr::number(offset)),
            Expr::number(0),
            4,
        )
    };
    let mut first = FunctionIr::single_block(
        Isa::X86_64,
        vec![spill(0x10, state), field(0), field(8), call(2, kept(0x10))],
    );
    first.addr = 1;
    first.declaration.ret_type = CType::Void;
    first
        .declaration
        .params
        .push(Param::new(7, "a0", CType::pointer_to(CType::U32)));
    recover(&mut first);
    assert!(first.types.slot_types.contains_key(&-0x10));
    let mut second = spilled_function(2, &[(0x10, 8), (0x18, 4)], false);
    share(&mut [&mut first, &mut second], &[]);
    assert_eq!(
        first.types.slot_types[&-0x10],
        second.declaration.params[0].ty
    );
    assert_eq!(second.types.structures[0].fields.len(), 4);
}

#[test]
fn a_copy_read_only_at_an_index_takes_its_sources_fields() {
    // v = a0; v[i] and a0->f_10: the copy's indexed reads are no array of its own.
    let copy = VARIABLE_BASE;
    let mut second = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            Stmt::assign(RegRef::new(copy, 64), Expr::reg(7, 64)),
            Stmt::store(
                Expr::bin(
                    BinOp::Add,
                    Expr::bin(
                        BinOp::Add,
                        Expr::reg(copy, 64),
                        Expr::bin(BinOp::Mul, Expr::reg(6, 64), Expr::number(4)),
                    ),
                    Expr::number(0x24),
                ),
                Expr::number(0),
                2,
            ),
            put(7, 0x10, 8),
        ],
    );
    second.addr = 2;
    second.declaration.ret_type = CType::Void;
    second
        .declaration
        .params
        .push(Param::new(7, "a0", CType::pointer_to(CType::int(2, false))));
    recover(&mut second);
    let mut first = function(1, &[(0, 8), (8, 8)]);
    first.code.blocks[0].stmts.push(call(2, Expr::reg(7, 64)));
    share(&mut [&mut first, &mut second], &[]);
    assert_eq!(
        first.declaration.params[0].ty,
        second.declaration.params[0].ty
    );
    let name = &first
        .types
        .structures
        .last()
        .expect("the shared structure")
        .name;
    let shared = second
        .types
        .structures
        .iter()
        .find(|known| known.name == *name)
        .expect("the shared structure");
    assert_eq!(
        shared.fields,
        vec![
            (0, CType::U64),
            (8, CType::U64),
            (0x10, CType::U64),
            (
                0x24,
                CType::Array(Box::new(CType::Named(format!("struct {name}_e24"))))
            ),
        ]
    );
}

#[test]
fn a_conflict_keeps_one_pointer_apart_and_joins_the_rest() {
    // f1 passes its pointer to f2 and f3, which read offset 16 at different widths.
    let mut first = function(1, &[(0, 8), (8, 4)]);
    let mut second = function(2, &[(16, 4), (20, 4)]);
    let mut third = function(3, &[(16, 8), (24, 8)]);
    first.code.blocks[0].stmts.push(call(2, Expr::reg(7, 64)));
    first.code.blocks[0].stmts.push(call(3, Expr::reg(7, 64)));
    share(&mut [&mut first, &mut second, &mut third], &[]);
    assert_eq!(
        first.declaration.params[0].ty,
        second.declaration.params[0].ty
    );
    assert_ne!(
        first.declaration.params[0].ty,
        third.declaration.params[0].ty
    );
    let shared = first.types.structures.last().expect("the shared structure");
    assert_eq!(
        shared.fields,
        vec![
            (0, CType::U64),
            (8, CType::U32),
            (16, CType::U32),
            (20, CType::U32)
        ]
    );
    assert_eq!(
        third.types.structures[0].fields,
        vec![(16, CType::U64), (24, CType::U64)]
    );
}

#[test]
fn a_parameter_read_only_at_its_start_may_point_at_the_first_member() {
    // f1 passes s to f2, which reads only 4 bytes at its start and 4 at 4: f2 may
    // take &s->first, a structure of its own.
    let mut first = function(1, &[(0, 4), (8, 8), (16, 8)]);
    let mut second = function(2, &[(0, 4)]);
    first.code.blocks[0].stmts.push(call(2, Expr::reg(7, 64)));
    let fields = first.types.structures[0].fields.clone();
    share(&mut [&mut first, &mut second], &[]);
    assert_ne!(
        first.declaration.params[0].ty,
        second.declaration.params[0].ty
    );
    assert_eq!(
        first.types.structures.last().expect("its structure").fields,
        fields
    );
}

/// One passed on to such a parameter is one as well, and a variable that shows nothing itself
/// joins the function that reads more of what it holds, in whatever order the calls are.
#[test]
fn a_parameter_read_only_at_its_start_takes_no_structure_through_another_call() {
    for (order, start, passes) in [
        ([3, 4], 2, 3),
        ([4, 3], 2, 3),
        ([3, 4], 5, 3),
        ([2, 4], 3, 2),
    ] {
        let mut start = function(start, &[(0, 4)]);
        let target = start.addr;
        let mut passes = function(passes, &[]);
        passes.code.blocks[0]
            .stmts
            .push(call(target, Expr::reg(7, 64)));
        let mut whole = function(4, &[(8, 8), (16, 8)]);
        let mut user = function(1, &[]);
        let calls = order.map(|target| call(target, Expr::reg(7, 64)));
        user.code.blocks[0].stmts.extend(calls);
        let mut functions = [&mut start, &mut passes, &mut whole, &mut user];
        functions.sort_by_key(|ir| ir.addr);
        share(&mut functions, &[]);
        let ty = |ir: &FunctionIr| ir.declaration.params[0].ty.clone();
        assert_eq!(ty(&user), ty(&whole));
        assert_ne!(ty(&start), ty(&whole));
        assert_ne!(ty(&passes), ty(&whole));
    }
}

/// A function whose result or parameter is used with conflicting structures by its
/// callers, each of them agreeing with its own code, is generic: it takes none of them,
/// and each caller keeps its own.
#[test]
fn a_result_or_parameter_whose_callers_conflict_takes_no_structure() {
    let layouts: [&[(u64, u8)]; 2] = [&[(0, 4), (8, 4)], &[(0, 8), (16, 4)]];
    for result in [true, false] {
        let mut callee = function(1, &[]);
        if result {
            callee.declaration.ret_type = callee.declaration.params[0].ty.clone();
            callee.code.blocks[0]
                .stmts
                .push(Stmt::ret(Expr::reg(7, 64)));
        }
        let mut callers: Vec<FunctionIr> = layouts
            .iter()
            .enumerate()
            .map(|(at, fields)| {
                let addr = 2 + at as u64;
                if !result {
                    let mut caller = function(addr, fields);
                    caller.code.blocks[0].stmts.push(call(1, Expr::reg(7, 64)));
                    return caller;
                }
                let mut caller = function(addr, &[]);
                let variable = VARIABLE_BASE;
                let mut invoke = call(1, Expr::reg(7, 64));
                if let Some(Call { outputs, .. }) = invoke.call_mut() {
                    outputs.push(CallOutput {
                        register: 0,
                        dest: RegRef::new(variable, 64),
                    });
                }
                caller.code.blocks[0].stmts.push(invoke);
                caller.code.blocks[0].stmts.extend(
                    fields
                        .iter()
                        .map(|(offset, width)| put(variable, *offset, *width)),
                );
                recover(&mut caller);
                caller
            })
            .collect();
        let before: Vec<_> = callers
            .iter()
            .map(|caller| caller.types.structures.clone())
            .collect();
        let [first, second] = callers.as_mut_slice() else {
            unreachable!();
        };
        share(&mut [&mut callee, first, second], &[]);
        assert!(
            callee.types.structures.is_empty(),
            "{:?}",
            callee.types.structures
        );
        assert_eq!(
            callee.declaration.params[0].ty,
            CType::pointer_to(CType::U32)
        );
        for (caller, before) in callers.iter().zip(&before) {
            assert_eq!(caller.types.structures.len(), 1);
            assert_eq!(caller.types.structures[0].fields, before[0].fields);
        }
        assert_ne!(
            callers[0].types.structures[0].name,
            callers[1].types.structures[0].name
        );
    }
}

#[test]
fn functions_share_a_structure_where_pointers_have_32_bits() {
    let field = |offset: u64| {
        Expr::bin(
            BinOp::And,
            Expr::bin(BinOp::Add, Expr::reg(0, 32), Expr::number(offset)),
            Expr::number(0xffff_ffff),
        )
    };
    let function = |addr: u64, offsets: [u64; 2]| {
        let stores = offsets.map(|offset| Stmt::store(field(offset), Expr::number(offset), 4));
        let mut ir = FunctionIr::single_block(Isa::Arm32, stores.to_vec());
        ir.addr = addr;
        ir.name = Some(format!("f{addr}"));
        ir.declaration.ret_type = CType::Void;
        ir.declaration
            .params
            .push(Param::new(0, "a0", CType::pointer_to(CType::U32)));
        recover(&mut ir);
        ir
    };
    let mut caller = function(1, [4, 12]);
    let mut callee = function(2, [8, 16]);
    let mut handed_on = call(2, Expr::reg(0, 32));
    if let Some(Call { convention, .. }) = handed_on.call_mut() {
        *convention = caller.declaration.convention;
    }
    caller.code.blocks[0].stmts.push(handed_on);
    share(&mut [&mut caller, &mut callee], &[]);
    assert_eq!(
        caller.declaration.params[0].ty,
        callee.declaration.params[0].ty
    );
    let offsets: Vec<u64> = caller.types.structures[0]
        .fields
        .iter()
        .map(|(offset, _)| *offset)
        .collect();
    assert_eq!(offsets, [4, 8, 12, 16]);
}
