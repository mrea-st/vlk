use super::*;

fn at(base: u16, offset: u64) -> Expr {
    Expr::bin(BinOp::Add, Expr::reg(base, 64), Expr::number(offset))
}

fn compile_and_run(name: &str, code: &str, main: &str) {
    let source = format!("#include <stdint.h>\n#include <stddef.h>\n{code}\n{main}");
    crate::testing::compile_and_run(name, &source);
}

#[test]
fn copies_combine_fields_and_preserve_mixed_signed_loads() {
    let copy = VARIABLE_BASE;
    let mut ir = pointer_function(vec![
        assign(copy, Expr::reg(7, 64)),
        Stmt::ret(Expr::bin(
            BinOp::Add,
            load(at(7, 4), 1, true),
            load(at(copy, 8), 2, false),
        )),
    ]);
    ir.name = Some("copied_fields".into());
    ir.declaration.ret_type = CType::U64;
    recover(&mut ir);
    let text = vlk_render::render::render(&ir, &[], &Default::default(), &[]);
    assert!(text.contains("a0->f_4"), "{text}");
    assert!(text.contains("->f_8"), "{text}");
    assert!(!text.contains("*(uint"), "{text}");
    compile_and_run(
        "copied_fields",
        &text,
        r#"
int main(void) {
    _Static_assert(offsetof(struct copied_fields_a0, f_4) == 4, "offset");
    _Static_assert(offsetof(struct copied_fields_a0, f_8) == 8, "offset");
    struct copied_fields_a0 value = {0};
    value.f_4 = -128;
    value.f_8 = 65535;
    if (copied_fields(&value) != 65407) return 1;
    value.f_4 = 127;
    value.f_8 = 32768;
    return copied_fields(&value) != 32895;
}
"#,
    );
}

#[test]
fn a_local_structure_array_uses_the_exact_stride() {
    let pointer = VARIABLE_BASE;
    let mut ir = pointer_function(vec![
        assign(pointer, load(Expr::reg(7, 64), 8, false)),
        Stmt::store(
            element(Expr::reg(pointer, 64), Expr::reg(6, 64), 16, 0),
            Expr::number(91),
            8,
        ),
        Stmt::ret(load(
            element(Expr::reg(pointer, 64), Expr::reg(6, 64), 16, 8),
            4,
            true,
        )),
    ]);
    ir.declaration.params.push(Param {
        index: 6,
        name: "index".into(),
        ty: CType::U64,
    });
    ir.name = Some("local_array".into());
    ir.declaration.ret_type = CType::U64;
    recover(&mut ir);
    let text = vlk_render::render::render(&ir, &[], &Default::default(), &[]);
    assert!(text.contains("v1[index].f_0 = 91;"), "{text}");
    assert!(text.contains("v1[index].f_8"), "{text}");
    compile_and_run(
        "local_array",
        &text,
        r#"
int main(void) {
    _Static_assert(sizeof(struct local_array_s1) == 16, "stride");
    struct local_array_s1 values[3] = {0};
    values[2].f_8 = -17;
    uintptr_t pointer = (uintptr_t)values;
    if (local_array((void *)&pointer, 2) != (uint64_t)-17) return 1;
    return values[0].f_0 != 0 || values[2].f_0 != 91;
}
"#,
    );
}

#[test]
fn partial_or_conflicting_copies_do_not_combine_fields() {
    for width in [32, 64] {
        let copy = VARIABLE_BASE;
        let mut stmts = vec![Stmt::assign(
            RegRef { index: copy, width },
            Expr::reg(7, width),
        )];
        if width == 64 {
            stmts.push(assign(copy, Expr::number(0)));
        }
        stmts.push(Stmt::ret(Expr::bin(
            BinOp::Add,
            load(at(7, 0), 4, false),
            load(at(copy, 0), 8, false),
        )));
        let mut ir = pointer_function(stmts);
        recover(&mut ir);
        assert!(ir.types.structures.is_empty());
    }
}

#[test]
fn inconsistent_copy_accesses_and_unaligned_fields_keep_casts() {
    for (offset, width) in [(0, 8), (5, 4), (u64::MAX, 4)] {
        let copy = VARIABLE_BASE;
        let mut ir = pointer_function(vec![
            assign(copy, Expr::reg(7, 64)),
            Stmt::ret(Expr::bin(
                BinOp::Add,
                load(at(7, 0), 4, false),
                load(at(copy, offset), width, false),
            )),
        ]);
        recover(&mut ir);
        assert!(ir.declaration.params[0].ty.pointee_struct().is_none());
        let text = vlk_render::render::render(&ir, &[], &Default::default(), &[]);
        assert!(text.contains("*(uint"), "{text}");
    }
}

#[test]
fn call_result_and_copy_use_fixed_fields() {
    use vlk_ir::ir::CallOutput;
    use vlk_types::types::Convention;
    let (result, copy) = (VARIABLE_BASE, VARIABLE_BASE + 1);
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            Stmt::from(Call {
                floats_named: true,
                outputs: vec![CallOutput {
                    register: 0,
                    dest: RegRef {
                        index: result,
                        width: 64,
                    },
                }],
                clobbers: Some([0].into_iter().collect()),
                ..Call::to(0x1000, Convention::SysV).with_args(vec![])
            }),
            assign(copy, Expr::reg(result, 64)),
            Stmt::ret(Expr::bin(
                BinOp::Add,
                load(at(copy, 4), 4, true),
                load(at(copy, 8), 8, false),
            )),
        ],
    );
    ir.name = Some("returned_fields".into());
    ir.declaration.ret_type = CType::U64;
    recover(&mut ir);
    let mut symbols = vlk_render::render::Symbols::default();
    symbols.functions.insert(0x1000, "make_pointer".into());
    symbols.function_returns.insert(0x1000, CType::U64);
    let text = vlk_render::render::render(&ir, &[], &symbols, &[]);
    assert!(text.contains("->f_4"), "{text}");
    assert!(text.contains("->f_8"), "{text}");
    assert!(ir.types.value_types[&result].pointee_struct().is_some());
    compile_and_run(
        "returned_fields",
        &format!("uint64_t make_pointer(void);\n{text}"),
        r#"
static uint64_t storage[2] = {UINT64_C(0xfffffffe00000000), 71};
uint64_t make_pointer(void) { return (uintptr_t)storage; }
int main(void) { return returned_fields() != 69; }
"#,
    );
}

#[test]
fn scalar_array_types_extend_through_whole_copies() {
    let (pointer, copy) = (VARIABLE_BASE, VARIABLE_BASE + 1);
    let mut ir = pointer_function(vec![
        assign(pointer, load(Expr::reg(7, 64), 8, false)),
        assign(copy, Expr::reg(pointer, 64)),
        Stmt::ret(load(
            element(Expr::reg(copy, 64), Expr::reg(6, 64), 8, 0),
            8,
            false,
        )),
    ]);
    ir.declaration.params.push(Param {
        index: 6,
        name: "index".into(),
        ty: CType::U64,
    });
    ir.name = Some("scalar_array".into());
    ir.declaration.ret_type = CType::U64;
    recover(&mut ir);
    let text = vlk_render::render::render(&ir, &[], &Default::default(), &[]);
    assert!(text.contains("uint64_t *v1 ="), "{text}");
    assert!(!text.contains("v2 = v1;"), "{text}");
    assert!(text.contains("return v1[index];"), "{text}");
    compile_and_run(
        "scalar_array",
        &text,
        r#"
int main(void) {
    uint64_t values[3] = {0, UINT64_MAX, UINT64_C(0x8000000000000000)};
    uintptr_t pointer = (uintptr_t)values;
    for (uint64_t i = 0; i < 3; ++i)
        if (scalar_array((void *)&pointer, i) != values[i]) return 1;
    return 0;
}
"#,
    );
}

#[test]
fn a_pointer_followed_through_its_own_field_points_at_a_structure() {
    // p = *a0; total = p->next_value; p = p->link; return total + p->value,
    // as a walk along a list does.
    let pointer = VARIABLE_BASE;
    let total = VARIABLE_BASE + 1;
    let mut ir = pointer_function(vec![
        assign(pointer, load(Expr::reg(7, 64), 8, false)),
        assign(total, load(at(pointer, 8), 8, false)),
        assign(pointer, load(at(pointer, 0), 8, false)),
        Stmt::ret(Expr::bin(
            BinOp::Add,
            Expr::reg(total, 64),
            load(at(pointer, 8), 8, false),
        )),
    ]);
    ir.name = Some("list_walk".into());
    ir.declaration.ret_type = CType::U64;
    recover(&mut ir);
    let text = vlk_render::render::render(&ir, &[], &Default::default(), &[]);
    assert!(text.contains("->f_8"), "{text}");
    assert!(!text.contains("*(uint64_t *)("), "{text}");
    compile_and_run(
        "list_walk",
        &text,
        r#"
int main(void) {
    _Static_assert(offsetof(struct list_walk_s1, f_8) == 8, "offset");
    struct list_walk_s1 second = {0}, first = {0};
    second.f_8 = 5;
    first.f_0 = &second;
    first.f_8 = 7;
    uintptr_t head = (uintptr_t)&first;
    return list_walk((void *)&head) != 12;
}
"#,
    );
}

#[test]
fn a_local_array_indexed_through_a_scaled_register_uses_its_elements() {
    // p = *a0; offset = index << 4; p[offset].0 = 91; return p[offset].8,
    // with the offset in a register of its own.
    let pointer = VARIABLE_BASE;
    let offset = VARIABLE_BASE + 1;
    let field = |constant: u64| {
        Expr::bin(
            BinOp::Add,
            Expr::bin(BinOp::Add, Expr::reg(pointer, 64), Expr::reg(offset, 64)),
            Expr::number(constant),
        )
    };
    let mut ir = pointer_function(vec![
        assign(pointer, load(Expr::reg(7, 64), 8, false)),
        assign(
            offset,
            Expr::bin(BinOp::Shl, Expr::reg(6, 64), Expr::number(4)),
        ),
        Stmt::store(field(0), Expr::number(91), 8),
        Stmt::ret(load(field(8), 4, true)),
    ]);
    ir.declaration.params.push(Param {
        index: 6,
        name: "index".into(),
        ty: CType::U64,
    });
    ir.name = Some("scaled_array".into());
    ir.declaration.ret_type = CType::U64;
    recover(&mut ir);
    let text = vlk_render::render::render(&ir, &[], &Default::default(), &[]);
    assert!(text.contains("[index].f_0 = 91;"), "{text}");
    assert!(text.contains("[index].f_8"), "{text}");
    compile_and_run(
        "scaled_array",
        &text,
        r#"
int main(void) {
    _Static_assert(sizeof(struct scaled_array_s1) == 16, "stride");
    struct scaled_array_s1 values[3] = {0};
    values[2].f_8 = -17;
    uintptr_t pointer = (uintptr_t)values;
    if (scaled_array((void *)&pointer, 2) != (uint64_t)-17) return 1;
    return values[0].f_0 != 0 || values[2].f_0 != 91;
}
"#,
    );
}

#[test]
fn a_field_read_at_two_widths_is_a_union_member() {
    // a0->0 = 0x1234_5678_9abc_def0; return (int32_t)a0->4 + a0->8, with
    // the first eight bytes read at four bytes from their middle.
    let mut ir = pointer_function(vec![
        Stmt::store(at(7, 0), Expr::number(0x1234_5678_9abc_def0), 8),
        Stmt::ret(Expr::bin(
            BinOp::Add,
            load(at(7, 4), 4, true),
            load(at(7, 8), 8, false),
        )),
    ]);
    ir.name = Some("cell_fields".into());
    ir.declaration.ret_type = CType::U64;
    recover(&mut ir);
    let text = vlk_render::render::render(&ir, &[], &Default::default(), &[]);
    assert!(text.contains("union {"), "{text}");
    assert!(text.contains("a0->f_0.as_u64 = "), "{text}");
    assert!(text.contains("a0->f_0.as_i32[1]"), "{text}");
    assert!(!text.contains("*(int32_t *)"), "{text}");
    compile_and_run(
        "cell_fields",
        &text,
        r#"
int main(void) {
    _Static_assert(offsetof(struct cell_fields_a0, f_8) == 8, "offset");
    struct cell_fields_a0 value = {0};
    value.f_8 = 5;
    return cell_fields(&value) != (uint64_t)(0x12345678 + 5);
}

"#,
    );
}

#[test]
fn interior_loop_pointers_print_fields_and_preserve_signed_values() {
    let pointer = VARIABLE_BASE;
    let count = VARIABLE_BASE + 1;
    let total = VARIABLE_BASE + 2;
    let mut ir = pointer_function(vec![
        assign(pointer, at(7, 8)),
        assign(count, Expr::number(257)),
        assign(total, Expr::number(0)),
        Stmt::branch(1),
    ]);
    ir.name = Some("sum_fields".into());
    ir.declaration.ret_type = CType::U64;
    ir.code.blocks.push(vlk_ir::ir::Block {
        start: 1,
        stmts: vec![
            assign(
                total,
                Expr::bin(
                    BinOp::Add,
                    Expr::reg(total, 64),
                    Expr::bin(
                        BinOp::Add,
                        load(
                            Expr::bin(BinOp::Sub, Expr::reg(pointer, 64), Expr::number(8)),
                            4,
                            true,
                        ),
                        Expr::SignExtend {
                            value: Box::new(load(Expr::reg(pointer, 64), 2, false)),
                            width: 2,
                        },
                    ),
                ),
            ),
            assign(
                pointer,
                Expr::bin(BinOp::Add, Expr::reg(pointer, 64), Expr::number(16)),
            ),
            assign(
                count,
                Expr::bin(BinOp::Sub, Expr::reg(count, 64), Expr::number(1)),
            ),
            Stmt::brif(
                vlk_ir::ir::Cond::Ne,
                Expr::reg(count, 64),
                Expr::number(0),
                1,
            ),
        ],
    });
    ir.code.blocks.push(vlk_ir::ir::Block {
        start: 2,
        stmts: vec![Stmt::ret(Expr::reg(total, 64))],
    });
    recover(&mut ir);
    let text = vlk_render::render::render(&ir, &[], &Default::default(), &[]);
    assert!(text.contains("v1->f_0"), "{text}");
    assert!(text.contains("v1->f_8"), "{text}");
    assert!(!text.contains("*(int"), "{text}");
    compile_and_run(
        "interior_loop",
        &text,
        r#"
int main(void) {
struct sum_fields_a0 values[257];
for (unsigned seed = 0; seed < 257; seed++) {
    uint64_t expected = 0;
    for (unsigned i = 0; i < 257; i++) {
        values[i].f_0 = (int32_t)(seed * 0x1020304u + i * 0x1234567u);
        values[i].f_8 = (int16_t)(seed * 257u + i * 511u);
        expected += (uint64_t)(int64_t)values[i].f_0;
        expected += (uint64_t)(int64_t)values[i].f_8;
    }
    if (sum_fields(values) != expected) return 1;
}
return 0;
}
"#,
    );
}

#[test]
fn indirect_accesses_do_not_conflict_with_the_outer_pointer_layout() {
    use vlk_base::target::Isa;
    use vlk_ir::ir::{BinOp, Expr, FunctionIr, Stmt};
    use vlk_types::types::{CType, Param};

    let load = |addr, width| Expr::Load {
        addr: Box::new(addr),
        width,
        signed: false,
    };
    let address = |offset| Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::number(offset));
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            Stmt::store(address(16), Expr::number(1), 4),
            Stmt::ret(Expr::bin(
                BinOp::Add,
                load(address(16), 4),
                load(
                    Expr::bin(BinOp::Add, load(address(0), 8), Expr::number(8)),
                    4,
                ),
            )),
        ],
    );
    ir.declaration.params.push(Param {
        index: 7,
        name: "a0".into(),
        ty: CType::pointer_to(CType::U64),
    });
    ir.name = Some("indirect_fields".into());
    ir.declaration.ret_type = CType::U64;
    super::recover(&mut ir);
    let code = vlk_render::render::render(&ir, &[], &Default::default(), &[]);
    assert_eq!(
        ir.types.structures[0].fields,
        vec![(0, CType::U64), (16, CType::U32)]
    );
    assert!(code.contains("a0->f_0"), "{code}");
    assert!(code.contains("a0->f_10"), "{code}");
    compile_and_run(
        "indirect_fields",
        &code,
        r#"
int main(void) {
struct indirect_fields_a0 value = {0};
_Alignas(8) uint32_t child[4] = {0};
value.f_0 = (uintptr_t)child;
for (uint64_t seed = 0; seed < 65536; seed++) {
    child[2] = (uint32_t)(seed * 65537);
    value.f_10 = (uint32_t)seed;
    if (indirect_fields(&value) != 1 + (uint64_t)child[2]) return 1;
    if (value.f_10 != 1 || value.f_0 != (uintptr_t)child) return 2;
}
return 0;
}
"#,
    );
}

#[test]
fn a_pointer_read_through_a_field_leaves_the_outer_layout_alone() {
    // a0->f_10 read at two widths, and a0->f_0->f_8: the inner access goes through
    // another pointer, so the outer cell at 16 stays a union.
    let nested = load(at(7, 0), 8, false);
    let mut ir = pointer_function(vec![
        assign(VARIABLE_BASE, load(at(7, 16), 8, false)),
        assign(VARIABLE_BASE + 1, load(at(7, 16), 4, false)),
        Stmt::ret(load(
            Expr::bin(BinOp::Add, nested, Expr::number(8)),
            4,
            false,
        )),
    ]);
    recover(&mut ir);
    let code = vlk_render::render::render(&ir, &[], &Default::default(), &[]);
    assert_eq!(
        ir.types.structures[0].fields,
        vec![(0, CType::U64), (16, CType::U32), (16, CType::U64)],
        "{code}"
    );
    assert!(code.contains("a0->f_10.as_"), "{code}");
}

#[test]
fn adjusted_copies_use_the_original_structure_offsets() {
    let copy = VARIABLE_BASE;
    let mut ir = pointer_function(vec![
        assign(copy, at(7, 16)),
        Stmt::ret(Expr::bin(
            BinOp::Add,
            Expr::bin(
                BinOp::Add,
                load(at(7, 0), 8, false),
                load(at(copy, 4), 4, true),
            ),
            Expr::bin(BinOp::Sub, Expr::reg(copy, 64), Expr::reg(7, 64)),
        )),
    ]);
    ir.name = Some("adjusted_fields".into());
    ir.declaration.ret_type = CType::U64;
    recover(&mut ir);
    let text = vlk_render::render::render(&ir, &[], &Default::default(), &[]);
    assert!(text.contains("->f_14"), "{text}");
    assert!(!text.contains("*(int32_t *)"), "{text}");
    compile_and_run(
        "adjusted_fields",
        &text,
        r#"
int main(void) {
struct adjusted_fields_a0 value = {0};
for (int i = -1000; i <= 1000; ++i) {
    value.f_0 = (uint64_t)i * 17;
    value.f_14 = i;
    if (adjusted_fields(&value) != value.f_0 + (uint64_t)(int64_t)i + 16) return 1;
}
return 0;
}
"#,
    );
}

#[test]
fn adjusted_copies_with_conflicting_widths_keep_casts() {
    let copy = VARIABLE_BASE;
    let mut ir = pointer_function(vec![
        assign(copy, at(7, 4)),
        Stmt::ret(Expr::bin(
            BinOp::Add,
            load(at(7, 0), 8, false),
            load(at(copy, 0), 4, false),
        )),
    ]);
    let before = ir.code.blocks.clone();
    recover(&mut ir);
    assert!(ir.types.structures.is_empty());
    assert_eq!(format!("{:?}", ir.code.blocks), format!("{before:?}"));
    let text = vlk_render::render::render(&ir, &[], &Default::default(), &[]);
    assert!(text.contains("*(uint64_t *)"), "{text}");
}

#[test]
fn addresses_of_stack_objects_keep_their_fixed_fields() {
    for isa in [Isa::X86_64, Isa::AArch64] {
        let pointer = VARIABLE_BASE;
        let sp = vlk_arch::arch::stack_pointer(isa);
        let mut ir = pointer_function(vec![
            assign(pointer, at(sp, (-32i64) as u64)),
            Stmt::store(at(pointer, 0), Expr::reg(7, 64), 4),
            assign(pointer + 1, at(pointer, 8)),
            Stmt::store(at(pointer + 1, 0), Expr::number(0x12345678), 8),
            Stmt::ret(Expr::bin(
                BinOp::Add,
                load(at(pointer, 0), 4, true),
                load(at(pointer, 8), 8, false),
            )),
        ]);
        ir.isa = isa;
        ir.declaration.convention = if isa == Isa::AArch64 {
            vlk_types::types::Convention::Aapcs64
        } else {
            vlk_types::types::Convention::SysV
        };
        ir.declaration.params[0].ty = CType::U64;
        ir.declaration.ret_type = CType::U64;
        ir.frame.bottom = -32;
        ir.name = Some("stack_fields".into());
        crate::passes::frame_slots::name_addresses(&mut ir);
        let text = vlk_render::render::render(&ir, &[], &Default::default(), &[]);
        assert!(text.contains(".f_0"), "{text}");
        assert!(text.contains(".f_8"), "{text}");
        compile_and_run(
            "stack_fields",
            &text,
            r#"
int main(void) {
    for (int64_t i = -1000; i <= 1000; ++i) {
        if (stack_fields((uint64_t)i) != (uint64_t)i + 0x12345678) return 1;
    }
    return 0;
}
"#,
        );
    }
}

#[test]
fn adjusted_loaded_pointers_and_negative_offsets_keep_their_fields() {
    let base = VARIABLE_BASE;
    let copy = VARIABLE_BASE + 1;
    let mut ir = pointer_function(vec![
        assign(base, load(at(7, 0), 8, false)),
        assign(
            copy,
            Expr::bin(BinOp::Sub, Expr::reg(base, 64), Expr::number(16)),
        ),
        Stmt::ret(Expr::bin(
            BinOp::Add,
            load(at(base, 0), 1, false),
            load(at(copy, 20), 4, true),
        )),
    ]);
    ir.name = Some("loaded_fields".into());
    ir.declaration.ret_type = CType::U64;
    recover(&mut ir);
    let text = vlk_render::render::render(&ir, &[], &Default::default(), &[]);
    assert!(text.contains("->f_4"), "{text}");
    assert!(!text.contains("*(int32_t *)"), "{text}");
    compile_and_run(
        "loaded_fields",
        &text,
        r#"
int main(void) {
    struct loaded_fields_s1 value = {0};
    uintptr_t pointer = (uintptr_t)&value;
    for (int64_t i = -1000; i <= 1000; ++i) {
        value.f_0 = (uint8_t)i;
        value.f_4 = i;
        if (loaded_fields((void *)&pointer) != value.f_0 + (uint64_t)i) return 1;
    }
    return 0;
}
"#,
    );
}

#[test]
fn adjusted_pointers_an_instruction_reaches_unknown_bytes_through_keep_casts() {
    let copy = VARIABLE_BASE;
    let mut ir = pointer_function(vec![
        assign(copy, at(7, 16)),
        Stmt::machine(
            vlk_ir::ir::MachineInstruction::ArmCacheZero,
            vec![at(copy, 4)],
            Vec::new(),
        ),
        Stmt::ret(Expr::bin(
            BinOp::Add,
            load(at(7, 0), 8, false),
            load(at(copy, 4), 4, true),
        )),
    ]);
    ir.isa = Isa::AArch64;
    let before = ir.code.blocks.clone();
    recover(&mut ir);
    assert!(ir.types.structures.is_empty());
    assert_eq!(format!("{:?}", ir.code.blocks), format!("{before:?}"));
}

#[test]
fn an_exclusive_load_reads_a_field_of_its_width() {
    let copy = VARIABLE_BASE;
    // Of a pair, no one field is as wide.
    for pair in [false, true] {
        let mut ir = pointer_function(vec![
            assign(copy, at(7, 16)),
            Stmt::machine(
                vlk_ir::ir::MachineInstruction::ArmExclusive {
                    load: true,
                    width: 8,
                    pair,
                    ordered: true,
                },
                vec![at(copy, 8)],
                vec![RegRef {
                    index: copy + 1,
                    width: 64,
                }],
            ),
            Stmt::ret(load(at(7, 0), 8, false)),
        ]);
        ir.isa = Isa::AArch64;
        recover(&mut ir);
        let fields = ir
            .types
            .structures
            .first()
            .map(|found| found.fields.clone());
        let expected = vec![(0, CType::U64), (24, CType::U64)];
        assert_eq!(fields, (!pair).then_some(expected));
    }
}

#[test]
fn an_integer_parameter_the_code_reaches_memory_through_is_a_pointer() {
    let typed = |stmts: Vec<Stmt>| {
        let mut ir = pointer_function(stmts);
        ir.declaration.params[0].ty = CType::I64;
        recover(&mut ir);
        let fields = ir
            .types
            .structures
            .first()
            .map(|found| found.fields.clone());
        (ir.declaration.params[0].ty.clone(), fields)
    };
    let filled = |offset: u64| Stmt::store(at(7, offset), Expr::number(1), 8);
    let two = Some(vec![(0, CType::U64), (16, CType::U64)]);
    let (ty, fields) = typed(vec![filled(16), filled(0)]);
    assert!(ty.pointee_struct().is_some(), "{ty:?}");
    assert_eq!(fields, two);
    // One place alone gives what it points to.
    assert_eq!(
        typed(vec![filled(0)]),
        (CType::pointer_to(CType::U64), None)
    );
    // Its variable may hold other pointers too.
    let (variable, other) = (VARIABLE_BASE, VARIABLE_BASE + 1);
    let through = |offset: u64| Stmt::store(at(variable, offset), Expr::number(1), 8);
    let (ty, fields) = typed(vec![
        assign(other, load(at(6, 0), 8, false)),
        assign(variable, Expr::reg(other, 64)),
        assign(variable, Expr::reg(7, 64)),
        through(16),
        through(0),
    ]);
    assert!(ty.pointee_struct().is_some(), "{ty:?}");
    assert_eq!(fields, two);
    // A copy of it is used as a number.
    let shifted = Expr::bin(BinOp::Shr, Expr::reg(variable, 64), Expr::number(13));
    let copied = assign(variable, Expr::reg(7, 64));
    assert_eq!(
        typed(vec![copied, filled(0), Stmt::ret(shifted)]),
        (CType::I64, None)
    );
    // It is the index of a table at an address, which code at a fixed address does not
    // say of a constant: what lies there does.
    let byte = |constant: Expr| {
        let addr = Expr::bin(BinOp::Add, Expr::reg(7, 64), constant);
        typed(vec![Stmt::store(addr, Expr::number(1), 1)])
    };
    let bytes = (CType::pointer_to(CType::int(1, false)), None);
    let index = (CType::I64, None);
    let unknown = |value| Expr::literal(value, vlk_ir::ir::Origin::Unknown);
    assert_eq!(byte(Expr::address(TABLE + 1)), index);
    assert_eq!(byte(unknown(TABLE)), index);
    assert_eq!(byte(unknown(TABLE + 1)), bytes);
    assert_eq!(byte(Expr::number(TABLE)), bytes);
    // A number is multiplied.
    let product = Expr::bin(BinOp::Mul, Expr::reg(7, 64), Expr::number(3));
    assert_eq!(
        typed(vec![filled(0), Stmt::ret(product)]),
        (CType::I64, None)
    );
}

fn indexed(base: u16, index: u16, scale: u64, offset: u64) -> Expr {
    element(Expr::reg(base, 64), Expr::reg(index, 64), scale, offset)
}

#[test]
fn arrays_inside_a_structure_are_indexed_members() {
    // s->count += 1; s->tree[i].freq += 1; s->tree[i].len = 7; s->depth[i] = 3;
    // return s->depth[i + 1].
    let field = |address: Expr, width: u8, value: Expr| Stmt::store(address, value, width);
    let mut ir = pointer_function(vec![
        field(
            at(7, 0x10),
            8,
            Expr::bin(BinOp::Add, load(at(7, 0x10), 8, false), Expr::number(1)),
        ),
        field(
            indexed(7, 6, 4, 0x18),
            2,
            Expr::bin(
                BinOp::Add,
                load(indexed(7, 6, 4, 0x18), 2, false),
                Expr::number(1),
            ),
        ),
        field(indexed(7, 6, 4, 0x1a), 2, Expr::number(7)),
        field(indexed(7, 6, 2, 0x98), 2, Expr::number(3)),
        Stmt::ret(load(indexed(7, 6, 2, 0x9a), 2, false)),
    ]);
    ir.declaration.params.push(Param {
        index: 6,
        name: "i".into(),
        ty: CType::U64,
    });
    ir.name = Some("tree_member".into());
    ir.declaration.ret_type = CType::U64;
    recover(&mut ir);
    let text = vlk_render::render::render(&ir, &[], &Default::default(), &[]);
    assert!(text.contains("++a0->f_10;"), "{text}");
    assert!(text.contains("++a0->f_18[i].f_0;"), "{text}");
    assert!(text.contains("a0->f_18[i].f_2 = 7;"), "{text}");
    assert!(text.contains("a0->f_98[i] = 3;"), "{text}");
    assert!(text.contains("a0->f_98[i + 1]"), "{text}");
    assert!(
        text.contains("struct tree_member_a0_e18 f_18[32];"),
        "{text}"
    );
    assert!(text.contains("uint16_t f_98[];"), "{text}");
    compile_and_run(
        "tree_member",
        &text,
        r#"
int main(void) {
    _Static_assert(offsetof(struct tree_member_a0, f_18) == 0x18, "offset");
    _Static_assert(offsetof(struct tree_member_a0, f_98) == 0x98, "offset");
    _Static_assert(sizeof(struct tree_member_a0_e18) == 4, "size");
    static struct { struct tree_member_a0 s; uint16_t more[8]; } value;
    value.s.f_18[5].f_0 = 40;
    value.s.f_98[6] = 9;
    if (tree_member(&value.s, 5) != 9) return 1;
    if (value.s.f_10 != 1 || value.s.f_18[5].f_0 != 41 || value.s.f_18[5].f_2 != 7) return 2;
    return value.s.f_98[5] != 3;
}
"#,
    );
}

#[test]
fn a_field_read_through_is_a_pointer_and_one_read_signed_is_signed() {
    // char *text = s->text; int n = s->count; if (n < 0) return 0; return text[n].
    let (text, count) = (VARIABLE_BASE, VARIABLE_BASE + 1);
    let mut ir = pointer_function(vec![
        assign(text, load(at(7, 8), 8, false)),
        Stmt::assign(
            RegRef {
                index: count,
                width: 32,
            },
            load(at(7, 0x14), 4, false),
        ),
        Stmt::brif(
            vlk_ir::ir::Cond::Lt,
            Expr::reg(count, 32),
            Expr::number(0),
            2,
        ),
    ]);
    let read = load(
        Expr::bin(
            BinOp::Add,
            Expr::reg(text, 64),
            Expr::SignExtend {
                value: Box::new(Expr::reg(count, 32)),
                width: 4,
            },
        ),
        1,
        false,
    );
    for (start, value) in [(1, read), (2, Expr::number(0))] {
        ir.code.blocks.push(vlk_ir::ir::Block {
            start,
            stmts: vec![Stmt::ret(value)],
        });
    }
    ir.name = Some("read_through".into());
    ir.declaration.ret_type = CType::U64;
    recover(&mut ir);
    let code = vlk_render::render::render(&ir, &[], &Default::default(), &[]);
    assert!(code.contains("uint8_t *f_8;"), "{code}");
    assert!(code.contains("int32_t f_14;"), "{code}");
    compile_and_run(
        "read_through",
        &code,
        r#"
int main(void) {
    static uint8_t bytes[] = {5, 6, 7};
    struct read_through_a0 value = {0};
    value.f_8 = bytes;
    value.f_14 = 2;
    if (read_through(&value) != 7) return 1;
    value.f_14 = -1;
    return read_through(&value) != 0;
}
"#,
    );
}
