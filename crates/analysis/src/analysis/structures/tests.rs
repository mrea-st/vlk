mod members;
mod typed;

use crate::testing::assign;
use vlk_arch::arch::RegisterIndex;
use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, Call, Expr, FunctionIr, RegRef, Stmt, StmtKind, VARIABLE_BASE};
use vlk_types::types::{CType, Param};

/// An address at which the images of these tests hold something.
const TABLE: u64 = 0x40_2000;

fn recover(ir: &mut FunctionIr) {
    let prefix = vlk_types::types::structure_prefix(ir.name.as_deref(), ir.addr);
    super::recover(ir, &prefix, &|at| at == TABLE);
}

fn store(offset: u64, width: u8) -> Stmt {
    Stmt::store(
        Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::number(offset)),
        Expr::number(0),
        width,
    )
}

fn load(addr: Expr, width: u8, signed: bool) -> Expr {
    Expr::Load {
        addr: Box::new(addr),
        width,
        signed,
    }
}

fn element(base: Expr, index: Expr, scale: u64, offset: u64) -> Expr {
    Expr::bin(
        BinOp::Add,
        Expr::bin(
            BinOp::Add,
            base,
            Expr::bin(BinOp::Mul, index, Expr::number(scale)),
        ),
        Expr::number(offset),
    )
}

fn pointer_and_index() -> Vec<Param> {
    let mut params = pointer_function(Vec::new()).declaration.params;
    params.push(Param::new(6, "a1", CType::U64));
    params
}

fn pointer_function(stmts: Vec<Stmt>) -> FunctionIr {
    let mut ir = FunctionIr::single_block(Isa::X86_64, stmts);
    ir.declaration.params = vec![Param::new(7, "a0", CType::pointer_to(CType::U32))];
    ir
}

#[test]
fn a_pointer_variable_accessed_at_fixed_offsets_points_at_a_structure() {
    // v1 = *a0; v2 = *(a0 + 8); v1->0 = 0; v1->8 = 0; v2->0 = 0; v2->8 = 0.
    let (v1, v2) = (VARIABLE_BASE, VARIABLE_BASE + 1);
    let put = |base: RegisterIndex, offset: u64| {
        Stmt::store(
            Expr::bin(BinOp::Add, Expr::reg(base, 64), Expr::number(offset)),
            Expr::number(0),
            8,
        )
    };
    let mut ir = pointer_function(vec![
        assign(v1, load(Expr::reg(7, 64), 8, false)),
        assign(
            v2,
            load(
                Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::number(8)),
                8,
                false,
            ),
        ),
        put(v1, 0),
        put(v1, 8),
        put(v2, 0),
        put(v2, 8),
    ]);
    recover(&mut ir);
    let given = |variable| ir.types.value_types.get(&variable).map(ToString::to_string);
    assert_eq!(given(v1), given(v2));
    assert!(
        given(v1).is_some_and(|ty| ty.starts_with("struct ")),
        "{:?}",
        given(v1)
    );
    assert_eq!(ir.types.structures.len(), 1);
}

#[test]
fn atomic_fields_contribute_to_layout_without_moving_loads() {
    use vlk_ir::ir::{AtomicOp, MachineInstruction, Ordering};

    for base in [7, VARIABLE_BASE] {
        let mut stmts = Vec::new();
        if base != 7 {
            stmts.push(assign(base, load(Expr::reg(7, 64), 8, false)));
        }
        stmts.push(assign(
            VARIABLE_BASE + 2,
            load(
                Expr::bin(BinOp::Add, Expr::reg(base, 64), Expr::number(8)),
                8,
                false,
            ),
        ));
        stmts.push(Stmt::machine(
            MachineInstruction::Atomic {
                op: AtomicOp::Add,
                width: 8,
                ordering: Ordering::SeqCst,
            },
            vec![Expr::reg(base, 64), Expr::number(1)],
            vec![RegRef::new(VARIABLE_BASE + 1, 64)],
        ));
        stmts.push(Stmt::ret(Expr::reg(VARIABLE_BASE + 2, 64)));
        let mut ir = pointer_function(stmts);
        let original = ir.code.blocks.clone();
        recover(&mut ir);
        assert_eq!(format!("{:?}", ir.code.blocks), format!("{original:?}"));
        assert!(
            ir.types
                .structures
                .iter()
                .any(|s| s.fields == vec![(0, CType::U64), (8, CType::U64)])
        );
        let code = vlk_render::render::render(&ir, &[], &Default::default(), &[]);
        assert!(code.contains("->f_8"), "{code}");
        assert!(code.contains("__atomic_fetch_add(&"), "{code}");
        assert!(code.contains("->f_0, 0x1, __ATOMIC_SEQ_CST)"), "{code}");
    }
}

#[test]
fn overlapping_atomic_fields_refuse_structure_layout() {
    use vlk_ir::ir::{AtomicOp, MachineInstruction, Ordering};

    let mut ir = pointer_function(vec![
        store(4, 8),
        Stmt::machine(
            MachineInstruction::Atomic {
                op: AtomicOp::Add,
                width: 8,
                ordering: Ordering::Relaxed,
            },
            vec![Expr::reg(7, 64), Expr::number(1)],
            Vec::new(),
        ),
    ]);
    recover(&mut ir);
    assert!(ir.types.structures.is_empty());
}

#[test]
fn fields_at_fixed_offsets_make_a_structure() {
    let mut ir = pointer_function(vec![store(0, 4), store(8, 8)]);
    recover(&mut ir);
    assert_eq!(ir.declaration.params[0].ty.to_string(), "struct sub_0_a0 *");
    assert_eq!(
        ir.types.structures[0].fields,
        vec![(0, CType::U32), (8, CType::U64)]
    );
    assert_eq!(ir.types.structures[0].size, None);
}

#[test]
fn overlapping_fields_make_no_structure() {
    let mut ir = pointer_function(vec![store(0, 8), store(4, 4)]);
    recover(&mut ir);
    assert!(ir.types.structures.is_empty());
    assert_eq!(ir.declaration.params[0].ty, CType::pointer_to(CType::U32));
}

#[test]
fn fields_at_a_scaled_index_make_an_array_of_structures() {
    let mut ir = pointer_function(vec![
        Stmt::store(
            element(Expr::reg(7, 64), Expr::reg(6, 64), 0x10, 0),
            Expr::number(0),
            8,
        ),
        Stmt::ret(load(
            element(Expr::reg(7, 64), Expr::reg(6, 64), 0x10, 0xc),
            2,
            true,
        )),
    ]);
    recover(&mut ir);
    assert_eq!(ir.declaration.params[0].ty.to_string(), "struct sub_0_a0 *");
    let structure = &ir.types.structures[0];
    assert_eq!(structure.size, Some(0x10));
    assert_eq!(
        structure.fields,
        vec![
            (0, CType::U64),
            (
                0xc,
                CType::Int {
                    bytes: 2,
                    signed: true
                }
            )
        ]
    );
}

#[test]
fn pointers_stepping_through_the_array_place_their_fields() {
    // v1 = a0 + i * 0x18 + 0x10, stepped by whole elements; v2 points
    // at the start of one.
    let (v1, v2) = (VARIABLE_BASE, VARIABLE_BASE + 1);
    let mut ir = pointer_function(vec![
        assign(v1, element(Expr::reg(7, 64), Expr::reg(6, 64), 0x18, 0x10)),
        assign(
            v2,
            Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::number(0x30)),
        ),
        assign(
            0,
            Expr::bin(
                BinOp::Add,
                load(
                    Expr::bin(BinOp::Sub, Expr::reg(v1, 64), Expr::number(8)),
                    8,
                    false,
                ),
                load(Expr::reg(v1, 64), 2, true),
            ),
        ),
        assign(
            v1,
            Expr::bin(BinOp::Add, Expr::reg(v1, 64), Expr::number(0x18)),
        ),
        Stmt::store(
            Expr::bin(BinOp::Add, Expr::reg(v2, 64), Expr::number(8)),
            Expr::number(0),
            8,
        ),
        Stmt::ret(Expr::reg(0, 64)),
    ]);
    recover(&mut ir);
    let structure = &ir.types.structures[0];
    assert_eq!(structure.size, Some(0x18));
    assert_eq!(
        structure.fields,
        vec![
            (8, CType::U64),
            (
                0x10,
                CType::Int {
                    bytes: 2,
                    signed: true
                }
            )
        ]
    );
    assert_eq!(structure.elements, vec![v1, v2]);
}

#[test]
fn a_parameter_kept_on_the_stack_is_indexed_through_its_slot() {
    let slot = Expr::bin(
        BinOp::Add,
        Expr::reg(4, 64),
        Expr::number(0xffff_ffff_ffff_fff8),
    );
    let kept = || load(slot.clone(), 8, false);
    let mut ir = pointer_function(vec![
        Stmt::store(slot.clone(), Expr::reg(7, 64), 8),
        Stmt::store(
            element(kept(), Expr::reg(6, 64), 0xc, 0),
            Expr::number(0),
            4,
        ),
        Stmt::store(
            element(kept(), Expr::reg(6, 64), 0xc, 8),
            Expr::number(0),
            4,
        ),
    ]);
    recover(&mut ir);
    assert_eq!(ir.types.structures[0].size, Some(0xc));
    assert_eq!(
        ir.types.structures[0].fields,
        vec![(0, CType::U32), (8, CType::U32)]
    );
}

fn stepping(widths: &[u8], step: u64) -> FunctionIr {
    let pointer = VARIABLE_BASE;
    let mut stmts = vec![assign(pointer, Expr::reg(7, 64))];
    let mut offset = 0;
    for width in widths {
        stmts.push(assign(
            VARIABLE_BASE + 1 + offset as RegisterIndex,
            load(
                Expr::bin(BinOp::Add, Expr::reg(pointer, 64), Expr::number(offset)),
                *width,
                false,
            ),
        ));
        offset += 8;
    }
    stmts.push(assign(
        pointer,
        Expr::bin(BinOp::Add, Expr::reg(pointer, 64), Expr::number(step)),
    ));
    pointer_function(stmts)
}

#[test]
fn a_pointer_stepped_in_a_loop_takes_the_size_of_one_element() {
    let rows: [(&str, &[u8], u64, Option<u64>); 3] = [
        ("two elements a turn", &[8, 4, 8, 4], 0x20, Some(0x10)),
        ("words copied", &[8, 8, 8, 8], 0x20, None),
        ("unread fields", &[4, 4], 0x18, Some(0x18)),
    ];
    for (name, widths, step, size) in rows {
        let mut ir = stepping(widths, step);
        recover(&mut ir);
        assert_eq!(
            ir.types.structures.first().map(|layout| layout.size),
            size.map(Some),
            "{name}"
        );
    }
}

#[test]
fn an_index_scaled_in_a_register_of_its_own_is_put_back() {
    let scaled = VARIABLE_BASE;
    let at = |offset: u64| {
        Expr::bin(
            BinOp::Add,
            Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::reg(scaled, 64)),
            Expr::number(offset),
        )
    };
    let mut ir = pointer_function(vec![
        assign(
            scaled,
            Expr::bin(BinOp::Shl, Expr::reg(6, 64), Expr::number(4)),
        ),
        Stmt::store(at(0), Expr::number(0), 8),
        Stmt::ret(load(at(8), 4, false)),
    ]);
    recover(&mut ir);
    assert_eq!(ir.types.structures[0].size, Some(0x10));
    let stmts = &ir.code.blocks[0].stmts;
    assert_eq!(stmts.len(), 2, "{stmts:?}");
    assert!(matches!(
        &stmts[0].kind,
        StmtKind::Store { addr, .. }
            if *addr == element(Expr::reg(7, 64), Expr::reg(6, 64), 0x10, 0)
    ));
}

#[test]
fn an_index_scaled_before_a_call_is_put_back_after_it() {
    // v = a1 << 4; f(); then, in the next block, a0[v].0 = 0; a0[v].8 = 0
    let scaled = VARIABLE_BASE;
    let at = |offset: u64| {
        Expr::bin(
            BinOp::Add,
            Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::reg(scaled, 64)),
            Expr::number(offset),
        )
    };
    let call = Stmt::from(vlk_ir::ir::Call {
        target: Some(0x1000),
        args: Some(Vec::new()),
        ..vlk_ir::ir::Call::new(
            vlk_types::types::CallKind::Invoke,
            vlk_types::types::Convention::SysV,
        )
    });
    let mut ir = crate::testing::function(
        Isa::X86_64,
        vec![
            vec![
                assign(
                    scaled,
                    Expr::bin(BinOp::Shl, Expr::reg(6, 64), Expr::number(4)),
                ),
                call,
            ],
            vec![
                Stmt::store(at(0), Expr::number(0), 8),
                Stmt::store(at(8), Expr::number(0), 4),
                Stmt::ret(Expr::number(0)),
            ],
        ],
    );
    ir.declaration.params = pointer_and_index();
    recover(&mut ir);
    let StmtKind::Store { addr, .. } = &ir.code.blocks[1].stmts[0].kind else {
        panic!("a store");
    };
    assert_eq!(*addr, element(Expr::reg(7, 64), Expr::reg(6, 64), 0x10, 0));
}

#[test]
fn a_parameter_that_takes_another_pointer_later_is_no_copy_of_it() {
    // a1 = a0; a0->0 = 0
    let mut ir = pointer_function(vec![
        assign(6, Expr::reg(7, 64)),
        Stmt::store(Expr::reg(7, 64), Expr::number(0), 8),
        Stmt::ret(Expr::number(0)),
    ]);
    let source = |ir: &FunctionIr| {
        super::Copies::of(ir, &crate::types::declared_pointers::FrameSlots::of(ir))
            .copied_from(6, |_| true)
    };
    assert_eq!(source(&ir), 7);
    ir.declaration.params = pointer_and_index();
    assert_eq!(source(&ir), 6);
}

#[test]
fn an_index_scaled_before_its_register_takes_the_next_one_stays() {
    // v = a1 << 4; a1 = *a2; then, in the next block, a0[v].0 = 0; a0[v].8 = 0
    let scaled = VARIABLE_BASE;
    let at = |offset: u64| {
        Expr::bin(
            BinOp::Add,
            Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::reg(scaled, 64)),
            Expr::number(offset),
        )
    };
    let mut ir = crate::testing::function(
        Isa::X86_64,
        vec![
            vec![
                assign(
                    scaled,
                    Expr::bin(BinOp::Shl, Expr::reg(6, 64), Expr::number(4)),
                ),
                assign(6, load(Expr::reg(2, 64), 8, false)),
            ],
            vec![
                Stmt::store(at(0), Expr::number(0), 8),
                Stmt::store(at(8), Expr::reg(6, 32), 4),
                Stmt::ret(Expr::number(0)),
            ],
        ],
    );
    ir.declaration.params = pointer_and_index();
    recover(&mut ir);
    assert_eq!(ir.code.blocks[0].stmts.len(), 2);
    let StmtKind::Store { addr, .. } = &ir.code.blocks[1].stmts[0].kind else {
        panic!("a store");
    };
    assert!(vlk_ir::ir::visit::reads_register(addr, scaled), "{addr:?}");
}

#[test]
fn an_integer_only_offset_points_into_an_array() {
    let element = VARIABLE_BASE;
    let mut ir = pointer_function(vec![
        assign(
            element,
            Expr::bin(
                BinOp::Add,
                Expr::bin(BinOp::Mul, Expr::reg(6, 64), Expr::number(0xc)),
                Expr::reg(7, 64),
            ),
        ),
        Stmt::store(Expr::reg(element, 64), Expr::number(0), 4),
        Stmt::store(
            Expr::bin(BinOp::Add, Expr::reg(element, 64), Expr::number(8)),
            Expr::number(0),
            4,
        ),
        Stmt::ret(Expr::reg(7, 64)),
    ]);
    ir.declaration.params[0].ty = CType::I64;
    recover(&mut ir);
    assert_eq!(ir.declaration.params[0].ty.to_string(), "struct sub_0_a0 *");
    assert_eq!(ir.types.structures[0].size, Some(0xc));
    assert_eq!(ir.types.structures[0].elements, vec![element]);
}

#[test]
fn an_integer_computed_with_is_no_pointer() {
    let mut ir = pointer_function(vec![
        Stmt::store(
            element(Expr::reg(7, 64), Expr::reg(6, 64), 0x10, 0),
            Expr::number(0),
            8,
        ),
        Stmt::store(
            element(Expr::reg(7, 64), Expr::reg(6, 64), 0x10, 8),
            Expr::number(0),
            8,
        ),
        Stmt::ret(Expr::bin(BinOp::Mul, Expr::reg(7, 64), Expr::number(3))),
    ]);
    ir.declaration.params[0].ty = CType::I64;
    recover(&mut ir);
    assert!(ir.types.structures.is_empty());
    assert_eq!(ir.declaration.params[0].ty, CType::I64);
}

#[test]
fn fields_c_would_place_elsewhere_make_no_array() {
    // A 4-byte field at offset 2 would be padded to offset 4 in C.
    let mut ir = pointer_function(vec![
        Stmt::store(
            element(Expr::reg(7, 64), Expr::reg(6, 64), 8, 0),
            Expr::number(0),
            2,
        ),
        Stmt::store(
            element(Expr::reg(7, 64), Expr::reg(6, 64), 8, 2),
            Expr::number(0),
            4,
        ),
    ]);
    recover(&mut ir);
    assert!(ir.types.structures.is_empty());
}

#[test]
fn a_scalar_array_stays_one() {
    // a0[i] and a0[i + 1] are the same field of a 4-byte element.
    let mut ir = pointer_function(vec![
        Stmt::store(
            element(Expr::reg(7, 64), Expr::reg(6, 64), 4, 0),
            Expr::number(0),
            4,
        ),
        Stmt::store(
            element(Expr::reg(7, 64), Expr::reg(6, 64), 4, 4),
            Expr::number(0),
            4,
        ),
    ]);
    recover(&mut ir);
    assert!(ir.types.structures.is_empty());
    assert_eq!(ir.declaration.params[0].ty, CType::pointer_to(CType::U32));
}

fn frame_slot(offset: u64) -> Expr {
    Expr::bin(
        BinOp::Add,
        Expr::reg(4, 64),
        Expr::number(offset.wrapping_neg()),
    )
}

fn put(addr: Expr, width: u8) -> Stmt {
    Stmt::store(addr, Expr::number(0), width)
}

fn spill(slot: u64, value: Expr) -> Stmt {
    Stmt::store(frame_slot(slot), value, 8)
}

fn at(base: Expr, offset: u64) -> Expr {
    Expr::bin(BinOp::Add, base, Expr::number(offset))
}

#[test]
fn a_parameter_kept_on_the_stack_points_at_a_structure_through_its_slot() {
    // -O0 keeps a0 at [sp-8] and reads each field through a load of the slot.
    let kept = || load(frame_slot(8), 8, false);
    let mut ir = pointer_function(vec![
        spill(8, Expr::reg(7, 64)),
        put(at(kept(), 0x10), 8),
        put(at(kept(), 0xb4), 4),
        put(at(kept(), 0x1730), 2),
    ]);
    recover(&mut ir);
    assert_eq!(ir.declaration.params[0].ty.to_string(), "struct sub_0_a0 *");
    assert_eq!(
        ir.types.structures[0].fields,
        vec![
            (0x10, CType::U64),
            (0xb4, CType::U32),
            (0x1730, CType::int(2, false))
        ]
    );
}

#[test]
fn a_slot_copy_of_the_parameter_is_the_same_pointer() {
    // b = a: the second slot holds a load of the first.
    let mut ir = pointer_function(vec![
        spill(8, Expr::reg(7, 64)),
        spill(0x10, load(frame_slot(8), 8, false)),
        put(at(load(frame_slot(0x10), 8, false), 0), 4),
        put(at(load(frame_slot(0x10), 8, false), 8), 8),
    ]);
    recover(&mut ir);
    assert_eq!(ir.declaration.params[0].ty.to_string(), "struct sub_0_a0 *");
    assert_eq!(ir.types.structures[0].fields.len(), 2);
}

#[test]
fn a_slot_another_value_reaches_holds_no_parameter() {
    // A second whole value: the slot is a variable of its own, a0 untyped.
    let kept = || load(frame_slot(8), 8, false);
    let mut ir = pointer_function(vec![
        spill(8, Expr::reg(7, 64)),
        spill(8, Expr::reg(6, 64)),
        put(at(kept(), 0), 4),
        put(at(kept(), 8), 8),
    ]);
    recover(&mut ir);
    assert_eq!(ir.declaration.params[0].ty, CType::pointer_to(CType::U32));
    assert!(ir.types.slot_types.contains_key(&-8));
}

#[test]
fn a_slot_a_narrower_store_reaches_holds_no_pointer() {
    let other = Stmt::store(frame_slot(4), Expr::number(0), 4);
    let kept = || load(frame_slot(8), 8, false);
    let mut ir = pointer_function(vec![
        spill(8, Expr::reg(7, 64)),
        other,
        put(at(kept(), 0), 4),
        put(at(kept(), 8), 8),
    ]);
    recover(&mut ir);
    assert!(ir.types.structures.is_empty(), "{:?}", ir.types.structures);
}

#[test]
fn a_slot_whose_address_escapes_holds_no_parameter() {
    let kept = || load(frame_slot(8), 8, false);
    let mut ir = pointer_function(vec![
        spill(8, Expr::reg(7, 64)),
        Stmt::from(Call {
            floats_named: true,
            ..Call::to(0x1000, vlk_types::types::Convention::SysV).with_args(vec![frame_slot(8)])
        }),
        put(at(kept(), 0), 4),
        put(at(kept(), 8), 8),
    ]);
    recover(&mut ir);
    assert!(ir.types.structures.is_empty(), "{:?}", ir.types.structures);
}

#[test]
fn indexed_accesses_inside_a_structure_make_an_array_member() {
    // s->count, s->total and s->tree[i].freq: an array of 4-byte elements at 0xd4,
    // each with a 2-byte field at its start.
    let mut ir = pointer_function(vec![
        put(at(Expr::reg(7, 64), 0x60), 8),
        put(at(Expr::reg(7, 64), 0xb4), 4),
        put(element(Expr::reg(7, 64), Expr::reg(6, 64), 4, 0xd4), 2),
    ]);
    recover(&mut ir);
    let [element, outer] = ir.types.structures.as_slice() else {
        panic!("{:?}", ir.types.structures);
    };
    assert_eq!(element.name, format!("{}_ed4", outer.name));
    assert_eq!(element.fields, vec![(0, CType::int(2, false))]);
    assert_eq!(element.size, Some(4));
    assert_eq!(
        outer.fields,
        vec![
            (0x60, CType::U64),
            (0xb4, CType::U32),
            (
                0xd4,
                CType::Array(Box::new(CType::Named(format!("struct {}", element.name))))
            ),
        ]
    );
    assert_eq!(outer.size, None);
}

#[test]
fn indexed_and_fixed_accesses_of_one_width_stay_an_array_of_scalars() {
    // a[0], a[1] and a[i]: elements of one array, no members.
    let mut ir = pointer_function(vec![
        put(Expr::reg(7, 64), 4),
        put(at(Expr::reg(7, 64), 4), 4),
        put(element(Expr::reg(7, 64), Expr::reg(6, 64), 4, 0), 4),
    ]);
    recover(&mut ir);
    assert!(ir.types.structures.is_empty(), "{:?}", ir.types.structures);
    assert_eq!(ir.declaration.params[0].ty, CType::pointer_to(CType::U32));
}

#[test]
fn an_array_read_several_elements_at_a_time_is_no_structure() {
    let made = |stmts: Vec<Stmt>| {
        let mut ir = pointer_function(stmts);
        recover(&mut ir);
        !ir.types.structures.is_empty()
    };
    let fixed = |offset: u64, width: u8| put(at(Expr::reg(7, 64), offset), width);
    let indexed = |offset: u64, width: u8| {
        put(
            element(Expr::reg(7, 64), Expr::reg(6, 64), 1, offset),
            width,
        )
    };
    assert!(!made(vec![fixed(0, 2), fixed(2, 2), indexed(0, 1)]));
    assert!(!made(vec![indexed(0, 1), indexed(0, 2), indexed(2, 2)]));
    // Bytes past the fields, bytes before them, and fields of several widths.
    assert!(made(vec![fixed(0, 4), fixed(4, 4), indexed(8, 1)]));
    assert!(made(vec![fixed(16, 4), fixed(20, 4), indexed(0, 1)]));
    assert!(made(vec![fixed(0, 8), fixed(8, 4), indexed(0, 1)]));
}

#[test]
fn a_slot_holding_a_loaded_pointer_points_at_a_structure() {
    // s = a0->state at -O0: the slot holds a loaded pointer, read at fixed offsets.
    let state = || load(frame_slot(0x10), 8, false);
    let mut ir = pointer_function(vec![
        spill(0x10, load(at(Expr::reg(7, 64), 0x38), 8, false)),
        put(at(state(), 0), 8),
        put(at(state(), 8), 4),
    ]);
    recover(&mut ir);
    let ty = &ir.types.slot_types[&-0x10];
    let name = &ir
        .types
        .structures
        .iter()
        .find(|known| CType::pointer_to(CType::Named(format!("struct {}", known.name))) == *ty)
        .expect("the slot's structure")
        .fields;
    assert_eq!(*name, vec![(0, CType::U64), (8, CType::U32)]);
}

#[test]
fn a_stepped_slot_pointer_gets_no_structure() {
    // p += 16 may walk an array: its fields are no members of one structure.
    let p = || load(frame_slot(0x10), 8, false);
    let mut ir = pointer_function(vec![
        spill(0x10, load(at(Expr::reg(7, 64), 0x38), 8, false)),
        put(at(p(), 0), 8),
        put(at(p(), 8), 4),
        spill(0x10, at(p(), 16)),
    ]);
    recover(&mut ir);
    assert!(ir.types.slot_types.is_empty());
}

#[test]
fn an_index_scaled_elsewhere_keeps_an_array_of_scalars() {
    // a0[0], a0[2] and *(a0 + byte_offset): the offset may be any multiple of 8.
    let mut ir = pointer_function(vec![
        put(Expr::reg(7, 64), 8),
        put(at(Expr::reg(7, 64), 0x10), 8),
        put(Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::reg(6, 64)), 8),
    ]);
    recover(&mut ir);
    assert!(ir.types.structures.is_empty(), "{:?}", ir.types.structures);
}

#[test]
fn a_constant_inside_a_scaled_index_moves_the_array() {
    // s->len; s->heap[n + 1]; s->heap[n] with heap at 0xbc0: (n + 0x2f0) * 4.
    let heap = |extra: u64| {
        Expr::bin(
            BinOp::Add,
            Expr::reg(7, 64),
            Expr::bin(
                BinOp::Mul,
                Expr::bin(BinOp::Add, Expr::reg(6, 64), Expr::number(0x2f0 + extra)),
                Expr::number(4),
            ),
        )
    };
    let mut ir = pointer_function(vec![
        put(at(Expr::reg(7, 64), 0x10), 8),
        put(heap(0), 4),
        put(heap(1), 4),
    ]);
    recover(&mut ir);
    assert_eq!(
        ir.types.structures[0].fields,
        vec![
            (0x10, CType::U64),
            (0xbc0, CType::Array(Box::new(CType::U32)))
        ]
    );
}

#[test]
fn a_fixed_access_past_the_first_element_is_a_member_of_its_own() {
    // s->len; s->tree[i].freq; s->tree[0].len; s->tree[3].freq, which nothing tells
    // from a member after the array and so bounds it; s->total.
    let mut ir = pointer_function(vec![
        put(at(Expr::reg(7, 64), 0x10), 8),
        put(element(Expr::reg(7, 64), Expr::reg(6, 64), 4, 0x18), 2),
        assign(VARIABLE_BASE, load(at(Expr::reg(7, 64), 0x1a), 2, false)),
        put(at(Expr::reg(7, 64), 0x18 + 12), 2),
        put(at(Expr::reg(7, 64), 0x40), 4),
        Stmt::ret(Expr::reg(VARIABLE_BASE, 64)),
    ]);
    ir.declaration.ret_type = CType::U64;
    recover(&mut ir);
    let [element, outer] = ir.types.structures.as_slice() else {
        panic!("{:?}", ir.types.structures);
    };
    assert_eq!(
        element.fields,
        vec![(0, CType::int(2, false)), (2, CType::int(2, false))]
    );
    let text = vlk_render::render::render(&ir, &[], &Default::default(), &[]);
    assert!(
        text.contains(&format!("struct {}_e18 f_18[3];", outer.name)),
        "{text}"
    );
    assert!(!text.contains("gap_0x1c"), "{text}");
    assert!(text.contains("uint16_t f_24;"), "{text}");
    assert!(text.contains("a0->f_18[0].f_2"), "{text}");
    assert!(text.contains("a0->f_24 = 0;"), "{text}");
}

#[test]
fn an_access_reaching_past_the_next_member_makes_no_array() {
    // s->len; s->tree[i] and s->tree[i + 3] with stride 4 from 0x18, but a member at
    // 0x20 leaves room for two elements only.
    let mut ir = pointer_function(vec![
        put(at(Expr::reg(7, 64), 0x10), 8),
        put(element(Expr::reg(7, 64), Expr::reg(6, 64), 4, 0x18), 2),
        put(element(Expr::reg(7, 64), Expr::reg(6, 64), 4, 0x24), 2),
        put(at(Expr::reg(7, 64), 0x20), 2),
    ]);
    recover(&mut ir);
    assert!(
        ir.types.structures.iter().all(|structure| structure
            .fields
            .iter()
            .all(|(_, ty)| !matches!(ty, CType::Array(_)))),
        "{:?}",
        ir.types.structures
    );
}

#[test]
fn a_constant_an_index_register_adds_moves_the_array() {
    // k = n + 0x2f0; s->len; s->heap[k - 0x2f0] reads at s + k * 4.
    let k = VARIABLE_BASE;
    let mut ir = pointer_function(vec![
        assign(
            k,
            Expr::bin(BinOp::Add, Expr::reg(6, 64), Expr::number(0x2f0)),
        ),
        put(at(Expr::reg(7, 64), 0x10), 8),
        put(element(Expr::reg(7, 64), Expr::reg(k, 64), 4, 0), 4),
    ]);
    ir.declaration.params.push(Param::new(6, "n", CType::U64));
    recover(&mut ir);
    assert_eq!(
        ir.types.structures[0].fields,
        vec![
            (0x10, CType::U64),
            (0xbc0, CType::Array(Box::new(CType::U32)))
        ]
    );
    let text = vlk_render::render::render(&ir, &[], &Default::default(), &[]);
    assert!(text.contains("a0->f_bc0["), "{text}");
}

#[test]
fn a_field_compared_as_a_signed_number_is_signed() {
    // if (s->balance < 0) ...; s->count, compared unsigned.
    let compare = |cond, offset| {
        Stmt::brif(
            cond,
            load(at(Expr::reg(7, 64), offset), 4, false),
            Expr::number(0),
            1,
        )
    };
    let mut ir = pointer_function(vec![
        compare(vlk_ir::ir::Cond::Lt, 0x8),
        compare(vlk_ir::ir::Cond::Cc, 0xc),
    ]);
    recover(&mut ir);
    assert_eq!(
        ir.types.structures[0].fields,
        vec![(0x8, CType::int(4, true)), (0xc, CType::U32)]
    );
}

#[test]
fn a_field_one_function_reads_as_a_pointer_and_another_as_a_word_is_the_pointer() {
    use super::members::Layout;
    let pointer = CType::pointer_to(CType::int(1, false));
    let as_pointer = Layout::scalars(vec![(0, pointer.clone()), (8, CType::U32)]);
    let as_word = Layout::scalars(vec![(0, CType::U64), (8, CType::U32)]);
    for (one, other) in [(&as_pointer, &as_word), (&as_word, &as_pointer)] {
        let merged = one.merged(other, None, 8).expect("one field read two ways");
        assert_eq!(merged.fields, [(0, pointer.clone()), (8, CType::U32)]);
    }
    let narrow = Layout::scalars(vec![(0, CType::U32)]);
    assert!(as_pointer.merged(&narrow, None, 8).is_none());
}

#[test]
fn a_byte_only_tested_for_bits_is_part_of_a_wider_integer() {
    use super::members::Layout;
    let byte = |offset| Layout::scalars(vec![(offset, CType::int(1, false))]);
    let both = |one: &Layout, other: &Layout| {
        let merged = one.merged(other, None, 8);
        assert_eq!(merged, other.merged(one, None, 8));
        merged
    };
    for (ty, integer) in [
        (CType::U32, true),
        (CType::U64, true),
        (CType::pointer_to(CType::Void), false),
        (CType::Named("float".to_owned()), false),
    ] {
        let wide = Layout::scalars(vec![(8, ty)]);
        let tested = both(&wide, &byte(11).with_tested(vec![11]));
        assert_eq!(tested, integer.then(|| wide.clone()));
        assert_eq!(both(&wide, &byte(11)), None);
    }
    let word = Layout::scalars(vec![(8, CType::U32)]);
    let beside = both(&word, &byte(12).with_tested(vec![12])).expect("fields side by side");
    assert_eq!(beside.fields.len(), 2);
    let tested = both(&byte(11), &byte(11).with_tested(vec![11])).expect("one byte");
    assert_eq!(both(&word, &tested), None);

    let union = Layout::scalars(vec![(8, CType::U32), (9, CType::int(1, false))]);
    let union = union.with_tested(vec![9]);
    for other in [&word, &byte(11).with_tested(vec![11])] {
        assert_eq!(both(&union, other), Some(union.clone()));
    }
}

#[test]
fn on_a_32_bit_target_a_pointer_field_is_one_with_a_word_of_four_bytes() {
    use super::members::Layout;
    let pointer = CType::pointer_to(CType::int(1, false));
    let as_pointer = Layout::scalars(vec![(0, pointer.clone()), (4, CType::U32)]);
    let as_word = Layout::scalars(vec![(0, CType::U32), (4, CType::U32)]);
    for (one, other) in [(&as_pointer, &as_word), (&as_word, &as_pointer)] {
        let merged = one.merged(other, None, 4).expect("one field read two ways");
        assert_eq!(merged.fields, [(0, pointer.clone()), (4, CType::U32)]);
    }
    let wide = Layout::scalars(vec![(0, CType::U64)]);
    assert!(as_pointer.merged(&wide, None, 4).is_none());
}

#[test]
fn a_32_bit_integer_read_at_fixed_offsets_wrapped_to_32_bits_points_at_a_structure() {
    // a0 is an unsigned int; *(a0) = 0; *((a0 + 4) & 0xffffffff) = 0; *((a0 + 16) & 0xffffffff) = 0.
    let wrapped = |offset: u64| {
        Expr::bin(
            BinOp::And,
            Expr::bin(BinOp::Add, Expr::reg(7, 32), Expr::number(offset)),
            Expr::number(0xffff_ffff),
        )
    };
    let put = |addr: Expr| Stmt::store(addr, Expr::number(0), 4);
    let mut ir = FunctionIr::single_block(
        Isa::Mips32,
        vec![put(Expr::reg(7, 32)), put(wrapped(4)), put(wrapped(16))],
    );
    ir.declaration.params = vec![Param::new(7, "a0", CType::U32)];
    recover(&mut ir);
    let [structure] = ir.types.structures.as_slice() else {
        panic!("{:?}", ir.types.structures);
    };
    assert_eq!(
        structure
            .fields
            .iter()
            .map(|(offset, _)| *offset)
            .collect::<Vec<_>>(),
        [0, 4, 16]
    );
    assert_eq!(
        ir.declaration.params[0].ty,
        CType::pointer_to(CType::Named(format!("struct {}", structure.name)))
    );
    // The code keeps the wrap, which the target computes.
    let StmtKind::Store { addr, .. } = &ir.code.blocks[0].stmts[2].kind else {
        unreachable!();
    };
    assert_eq!(*addr, wrapped(16));
}

/// `v1 = a0->next; s = v1; s->a; s->b` with `s` a frame slot the debug information
/// declares as `struct state *`: the pointer stored there and the one loaded back
/// take the declared type rather than a structure of their own.
#[test]
fn a_pointer_kept_in_a_declared_slot_takes_the_declared_type() {
    let sp = vlk_arch::arch::x86::RSP;
    let slot = |offset: i64| Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset as u64));
    let (v1, v2, v3) = (VARIABLE_BASE, VARIABLE_BASE + 1, VARIABLE_BASE + 2);
    let field = |base: RegisterIndex, offset: u64| {
        load(
            Expr::bin(BinOp::Add, Expr::reg(base, 64), Expr::number(offset)),
            4,
            false,
        )
    };
    let mut ir = pointer_function(vec![
        assign(v1, load(Expr::reg(7, 64), 8, false)),
        Stmt::store(slot(-16), Expr::reg(v1, 64), 8),
        assign(v2, load(slot(-16), 8, false)),
        assign(v3, field(v2, 0)),
        assign(v3, field(v2, 4)),
        Stmt::ret(Expr::reg(v3, 64)),
    ]);
    let declared = CType::pointer_to(CType::Named("struct state".into()));
    ir.frame.debug_locals = vec![vlk_types::types::DebugLocal {
        name: "s".to_owned(),
        ty: declared.clone(),
        slot: -16,
        size: 8,
    }];
    ir.types.definitions = vec![vlk_types::types::Definition {
        name: "struct state".to_owned(),
        members: vec!["int a;".to_owned(), "int b;".to_owned()],
        fields: vec!["a".to_owned(), "b".to_owned()],
        contains: Vec::new(),
        size: 8,
        alignment: None,
        compatible_with: Vec::new(),
    }];
    recover(&mut ir);
    assert_eq!(ir.types.value_types.get(&v1), Some(&declared));
    assert_eq!(ir.types.value_types.get(&v2), Some(&declared));
    assert!(ir.types.structures.is_empty());
    assert_eq!(ir.types.slot_types.get(&-16), Some(&declared));
}

#[test]
fn a_variable_read_before_it_is_set_holds_more_than_one_value() {
    // 0: v = *a0; w = *a0, jump 1; 1: *w = u; u = w; jump 1
    let (v, w, u) = (VARIABLE_BASE, VARIABLE_BASE + 1, VARIABLE_BASE + 2);
    let load = || Expr::load(Expr::reg(7, 64), 8);
    let mut ir = crate::testing::function(
        Isa::X86_64,
        vec![
            vec![assign(v, load()), assign(w, load())],
            vec![
                Stmt::store(Expr::reg(w, 64), Expr::reg(u, 64), 8),
                assign(u, Expr::reg(w, 64)),
            ],
        ],
    );
    ir.declaration.params = pointer_function(Vec::new()).declaration.params;
    let start = ir.code.blocks[1].start;
    ir.code.blocks[1].stmts.push(Stmt::branch(start));
    let settings = super::Settings::of(&ir);
    assert!(settings.single(7) && settings.single(v) && settings.single(w));
    assert!(!settings.single(u));
}

/// A layout includes another exactly where merging them gives it again.
#[test]
fn a_layout_includes_what_merging_does_not_change() {
    use super::members::{ArrayMember, Layout};
    let types = [
        CType::int(4, false),
        CType::int(4, true),
        CType::int(8, false),
        CType::pointer_to(CType::Void),
        CType::pointer_to(CType::int(1, false)),
    ];
    let array = |offset: u64, stride: u64, reach: u64, field: Option<(u64, CType)>| ArrayMember {
        offset,
        stride,
        fields: field.into_iter().collect(),
        reach,
    };
    let mut evidence = vec![Layout::default()];
    for ty in &types {
        for offset in [0, 4, 8, 16, 24] {
            evidence.push(Layout::scalars(vec![(offset, ty.clone())]));
        }
        evidence.push(Layout::scalars(vec![(0, ty.clone()), (8, ty.clone())]));
        for (offset, stride, reach) in [(8, 8, 1), (8, 8, 2), (8, 16, 1), (16, 8, 1)] {
            evidence.push(Layout {
                arrays: vec![array(offset, stride, reach, Some((0, ty.clone())))],
                ..Layout::default()
            });
        }
    }
    for offset in [8, 9, 11] {
        let byte = (offset, CType::int(1, false));
        let union = Layout::scalars(vec![(8, CType::U32), byte.clone()]);
        for layout in [Layout::scalars(vec![byte]), union] {
            evidence.push(layout.clone());
            evidence.push(layout.with_tested(vec![offset]));
        }
    }
    let mut included = 0;
    for size in [None, Some(32)] {
        let merged = |one: &Layout, other: &Layout| one.merged(other, size, 8);
        let single: Vec<Layout> = evidence
            .iter()
            .filter_map(|one| merged(&Layout::default(), one))
            .collect();
        let pairs = single
            .iter()
            .flat_map(|one| evidence.iter().filter_map(|other| merged(one, other)));
        for known in pairs {
            for other in &evidence {
                let same = merged(&known, other).as_ref() == Some(&known);
                assert_eq!(known.includes(other, 8), same, "{known:?} and {other:?}");
                included += usize::from(same);
            }
        }
    }
    assert!(included > 0);
}
