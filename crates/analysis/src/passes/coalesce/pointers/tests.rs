use super::*;
use crate::testing::assign;
use vlk_arch::arch::RegisterIndex;
use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, Call, RegRef, Stmt};
use vlk_types::types::{Access, Convention, Param, Structure};

const FIRST: RegisterIndex = VARIABLE_BASE;
const SECOND: RegisterIndex = VARIABLE_BASE + 1;

fn store(index: RegisterIndex, width: u8) -> Stmt {
    Stmt::store(Expr::reg(index, 64), Expr::number(7), width)
}

fn pointers() -> FunctionIr {
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            assign(
                FIRST,
                Expr::bin(BinOp::Add, Expr::reg(0, 64), Expr::number(8)),
            ),
            store(FIRST, 8),
            assign(
                SECOND,
                Expr::bin(BinOp::Add, Expr::reg(1, 64), Expr::number(16)),
            ),
            assign(
                SECOND,
                Expr::bin(BinOp::Add, Expr::reg(SECOND, 64), Expr::number(8)),
            ),
            store(SECOND, 8),
            Stmt::ret(Expr::number(0)),
        ],
    );
    ir.declaration.params = ["src", "dst"]
        .into_iter()
        .enumerate()
        .map(|(index, name)| {
            Param::new(
                index as RegisterIndex,
                name.to_owned(),
                CType::pointer_to(CType::int(1, false)),
            )
        })
        .collect();
    ir.code.variable_registers = [(FIRST, 9), (SECOND, 9)].into_iter().collect();
    ir
}

fn call(args: Option<Vec<Expr>>) -> Stmt {
    Stmt::from(Call {
        args,
        floats_named: true,
        ..Call::to(0x1000, Convention::Aapcs64)
    })
}

fn assert_separate(mut ir: FunctionIr) {
    let before = vlk_render::render::render(&ir, &[], &Default::default(), &[]);
    let origins = ir.code.variable_registers.clone();
    reuse_pointers(&mut ir);
    assert_eq!(
        vlk_render::render::render(&ir, &[], &Default::default(), &[]),
        before
    );
    assert!(
        before.contains("v2") || before.contains("result"),
        "{before}"
    );
    assert_eq!(ir.code.variable_registers, origins);
}

#[test]
fn disjoint_pointers_share_structuring_names_and_print_separately() {
    let mut ir = pointers();
    ir.types.pointer_values = vec![FIRST, SECOND];
    ir.types
        .value_types
        .insert(SECOND, CType::pointer_to(CType::U64));
    ir.types.accesses.push(Access {
        register: SECOND,
        fields: vec![(0, CType::U64)],
    });
    ir.types.structures.push(Structure {
        name: "unused".to_owned(),
        fields: vec![(0, CType::U64)],
        size: Some(8),
        elements: vec![SECOND],
        names: Default::default(),
    });
    // A recovered array type applies equally to both lifetimes.
    ir.types.structures[0].elements.push(FIRST);
    reuse_pointers(&mut ir);
    let text = vlk_render::render::render(&ir, &[], &Default::default(), &[]);
    assert!(text.contains("uint64_t *v2 ="), "{text}");
    assert_eq!(ir.code.variable_registers.len(), 1);
    assert!(!ir.types.value_types.contains_key(&SECOND));
    assert_eq!(ir.types.pointer_values, [FIRST]);
    assert_eq!(ir.types.accesses[0].register, FIRST);
    assert_eq!(ir.types.structures[0].elements, [FIRST]);

    let mut scalar = pointers();
    reuse_pointers(&mut scalar);
    let text = vlk_render::render::render(&scalar, &[], &Default::default(), &[]);
    assert!(text.contains("uint64_t *v1 ="), "{text}");
    assert!(text.contains("uint64_t *v2 ="), "{text}");
    assert!(text.contains("++v2;"), "{text}");
}

#[test]
fn simultaneous_pointer_values_stay_separate() {
    let mut ir = pointers();
    ir.code.blocks[0].stmts.insert(5, store(FIRST, 8));
    assert_separate(ir);
}

#[test]
fn different_element_widths_and_integer_values_stay_separate() {
    let mut ir = pointers();
    ir.code.blocks[0].stmts[4] = store(SECOND, 1);
    assert_separate(ir);
    let mut ir = pointers();
    ir.code.blocks[0].stmts[5] = Stmt::ret(Expr::bin(
        BinOp::Mul,
        Expr::reg(SECOND, 64),
        Expr::number(2),
    ));
    assert_separate(ir);
}

#[test]
fn different_structure_layouts_stay_separate() {
    let mut ir = pointers();
    for (variable, name, size) in [(FIRST, "small", 8), (SECOND, "large", 16)] {
        ir.types.structures.push(Structure {
            name: name.to_owned(),
            fields: vec![(0, CType::U64)],
            size: Some(size),
            elements: vec![variable],
            names: Default::default(),
        });
    }
    assert_separate(ir);
}

#[test]
fn different_origins_and_unknown_layouts_stay_separate() {
    let mut ir = pointers();
    ir.code.variable_registers.insert(FIRST, 10);
    assert_separate(ir);
    let mut ir = pointers();
    ir.code.blocks[0].stmts[1] = assign(FIRST, Expr::reg(0, 64));
    ir.code.blocks[0].stmts[4] = assign(SECOND, Expr::reg(1, 64));
    ir.types.pointer_values = vec![FIRST, SECOND];
    assert_separate(ir);
}

#[test]
fn partial_writes_and_reads_stay_separate() {
    for width in [8, 16, 32] {
        let mut ir = pointers();
        if let StmtKind::Assign { dest, .. } = &mut ir.code.blocks[0].stmts[2].kind {
            dest.width = width;
        }
        assert_separate(ir);
        let mut ir = pointers();
        ir.code.blocks[0].stmts[5] = Stmt::ret(Expr::reg(SECOND, width));
        assert_separate(ir);
    }
}

#[test]
fn full_width_masks_and_merges_cannot_reuse_declared_structure_pointers() {
    for mask in [0xff, 0xff00, 0xffff, 0xffff_ffff] {
        let mut ir = pointers();
        ir.isa = Isa::X86_64;
        let ty = CType::pointer_to(CType::Named("struct item".to_owned()));
        ir.types.structures.push(Structure {
            name: "item".to_owned(),
            fields: vec![(0, CType::U64)],
            size: Some(8),
            elements: Vec::new(),
            names: Default::default(),
        });
        ir.types.value_types = [(FIRST, ty.clone()), (SECOND, ty)].into_iter().collect();
        let value = if mask == 0xffff_ffff {
            Expr::bin(BinOp::And, Expr::reg(SECOND, 64), Expr::number(mask))
        } else {
            Expr::bin(
                BinOp::Or,
                Expr::bin(BinOp::And, Expr::reg(SECOND, 64), Expr::number(!mask)),
                Expr::number(mask),
            )
        };
        ir.code.blocks[0].stmts[3] = assign(SECOND, value);
        let types = crate::types::variables::types(&ir);
        assert_eq!(types[&FIRST], types[&SECOND]);
        assert!(types[&SECOND].is_pointer());
        assert_separate(ir);
    }
}

#[test]
fn call_arguments_results_and_implicit_reads_stay_separate() {
    let mut ir = pointers();
    ir.code.blocks[0]
        .stmts
        .insert(2, call(Some(vec![Expr::reg(FIRST, 64)])));
    assert_separate(ir);
    let mut ir = pointers();
    ir.code.variable_registers = [(FIRST, 0), (SECOND, 0)].into_iter().collect();
    ir.code.blocks[0].stmts.insert(2, call(None));
    assert_separate(ir);
    let mut ir = pointers();
    let mut result = call(Some(Vec::new()));
    if let Some(Call { outputs, .. }) = result.call_mut() {
        outputs.push(vlk_ir::ir::CallOutput {
            register: 9,
            dest: RegRef::new(SECOND, 64),
        });
    }
    ir.code.blocks[0].stmts[2] = result;
    assert_separate(ir);
}

#[test]
fn exception_edges_and_unknown_control_flow_prevent_reuse() {
    for pad in [0x20, 0x100] {
        let mut ir = pointers();
        ir.code.blocks[0].stmts.insert(2, call(Some(Vec::new())));
        ir.code.blocks.push(vlk_ir::ir::Block {
            start: 0x20,
            stmts: vec![store(FIRST, 8), Stmt::ret(Expr::number(0))],
        });
        ir.code.landing_pads.push((pad, vec![(0, 0x10)]));
        assert_separate(ir);
    }
    let mut ir = pointers();
    ir.code.blocks[0].stmts[5] = Stmt::jump(Expr::reg(1, 64));
    assert_separate(ir);
}

#[test]
fn entry_values_cannot_be_joined_even_through_a_non_entry_leader() {
    let mut ir = pointers();
    ir.code.blocks[0]
        .stmts
        .splice(0..0, [store(FIRST, 8), store(SECOND, 8)]);
    assert_separate(ir);
    let entry = [SECOND, SECOND + 1].into_iter().collect();
    let mut groups = Groups::new(FxHashMap::default(), entry);
    assert!(groups.join(FIRST, SECOND));
    assert!(!groups.join(FIRST, SECOND + 1));
}

#[test]
fn a_group_interferes_with_what_each_of_its_variables_does() {
    let (third, fourth) = (SECOND + 1, SECOND + 2);
    let pairs = [(SECOND, third), (third, SECOND)];
    let interferes = pairs.map(|(one, other)| (one, [other].into_iter().collect()));
    let mut groups = Groups::new(interferes.into_iter().collect(), Default::default());
    assert!(groups.join(FIRST, SECOND));
    assert!(groups.join(third, fourth));
    assert!(!groups.join(FIRST, fourth));
    assert!(!groups.join(fourth, FIRST));
}
