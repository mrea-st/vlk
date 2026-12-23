use super::name_addresses;
use crate::passes::dce::dce;
use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, Call, Expr, FunctionIr, RegRef, Stmt, StmtKind, VARIABLE_BASE};

const SP: u16 = 4;
const V1: u16 = VARIABLE_BASE;
const V2: u16 = VARIABLE_BASE + 1;

fn frame(offset: i64) -> Expr {
    Expr::bin(BinOp::Add, Expr::reg(SP, 64), Expr::number(offset as u64))
}

fn assign(index: u16, value: Expr) -> Stmt {
    Stmt::assign(RegRef { index, width: 64 }, value)
}

fn load(addr: Expr) -> Expr {
    Expr::Load {
        addr: Box::new(addr),
        width: 8,
        signed: false,
    }
}

fn store(addr: Expr, value: Expr) -> Stmt {
    Stmt::store(addr, value, 8)
}

fn ret(value: Expr) -> Stmt {
    Stmt::ret(value)
}

#[test]
fn addresses_a_register_carries_become_frame_addresses() {
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            assign(V1, frame(-32)),
            store(
                Expr::bin(BinOp::Add, Expr::reg(V1, 64), Expr::number(8)),
                Expr::number(7),
            ),
            ret(load(frame(-24))),
        ],
    );
    name_addresses(&mut ir);
    dce(&mut ir);
    assert_eq!(
        ir.blocks[0].stmts,
        [store(frame(-24), Expr::number(7)), ret(load(frame(-24)))]
    );
}

#[test]
fn a_spilled_frame_address_is_reloaded_as_the_address() {
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            store(frame(-8), frame(-16)),
            assign(V2, load(load(frame(-8)))),
            ret(Expr::reg(V2, 64)),
        ],
    );
    name_addresses(&mut ir);
    dce(&mut ir);
    assert_eq!(
        ir.blocks[0].stmts,
        [
            store(frame(-8), frame(-16)),
            assign(V2, load(frame(-16))),
            ret(Expr::reg(V2, 64)),
        ]
    );
}

#[test]
fn a_spilled_frame_address_read_in_part_is_a_part_of_the_address() {
    let mut stmts = vec![
        store(frame(-8), frame(-16)),
        assign(
            V2,
            Expr::bin(BinOp::And, load(frame(-8)), Expr::number(0xff)),
        ),
        ret(Expr::reg(V2, 64)),
    ];
    let mut ir = FunctionIr::single_block(Isa::X86_64, stmts.clone());
    name_addresses(&mut ir);
    dce(&mut ir);
    stmts[1] = assign(V2, Expr::bin(BinOp::And, frame(-16), Expr::number(0xff)));
    assert_eq!(ir.blocks[0].stmts, stmts);
}

fn call(args: Vec<Expr>) -> Stmt {
    let convention = vlk_types::types::Convention::SysV;
    Stmt {
        at: None,
        kind: StmtKind::Call(Call {
            target: Some(0x1000),
            args: Some(args),
            // Below the slots the tests use.
            stack_depth: 64,
            ..Call::new(vlk_types::types::CallKind::Invoke, convention)
        }),
    }
}

#[test]
fn a_spill_stays_where_an_address_in_the_frame_leaves_the_function() {
    // A frame address spilled and reloaded past a call: the call may reach the spill slot
    // from any address in the frame it is given, the reloaded one or another.
    let spilled = |given: Vec<Expr>| {
        vec![
            store(frame(-8), frame(-16)),
            call(given),
            assign(V2, load(load(frame(-8)))),
            ret(Expr::reg(V2, 64)),
        ]
    };
    let rebased = |stmts: Vec<Stmt>| {
        let mut ir = FunctionIr::single_block(Isa::X86_64, stmts);
        name_addresses(&mut ir);
        dce(&mut ir);
        ir.blocks[0].stmts.clone()
    };
    assert_eq!(
        rebased(spilled(vec![Expr::number(1)]))[2],
        assign(V2, load(frame(-16)))
    );
    for (given, named) in [(frame(-48), frame(-48)), (load(frame(-8)), frame(-16))] {
        assert_eq!(rebased(spilled(vec![given])), spilled(vec![named]));
    }
}

#[test]
fn a_frame_address_set_again_before_any_read_is_dropped() {
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            assign(V1, frame(-32)),
            store(
                Expr::bin(BinOp::Add, Expr::reg(V1, 64), Expr::number(8)),
                Expr::number(7),
            ),
            assign(V1, load(frame(-24))),
            ret(Expr::reg(V1, 64)),
        ],
    );
    name_addresses(&mut ir);
    dce(&mut ir);
    assert_eq!(
        ir.blocks[0].stmts,
        [
            store(frame(-24), Expr::number(7)),
            assign(V1, load(frame(-24))),
            ret(Expr::reg(V1, 64)),
        ]
    );
}

#[test]
fn overlapping_widths_and_reassigned_addresses_do_not_make_objects() {
    for isa in [Isa::X86_64, Isa::AArch64] {
        let sp = vlk_arch::arch::stack_pointer(isa);
        let at = |register, offset: i64| {
            Expr::bin(
                BinOp::Add,
                Expr::reg(register, 64),
                Expr::number(offset as u64),
            )
        };
        let given = assign(V1, at(sp, -32));
        let exclusive = Stmt::machine(
            vlk_ir::ir::MachineInstruction::ArmExclusive {
                load: true,
                width: 8,
                pair: false,
                ordered: true,
            },
            vec![at(V1, 4)],
            vec![RegRef {
                index: V2,
                width: 64,
            }],
        );
        for (last, ranges) in [
            (None, vec![(-32, -8)]),
            (Some(Stmt::store(at(sp, -28), Expr::number(3), 4)), vec![]),
            (Some(given.clone()), vec![]),
            (Some(exclusive), vec![]),
        ] {
            let mut stmts = vec![
                given.clone(),
                store(at(V1, 0), Expr::number(1)),
                store(at(V1, 16), Expr::number(2)),
            ];
            stmts.extend(last);
            stmts.push(ret(Expr::number(0)));
            let mut ir = FunctionIr::single_block(isa, stmts);
            name_addresses(&mut ir);
            assert_eq!(ir.pointed_ranges, ranges, "{}", ir.render());
        }
    }
}

#[test]
fn a_pointer_read_back_from_its_slot_holds_its_object_together() {
    let field = |offset| Expr::bin(BinOp::Add, Expr::reg(0, 64), Expr::number(offset));
    let through = |given: Expr| {
        let mut ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![
                store(frame(-8), frame(-32)),
                assign(0, given.clone()),
                store(Expr::reg(0, 64), Expr::number(1)),
                assign(0, given),
                store(field(8), Expr::number(2)),
                ret(Expr::bin(BinOp::Add, load(frame(-32)), load(frame(-24)))),
            ],
        );
        name_addresses(&mut ir);
        ir
    };
    // A register given the address itself may be a base for more than one object.
    assert!(through(frame(-32)).pointed_ranges.is_empty());
    let mut ir = through(load(frame(-8)));
    assert_eq!(ir.pointed_ranges, [(-32, -16)]);
    crate::passes::memory::promote_frame_slots(&mut ir);
    let frames = super::displacements(&ir);
    let placed = crate::passes::frame_objects::layout(&ir, frames, &|_| None).placement();
    assert_eq!(placed.objects, [(-32, 16)], "{}", ir.render());
}
