use super::{assign, load, recover};
use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, Expr, FunctionIr, Stmt, VARIABLE_BASE};
use vlk_types::types::{CType, Definition, Member, Param};

fn named(name: &str) -> CType {
    CType::pointer_to(CType::Named(format!("struct {name}")))
}

fn definition(name: &str) -> Definition {
    Definition {
        name: format!("struct {name}"),
        members: Vec::new(),
        fields: Vec::new(),
        contains: Vec::new(),
        size: 0x40,
        alignment: None,
        compatible_profiles: Vec::new(),
    }
}

/// A variable loaded whole from a member the debug information declares as a
/// pointer to a structure it defines, and one stored whole there through a
/// variable holding the parameter, hold that pointer and take the member's type; a member pointing at a structure the
/// debug information only declares gives no type.
#[test]
fn pointers_held_in_declared_members_take_the_members_type() {
    let loaded = VARIABLE_BASE;
    let stored = VARIABLE_BASE + 1;
    let opaque = VARIABLE_BASE + 2;
    let held = VARIABLE_BASE + 3;
    let member = |offset: u64| Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::Const(offset));
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            assign(loaded, load(member(0x38), 8, false)),
            assign(stored, Expr::reg(6, 64)),
            assign(held, Expr::reg(7, 64)),
            Stmt::Store {
                addr: Expr::bin(BinOp::Add, Expr::reg(held, 64), Expr::Const(0x38)),
                value: Expr::reg(stored, 64),
                width: 8,
                at: None,
            },
            assign(opaque, load(member(0x40), 8, false)),
            Stmt::Ret {
                value: Expr::Const(0),
                at: None,
            },
        ],
    );
    ir.params = vec![Param {
        index: 7,
        name: "strm".to_owned(),
        ty: named("stream"),
    }];
    ir.members = [(0x38, "state", "state"), (0x40, "other", "hidden")]
        .map(|(offset, name, target)| Member {
            structure: "stream".to_owned(),
            offset,
            name: name.to_owned(),
            ty: named(target),
            width: 8,
        })
        .to_vec();
    ir.definitions = vec![definition("stream"), definition("state")];
    recover(&mut ir);
    assert_eq!(ir.value_types.get(&loaded), Some(&named("state")));
    assert_eq!(ir.value_types.get(&stored), Some(&named("state")));
    assert_eq!(ir.value_types.get(&opaque), None);
}

/// A variable that the members of two pointer types reach, through a copy
/// stored to the second, takes neither type; the members of a union at one
/// offset decide no type.
#[test]
fn pointers_reached_by_two_types_or_union_members_take_no_type() {
    let loaded = VARIABLE_BASE;
    let copied = VARIABLE_BASE + 1;
    let shared = VARIABLE_BASE + 2;
    let member = |offset: u64| Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::Const(offset));
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            assign(loaded, load(member(0x38), 8, false)),
            assign(copied, Expr::reg(loaded, 64)),
            Stmt::Store {
                addr: member(0x40),
                value: Expr::reg(copied, 64),
                width: 8,
                at: None,
            },
            assign(shared, load(member(0x48), 8, false)),
            Stmt::Ret {
                value: Expr::Const(0),
                at: None,
            },
        ],
    );
    ir.params = vec![Param {
        index: 7,
        name: "strm".to_owned(),
        ty: named("stream"),
    }];
    ir.members = [
        (0x38, "state", "state"),
        (0x40, "other", "other"),
        (0x48, "u.state", "state"),
        (0x48, "u.other", "other"),
    ]
    .map(|(offset, name, target)| Member {
        structure: "stream".to_owned(),
        offset,
        name: name.to_owned(),
        ty: named(target),
        width: 8,
    })
    .to_vec();
    ir.definitions = vec![
        definition("stream"),
        definition("state"),
        definition("other"),
    ];
    recover(&mut ir);
    for variable in [loaded, copied, shared] {
        assert_eq!(ir.value_types.get(&variable), None, "{variable}");
    }
}
