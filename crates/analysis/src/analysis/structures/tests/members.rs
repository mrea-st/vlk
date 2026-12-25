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
        compatible_with: Vec::new(),
    }
}

fn member_of(structure: &str, offset: i64, name: &str, target: &str) -> Member {
    Member {
        structure: structure.to_owned(),
        offset,
        name: name.to_owned(),
        ty: named(target),
        width: 8,
    }
}

/// `strm`, a pointer to a `stream`, in x86-64's first argument register.
fn stream() -> Param {
    Param {
        index: 7,
        name: "strm".to_owned(),
        ty: named("stream"),
    }
}

fn function(isa: Isa, mut stmts: Vec<Stmt>) -> FunctionIr {
    stmts.push(Stmt::ret(Expr::number(0)));
    FunctionIr::single_block(isa, stmts)
}

fn at(base: Expr, offset: u64) -> Expr {
    Expr::bin(BinOp::Add, base, Expr::number(offset))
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
    let member = |offset: u64| Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::number(offset));
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            assign(loaded, load(member(0x38), 8, false)),
            assign(stored, Expr::reg(6, 64)),
            assign(held, Expr::reg(7, 64)),
            Stmt::store(
                Expr::bin(BinOp::Add, Expr::reg(held, 64), Expr::number(0x38)),
                Expr::reg(stored, 64),
                8,
            ),
            assign(opaque, load(member(0x40), 8, false)),
            Stmt::ret(Expr::number(0)),
        ],
    );
    ir.declaration.params = vec![Param {
        index: 7,
        name: "strm".to_owned(),
        ty: named("stream"),
    }];
    ir.types.members = [(0x38, "state", "state"), (0x40, "other", "hidden")]
        .map(|(offset, name, target)| Member {
            structure: "stream".to_owned(),
            offset,
            name: name.to_owned(),
            ty: named(target),
            width: 8,
        })
        .to_vec();
    ir.types.definitions = vec![definition("stream"), definition("state")];
    recover(&mut ir);
    assert_eq!(ir.types.value_types.get(&loaded), Some(&named("state")));
    assert_eq!(ir.types.value_types.get(&stored), Some(&named("state")));
    assert_eq!(ir.types.value_types.get(&opaque), None);
}

/// A variable that the members of two pointer types reach, through a copy
/// stored to the second, takes neither type; the members of a union at one
/// offset decide no type.
#[test]
fn pointers_reached_by_two_types_or_union_members_take_no_type() {
    let loaded = VARIABLE_BASE;
    let copied = VARIABLE_BASE + 1;
    let shared = VARIABLE_BASE + 2;
    let member = |offset: u64| Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::number(offset));
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            assign(loaded, load(member(0x38), 8, false)),
            assign(copied, Expr::reg(loaded, 64)),
            Stmt::store(member(0x40), Expr::reg(copied, 64), 8),
            assign(shared, load(member(0x48), 8, false)),
            Stmt::ret(Expr::number(0)),
        ],
    );
    ir.declaration.params = vec![Param {
        index: 7,
        name: "strm".to_owned(),
        ty: named("stream"),
    }];
    ir.types.members = vec![
        member_of("stream", 0x38, "state", "state"),
        member_of("stream", 0x40, "other", "other"),
        member_of("stream", 0x48, "u.state", "state"),
    ];
    ir.types.union_members = vec![member_of("stream", 0x48, "u.other", "other")];
    ir.types.definitions = vec![
        definition("stream"),
        definition("state"),
        definition("other"),
    ];
    recover(&mut ir);
    for variable in [loaded, copied, shared] {
        assert_eq!(ir.types.value_types.get(&variable), None, "{variable}");
    }
}

/// A member of a structure that a member points at gives its type too, whether the code
/// keeps the pointer between them in a variable or reads through it at once, and
/// whichever of the two loads comes first in the block order.
#[test]
fn members_of_members_give_their_types() {
    let (state, tree, at_once, copy, inner) = (
        VARIABLE_BASE,
        VARIABLE_BASE + 1,
        VARIABLE_BASE + 2,
        VARIABLE_BASE + 3,
        VARIABLE_BASE + 4,
    );
    let mut ir = function(
        Isa::X86_64,
        vec![
            assign(inner, load(at(Expr::reg(copy, 64), 0x8), 8, false)),
            assign(state, load(at(Expr::reg(7, 64), 0x38), 8, false)),
            assign(tree, load(at(Expr::reg(state, 64), 0x10), 8, false)),
            assign(
                at_once,
                load(
                    at(load(at(Expr::reg(7, 64), 0x38), 8, false), 0x10),
                    8,
                    false,
                ),
            ),
            assign(copy, Expr::reg(tree, 64)),
        ],
    );
    ir.declaration.params = vec![stream()];
    ir.types.members = vec![
        member_of("stream", 0x38, "state", "state"),
        member_of("state", 0x10, "l_desc.tree", "tree"),
        member_of("tree", 0x8, "owner", "stream"),
    ];
    ir.types.definitions = ["stream", "state", "tree"].map(definition).to_vec();
    recover(&mut ir);
    for (variable, structure) in [
        (state, "state"),
        (tree, "tree"),
        (at_once, "tree"),
        (copy, "tree"),
        (inner, "stream"),
    ] {
        assert_eq!(ir.types.value_types.get(&variable), Some(&named(structure)));
    }
}

/// What a variable that two types reach points at is not known, so neither are the
/// members read through it.
#[test]
fn a_base_two_types_reach_gives_its_members_no_type() {
    let base = VARIABLE_BASE;
    let read = VARIABLE_BASE + 1;
    let mut ir = function(
        Isa::X86_64,
        vec![
            assign(base, load(at(Expr::reg(7, 64), 0x38), 8, false)),
            assign(read, load(at(Expr::reg(base, 64), 0x10), 8, false)),
            Stmt::store(at(Expr::reg(7, 64), 0x40), Expr::reg(base, 64), 8),
        ],
    );
    ir.declaration.params = vec![stream()];
    ir.types.members = vec![
        member_of("stream", 0x38, "state", "state"),
        member_of("stream", 0x40, "other", "other"),
        member_of("state", 0x10, "tree", "tree"),
    ];
    ir.types.definitions = ["stream", "state", "other", "tree"]
        .map(definition)
        .to_vec();
    recover(&mut ir);
    assert_eq!(ir.types.value_types.get(&base), None);
    assert_eq!(ir.types.value_types.get(&read), None);
}

/// A variable a declaration types keeps that type, and the members read through it have
/// theirs.
#[test]
fn a_typed_local_gives_its_members_types() {
    let local = VARIABLE_BASE;
    let read = VARIABLE_BASE + 1;
    let mut ir = function(
        Isa::X86_64,
        vec![
            assign(local, load(at(Expr::reg(7, 64), 0x40), 8, false)),
            assign(read, load(at(Expr::reg(local, 64), 0x10), 8, false)),
        ],
    );
    ir.declaration.params = vec![stream()];
    ir.types.value_types.insert(local, named("state"));
    ir.types.members = vec![
        member_of("stream", 0x40, "other", "other"),
        member_of("state", 0x10, "tree", "tree"),
    ];
    ir.types.definitions = ["stream", "state", "other", "tree"]
        .map(definition)
        .to_vec();
    recover(&mut ir);
    assert_eq!(ir.types.value_types.get(&local), Some(&named("state")));
    assert_eq!(ir.types.value_types.get(&read), Some(&named("tree")));
}

/// A pointer that shares bytes with an array of a union, which starts at another
/// offset, decides nothing.
#[test]
fn a_member_another_overlaps_gives_no_type() {
    let read = VARIABLE_BASE;
    let mut ir = function(
        Isa::X86_64,
        vec![assign(read, load(at(Expr::reg(7, 64), 0x18), 8, false))],
    );
    ir.declaration.params = vec![stream()];
    ir.types.members = vec![
        Member {
            width: 0x10,
            ty: CType::Array(Box::new(CType::int(1, false))),
            ..member_of("stream", 0x10, "u.bytes", "state")
        },
        member_of("stream", 0x18, "u.s.state", "state"),
    ];
    ir.types.definitions = ["stream", "state"].map(definition).to_vec();
    recover(&mut ir);
    assert_eq!(ir.types.value_types.get(&read), None);
}

/// On a 32-bit target the address of a member wraps at 32 bits, which it never does.
#[test]
fn members_of_members_give_their_types_on_32_bit_targets() {
    let state = VARIABLE_BASE;
    let tree = VARIABLE_BASE + 1;
    let wrapped = |base: u16, offset: u64| {
        Expr::bin(
            BinOp::And,
            at(Expr::reg(base, 32), offset),
            Expr::number(0xffff_ffff),
        )
    };
    let narrow = |variable: u16, value: Expr| {
        Stmt::assign(
            vlk_ir::ir::RegRef {
                index: variable,
                width: 32,
            },
            value,
        )
    };
    let mut ir = function(
        Isa::Arm32,
        vec![
            narrow(state, load(wrapped(0, 0x1c), 4, false)),
            narrow(tree, load(wrapped(state, 8), 4, false)),
        ],
    );
    ir.declaration.params = vec![Param {
        index: 0,
        ..stream()
    }];
    ir.types.members = [
        member_of("stream", 0x1c, "state", "state"),
        member_of("state", 8, "tree", "tree"),
    ]
    .map(|member| Member { width: 4, ..member })
    .to_vec();
    ir.types.definitions = ["stream", "state", "tree"].map(definition).to_vec();
    recover(&mut ir);
    assert_eq!(ir.types.value_types.get(&state), Some(&named("state")));
    assert_eq!(ir.types.value_types.get(&tree), Some(&named("tree")));
}

/// The address of a structure that another holds by value is a pointer to it, unless a
/// union puts something else there.
#[test]
fn addresses_of_held_structures_take_their_types() {
    let tree = VARIABLE_BASE;
    let owner = VARIABLE_BASE + 1;
    let shared = VARIABLE_BASE + 2;
    let mut ir = function(
        Isa::X86_64,
        vec![
            assign(tree, at(Expr::reg(7, 64), 0x20)),
            assign(owner, load(at(Expr::reg(tree, 64), 0x8), 8, false)),
            assign(shared, at(Expr::reg(7, 64), 0x40)),
        ],
    );
    ir.declaration.params = vec![stream()];
    let held = |offset: i64, name: &str| Member {
        ty: CType::Named("struct tree".to_owned()),
        width: 0x10,
        ..member_of("stream", offset, name, "tree")
    };
    ir.types.members = vec![
        member_of("stream", 0x20, "l_desc.first", "state"),
        member_of("stream", 0x28, "l_desc.owner", "stream"),
        member_of("stream", 0x40, "u.tree.first", "state"),
        member_of("tree", 0x0, "first", "state"),
        member_of("tree", 0x8, "owner", "stream"),
    ];
    ir.types.union_members = vec![member_of("stream", 0x40, "u.state", "state")];
    ir.types.embedded_members = vec![held(0x20, "l_desc"), held(0x40, "u.tree")];
    ir.types.definitions = ["stream", "state", "tree"].map(definition).to_vec();
    recover(&mut ir);
    assert_eq!(ir.types.value_types.get(&tree), Some(&named("tree")));
    assert_eq!(ir.types.value_types.get(&owner), Some(&named("stream")));
    assert_eq!(ir.types.value_types.get(&shared), None);
}

/// A variable that walks a list holds a member of the list's structure after each
/// definition, or null; one that any definition sets to something else has no type, and
/// gives none to what is read through it.
#[test]
fn a_variable_of_several_definitions_takes_the_type_they_all_give() {
    let (walked, other, read) = (VARIABLE_BASE, VARIABLE_BASE + 1, VARIABLE_BASE + 2);
    let mut ir = function(
        Isa::X86_64,
        vec![
            assign(walked, Expr::number(0)),
            assign(walked, load(at(Expr::reg(7, 64), 0x38), 8, false)),
            assign(walked, load(at(Expr::reg(walked, 64), 0x10), 8, false)),
            assign(other, load(at(Expr::reg(7, 64), 0x38), 8, false)),
            assign(read, load(at(Expr::reg(other, 64), 0x10), 8, false)),
            assign(other, load(at(Expr::reg(7, 64), 0x50), 8, false)),
        ],
    );
    ir.declaration.params = vec![stream()];
    ir.types.members = vec![
        member_of("stream", 0x38, "head", "node"),
        member_of("node", 0x10, "next", "node"),
    ];
    ir.types.definitions = ["stream", "node"].map(definition).to_vec();
    recover(&mut ir);
    assert_eq!(ir.types.value_types.get(&walked), Some(&named("node")));
    assert_eq!(ir.types.value_types.get(&other), None);
    assert_eq!(ir.types.value_types.get(&read), None);
}

/// Splitting a typed variable leaves the new variable without a type, which its
/// definitions give again; a recovered structure's type stays.
#[test]
fn variables_split_off_typed_ones_take_their_types_again() {
    let (split, recovered) = (VARIABLE_BASE, VARIABLE_BASE + 1);
    let state = |variable| assign(variable, load(at(Expr::reg(7, 64), 0x38), 8, false));
    let mut ir = function(
        Isa::X86_64,
        vec![state(split), state(split), state(recovered)],
    );
    ir.declaration.params = vec![stream()];
    ir.types.value_types.insert(recovered, named("S1"));
    ir.types.members = vec![member_of("stream", 0x38, "state", "state")];
    ir.types.definitions = ["stream", "state"].map(definition).to_vec();
    crate::types::declared_pointers::declare_split_variables(&mut ir);
    assert_eq!(ir.types.value_types.get(&split), Some(&named("state")));
    assert_eq!(ir.types.value_types.get(&recovered), Some(&named("S1")));
}

/// Code for a 32-bit target may keep an address in all 64 bits of a register.
#[test]
fn widened_registers_hold_the_pointers_of_32_bit_targets() {
    let (copy, state) = (VARIABLE_BASE, VARIABLE_BASE + 1);
    let mut ir = function(
        Isa::Arm32,
        vec![
            assign(copy, Expr::reg(0, 64)),
            assign(
                state,
                load(
                    Expr::bin(
                        BinOp::And,
                        at(Expr::reg(copy, 64), 0x1c),
                        Expr::number(0xffff_ffff),
                    ),
                    4,
                    false,
                ),
            ),
        ],
    );
    ir.declaration.params = vec![Param {
        index: 0,
        ..stream()
    }];
    ir.types.members = vec![Member {
        width: 4,
        ..member_of("stream", 0x1c, "state", "state")
    }];
    ir.types.definitions = ["stream", "state"].map(definition).to_vec();
    recover(&mut ir);
    assert_eq!(ir.types.value_types.get(&copy), Some(&named("stream")));
    assert_eq!(ir.types.value_types.get(&state), Some(&named("state")));
}

/// A variable takes the type of a member that points at a scalar only where nothing else
/// writes it but moves by whole elements, and nothing shows a more specific type.
#[test]
fn members_that_point_at_scalars_give_their_types() {
    let [bytes, moved, split, changed, known] = [0, 1, 2, 3, 4].map(|at| VARIABLE_BASE + at);
    let held = |offset| load(at(Expr::reg(7, 64), offset), 8, false);
    let mut ir = function(
        Isa::X86_64,
        vec![
            assign(bytes, Expr::number(0)),
            assign(bytes, held(0x18)),
            assign(bytes, at(Expr::reg(bytes, 64), 1)),
            assign(moved, held(0x20)),
            assign(moved, at(Expr::reg(moved, 64), 4)),
            assign(split, held(0x20)),
            assign(split, at(Expr::reg(split, 64), 1)),
            assign(changed, held(0x18)),
            assign(changed, Expr::reg(0, 64)),
            assign(known, held(0x18)),
        ],
    );
    let pointer = |name: &str| CType::pointer_to(CType::Named(name.to_owned()));
    let member = |offset, name, ty| Member {
        ty,
        ..member_of("stream", offset, name, "state")
    };
    ir.declaration.params = vec![stream()];
    ir.types.members = vec![
        member(0x18, "buffer", pointer("unsigned char")),
        member(0x20, "codes", pointer("uint16_t")),
    ];
    ir.types.definitions = vec![definition("stream")];
    let words = CType::pointer_to(CType::int(8, false));
    let types = [(known, words)].into();
    assert!(crate::types::declared_pointers::declare_scalar_pointers(
        &mut ir, &types
    ));
    let expected = [
        (bytes, pointer("unsigned char")),
        (moved, pointer("uint16_t")),
    ];
    assert_eq!(ir.types.value_types, expected.into());
}
