use super::*;
use crate::testing::assign;
use vlk_ir::ir::{Stmt, VARIABLE_BASE};
use vlk_types::types::CType;

const V1: u16 = VARIABLE_BASE + 1;
const V2: u16 = VARIABLE_BASE + 2;

fn function(stmts: Vec<Stmt>) -> FunctionIr {
    let mut ir = FunctionIr::single_block(vlk_base::target::Isa::X86_64, stmts);
    ir.declaration.ret_type = CType::I32;
    ir
}

fn narrow(ir: &FunctionIr) -> FxHashMap<u16, Narrow> {
    let ints = [V1, V2].into_iter().collect();
    narrow_variables(ir, &ints, &FxHashSet::default(), &FxHashSet::default())
}

/// The widths variables take, in a function returning an `int`.
#[test]
fn variables_take_the_bits_their_readers_need() {
    let load32 = || Expr::Load {
        addr: Box::new(Expr::reg(7, 64)),
        width: 4,
        signed: false,
    };
    let store = |value, width| Stmt::store(Expr::reg(7, 64), value, width);
    let compared = |value| Stmt::brif(vlk_ir::ir::Cond::Eq, value, Expr::reg(6, 64), 0x1000);
    let read = |bits, extended| Some(Narrow::Read { bits, extended });
    let zero_extended = |mask| {
        vec![
            assign(V1, Expr::reg(6, 64)),
            store(
                Expr::bin(
                    BinOp::Or,
                    Expr::bin(BinOp::And, Expr::reg(V1, 64), Expr::number(mask)),
                    Expr::reg(2, 64),
                ),
                8,
            ),
        ]
    };
    type Row = (&'static str, Vec<Stmt>, Vec<(u16, Option<Narrow>)>);
    let rows: Vec<Row> = vec![
        (
            "a counter masked to 32 bits, stored as 32 and returned",
            vec![
                assign(V1, Expr::number(0)),
                assign(
                    V1,
                    Expr::bin(
                        BinOp::And,
                        Expr::bin(BinOp::Add, Expr::reg(V1, 64), Expr::number(1)),
                        Expr::number(0xffff_ffff),
                    ),
                ),
                store(Expr::reg(V1, 64), 4),
                Stmt::ret(Expr::reg(V1, 64)),
            ],
            vec![(V1, read(32, false))],
        ),
        (
            "a zero-extended 32-bit load compared at 64 bits",
            vec![assign(V1, load32()), compared(Expr::reg(V1, 64))],
            vec![(
                V1,
                Some(Narrow::Held {
                    bits: 32,
                    signed: false,
                }),
            )],
        ),
        (
            "a sign-extended byte, or -1, compared at 64 bits",
            vec![
                assign(
                    V1,
                    Expr::Load {
                        addr: Box::new(Expr::reg(7, 64)),
                        width: 1,
                        signed: true,
                    },
                ),
                assign(V1, Expr::number(u64::MAX)),
                compared(Expr::reg(V1, 64)),
            ],
            vec![(
                V1,
                Some(Narrow::Held {
                    bits: 8,
                    signed: true,
                }),
            )],
        ),
        (
            "a sign-extended byte, or 200, compared at 64 bits",
            vec![
                assign(
                    V1,
                    Expr::Load {
                        addr: Box::new(Expr::reg(7, 64)),
                        width: 1,
                        signed: true,
                    },
                ),
                assign(V1, Expr::number(200)),
                compared(Expr::reg(V1, 64)),
            ],
            vec![(
                V1,
                Some(Narrow::Held {
                    bits: 16,
                    signed: true,
                }),
            )],
        ),
        (
            "a sign-extended byte stored as a byte",
            vec![
                assign(
                    V1,
                    Expr::Load {
                        addr: Box::new(Expr::reg(7, 64)),
                        width: 1,
                        signed: true,
                    },
                ),
                store(Expr::reg(V1, 64), 1),
            ],
            vec![(V1, read(8, false))],
        ),
        (
            "a wide value compared whole",
            vec![assign(V1, Expr::reg(6, 64)), compared(Expr::reg(V1, 64))],
            vec![(V1, None)],
        ),
        // v1, which v2 is assigned from at 64 bits, is read whole too.
        (
            "a copy compared whole",
            vec![
                assign(V1, Expr::reg(6, 64)),
                assign(V2, Expr::reg(V1, 64)),
                store(Expr::reg(V1, 64), 4),
                compared(Expr::reg(V2, 64)),
            ],
            vec![(V1, None), (V2, None)],
        ),
        (
            "a value only stored as a byte",
            vec![assign(V1, Expr::reg(6, 64)), store(Expr::reg(V1, 64), 1)],
            vec![(V1, read(8, false))],
        ),
        (
            "a value its reader masks to 32 bits",
            zero_extended(0xffff_ffff),
            vec![(V1, read(32, true))],
        ),
        (
            "a value its reader masks to bit 31",
            zero_extended(0x8000_0000),
            vec![(V1, read(32, true))],
        ),
        // C would compute v1 << 32 at 32 bits for a 32-bit variable.
        (
            "a 32-bit load shifted into the high half",
            vec![
                assign(V1, load32()),
                store(
                    Expr::bin(BinOp::Shl, Expr::reg(V1, 64), Expr::number(32)),
                    8,
                ),
            ],
            vec![(V1, None)],
        ),
        // v1 << 2 reads v1 at 32 bits, which a 64-bit variable casts too.
        (
            "a shift of a value read at 32 bits",
            vec![
                assign(V1, load32()),
                store(Expr::bin(BinOp::Shl, Expr::reg(V1, 32), Expr::number(2)), 8),
            ],
            vec![(V1, read(32, false))],
        ),
    ];
    for (name, stmts, expected) in rows {
        let narrow = narrow(&function(stmts));
        for (variable, bits) in expected {
            assert_eq!(narrow.get(&variable).copied(), bits, "{name}: v{variable}");
        }
    }
}

#[test]
fn an_index_added_to_a_pointer_is_read_whole() {
    // (a0 + v1) & 0xffffffff: the sum is an address, so v1 is read whole.
    let ir = function(vec![Stmt::ret(Expr::bin(
        BinOp::And,
        Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::reg(V1, 64)),
        Expr::number(0xffff_ffff),
    ))]);
    let ints = [V1].into_iter().collect();
    let pointers = [7].into_iter().collect();
    for (pointers, expected) in [
        (
            FxHashSet::default(),
            Some(Narrow::Read {
                bits: 32,
                extended: false,
            }),
        ),
        (pointers, None),
    ] {
        let narrowed = narrow_variables(&ir, &ints, &FxHashSet::default(), &pointers);
        assert_eq!(narrowed.get(&V1).copied(), expected, "{pointers:?}");
    }
}

#[test]
fn an_address_takes_a_whole_pointer_however_small() {
    // In a position-independent image a string at 0x8764 is only an offset
    // from where the image is loaded: no narrower type holds its address.
    let ir = |addresses: &[u64]| {
        let mut ir = function(vec![
            assign(V1, Expr::literal(0x8764, vlk_ir::ir::Origin::Unknown)),
            assign(
                V2,
                Expr::choice(
                    vlk_ir::ir::Cond::Eq,
                    Expr::reg(2, 64),
                    Expr::number(0),
                    Expr::literal(0x879e, vlk_ir::ir::Origin::Unknown),
                    Expr::literal(0x8764, vlk_ir::ir::Origin::Unknown),
                ),
            ),
            Stmt::store(Expr::reg(0, 64), Expr::reg(V1, 64), 8),
            Stmt::store(Expr::reg(1, 64), Expr::reg(V2, 64), 8),
        ]);
        ir.code.addresses = addresses.iter().copied().collect();
        ir
    };
    assert_eq!(
        narrow(&ir(&[])),
        [
            (
                V1,
                Narrow::Held {
                    bits: 16,
                    signed: false
                }
            ),
            (
                V2,
                Narrow::Held {
                    bits: 16,
                    signed: false
                }
            )
        ]
        .into_iter()
        .collect()
    );
    assert_eq!(narrow(&ir(&[0x8764, 0x879e])), FxHashMap::default());
    let bits = crate::types::value_width::value_bits(&ir(&[0x8764, 0x879e]));
    assert_eq!((bits[&V1], bits[&V2]), (64, 64));
}

#[test]
fn a_variable_holds_no_more_than_the_register_it_is_assigned_as() {
    // v1 = the low word of r0 * 3
    let product = Expr::bin(BinOp::Mul, Expr::reg(0, 64), Expr::number(3));
    let word = Stmt::assign(vlk_ir::ir::RegRef::new(V1, 32), product);
    let ir = function(vec![
        word,
        Stmt::store(Expr::reg(1, 64), Expr::reg(V1, 64), 8),
    ]);
    assert_eq!(crate::types::value_width::value_bits(&ir)[&V1], 32);
}

#[test]
fn a_variable_an_instruction_also_writes_holds_what_it_leaves() {
    use vlk_ir::ir::{MachineInstruction, RegRef};
    // v1 = 1; v1 = xgetbv(0): bits past the first are the instruction's.
    let ir = FunctionIr::single_block(
        vlk_base::target::Isa::X86_64,
        vec![
            assign(V1, Expr::number(1)),
            Stmt {
                at: None,
                kind: StmtKind::Machine {
                    instruction: MachineInstruction::Xgetbv,
                    inputs: vec![Expr::number(0)],
                    outputs: vec![RegRef::new(V1, 64)],
                },
            },
        ],
    );
    assert_eq!(crate::types::value_width::value_bits(&ir)[&V1], 64);
}
