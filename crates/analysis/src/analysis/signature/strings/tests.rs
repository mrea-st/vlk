use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, Block, Cond, Expr, RegRef, Stmt};
use vlk_types::types::{CallKind, Convention};

const SP: u16 = 31;

fn assign(index: u16, value: Expr) -> Stmt {
    Stmt::Assign {
        dest: RegRef { index, width: 64 },
        value,
        at: None,
    }
}

fn byte_at(addr: Expr) -> Expr {
    Expr::bin(
        BinOp::And,
        Expr::Load {
            addr: Box::new(addr),
            width: 1,
            signed: false,
        },
        Expr::Const(0xffff_ffff),
    )
}

fn plus(register: u16, value: u64) -> Expr {
    Expr::bin(BinOp::Add, Expr::reg(register, 64), Expr::Const(value))
}

fn brif(cond: Cond, lhs: Expr, rhs: Expr, target: u64) -> Stmt {
    Stmt::Brif {
        at: None,
        cond,
        lhs,
        rhs,
        target,
    }
}

fn ret(value: Expr) -> Stmt {
    Stmt::Ret { at: None, value }
}

fn store(addr: Expr, value: Expr, width: u8) -> Stmt {
    Stmt::Store {
        at: None,
        addr,
        value,
        width,
    }
}

fn call(args: Vec<Expr>) -> Stmt {
    let image = vlk_loader::loader::Image::from_code(Isa::AArch64, 0, Vec::new());
    let mut call = crate::lift::call(
        CallKind::Invoke,
        &image,
        &|_| Default::default(),
        Some(0x1000),
        0,
    );
    if let Stmt::Call {
        args: arguments,
        floats_named,
        ..
    } = &mut call
    {
        *arguments = Some(args);
        *floats_named = true;
    }
    call
}

/// The entry block, a loop at 0x10 from `body`, and the block after it.
fn looped(entry: Vec<Stmt>, body: Vec<Stmt>, after: Vec<Stmt>) -> Vec<Block> {
    vec![
        Block {
            start: 0,
            stmts: entry,
        },
        Block {
            start: 0x10,
            stmts: body,
        },
        Block {
            start: 0x20,
            stmts: after,
        },
    ]
}

fn types(blocks: &[Block], callee: Option<&str>) -> Vec<String> {
    let prototype = callee.and_then(|name| vlk_prototypes::prototypes::of(name, false));
    super::super::recover_with(
        blocks,
        &[],
        Isa::AArch64,
        Convention::Aapcs64,
        false,
        &|_| prototype,
    )
    .params
    .iter()
    .map(|param| param.ty.to_string())
    .collect()
}

/// `while (*p) p++;` through a copy of the first argument.
fn scan(extra: Vec<Stmt>) -> Vec<Block> {
    let mut body = vec![assign(8, byte_at(Expr::reg(9, 64))), assign(9, plus(9, 1))];
    body.extend(extra);
    body.push(brif(Cond::Ne, Expr::reg(8, 64), Expr::Const(0), 0x10));
    looped(
        vec![assign(9, Expr::reg(0, 64))],
        body,
        vec![ret(Expr::bin(
            BinOp::Sub,
            Expr::reg(9, 64),
            Expr::reg(0, 64),
        ))],
    )
}

#[test]
fn a_string_written_through_is_not_const() {
    let write = store(plus(9, u64::MAX), Expr::Const(0x41), 1);
    assert_eq!(types(&scan(vec![write]), None), ["char *"]);
}

#[test]
fn a_string_handed_on_is_const_only_where_the_callee_takes_a_const_pointer() {
    let handed = || vec![call(vec![Expr::reg(0, 64)])];
    let mut blocks = scan(Vec::new());
    blocks[2].stmts.splice(0..0, handed());
    assert_eq!(types(&blocks, Some("strlen")), ["const char *"]);
    assert_eq!(types(&blocks, Some("free")), ["char *"]);
    assert_eq!(types(&blocks, None), ["char *"]);
}

#[test]
fn a_spill_to_a_private_frame_slot_keeps_a_string_const() {
    let slot = || plus(SP, 8);
    let mut blocks = scan(Vec::new());
    blocks[0].stmts = vec![
        store(slot(), Expr::reg(0, 64), 8),
        assign(
            9,
            Expr::Load {
                addr: Box::new(slot()),
                width: 8,
                signed: false,
            },
        ),
    ];
    assert_eq!(types(&blocks, None), ["const char *"]);
    // Once the slot's address is handed on, a callee may change the pointer.
    blocks[2].stmts.insert(0, call(vec![slot()]));
    assert_eq!(types(&blocks, None), ["char *"]);
}

/// `for (i = 0; i != n; i++) if (p[i]) count++;`
fn counted() -> Vec<Block> {
    vec![
        Block {
            start: 0,
            stmts: vec![assign(2, Expr::Const(0)), assign(3, Expr::Const(0))],
        },
        Block {
            start: 0x10,
            stmts: vec![
                assign(
                    8,
                    byte_at(Expr::bin(BinOp::Add, Expr::reg(0, 64), Expr::reg(2, 64))),
                ),
                brif(Cond::Eq, Expr::reg(8, 64), Expr::Const(0), 0x20),
            ],
        },
        Block {
            start: 0x18,
            stmts: vec![assign(3, plus(3, 1))],
        },
        Block {
            start: 0x20,
            stmts: vec![
                assign(2, plus(2, 1)),
                brif(Cond::Ne, Expr::reg(2, 64), Expr::reg(1, 64), 0x10),
            ],
        },
        Block {
            start: 0x30,
            stmts: vec![ret(Expr::reg(3, 64))],
        },
    ]
}

/// `if (*p == 0) return 0; return 1;`
fn tested_once() -> Vec<Block> {
    vec![
        Block {
            start: 0,
            stmts: vec![
                assign(8, byte_at(Expr::reg(0, 64))),
                brif(Cond::Eq, Expr::reg(8, 64), Expr::Const(0), 0x20),
            ],
        },
        Block {
            start: 0x10,
            stmts: vec![ret(Expr::Const(1))],
        },
        Block {
            start: 0x20,
            stmts: vec![ret(Expr::Const(0))],
        },
    ]
}

/// `while ((unsigned char)(*p - first) < count) p++;`
fn ranged(first: u64, count: u64) -> Vec<Block> {
    looped(
        vec![assign(9, Expr::reg(0, 64))],
        vec![
            assign(8, byte_at(Expr::reg(9, 64))),
            assign(
                10,
                Expr::bin(
                    BinOp::And,
                    plus(8, first.wrapping_neg()),
                    Expr::Const(0xffff_ffff),
                ),
            ),
            assign(9, plus(9, 1)),
            brif(Cond::Cc, Expr::reg(10, 64), Expr::Const(count), 0x10),
        ],
        vec![ret(Expr::reg(9, 64))],
    )
}

/// A loop over `p[i]` for `i < n` that leaves at `p[i] == first` and
/// skips `p[i] == second`.
fn compares(first: u64, second: u64) -> Vec<Block> {
    vec![
        Block {
            start: 0,
            stmts: vec![assign(2, Expr::Const(0))],
        },
        Block {
            start: 0x10,
            stmts: vec![
                assign(
                    8,
                    byte_at(Expr::bin(BinOp::Add, Expr::reg(0, 64), Expr::reg(2, 64))),
                ),
                brif(Cond::Eq, Expr::reg(8, 64), Expr::Const(first), 0x40),
                brif(Cond::Eq, Expr::reg(8, 64), Expr::Const(second), 0x20),
            ],
        },
        Block {
            start: 0x18,
            stmts: vec![assign(3, plus(3, 1))],
        },
        Block {
            start: 0x20,
            stmts: vec![
                assign(2, plus(2, 1)),
                brif(Cond::Ne, Expr::reg(2, 64), Expr::reg(1, 64), 0x10),
            ],
        },
        Block {
            start: 0x40,
            stmts: vec![ret(Expr::reg(2, 64))],
        },
    ]
}

/// The type of the first parameter from the characters a byte buffer is
/// compared with.
#[test]
fn byte_comparisons_decide_whether_a_buffer_is_a_string() {
    let mut read_in_words = scan(Vec::new());
    read_in_words[2].stmts.insert(
        0,
        assign(
            10,
            Expr::Load {
                addr: Box::new(Expr::reg(0, 64)),
                width: 4,
                signed: false,
            },
        ),
    );
    for (name, blocks, expected) in [
        (
            "a zero byte that does not end the loop",
            counted(),
            "uint8_t *",
        ),
        ("a zero test outside a loop", tested_once(), "uint8_t *"),
        (
            "a string loop over a buffer also read in words",
            read_in_words,
            "uint8_t *",
        ),
        (
            "two printable characters",
            compares(0x3a, 0x20),
            "const char *",
        ),
        (
            "one printable character twice",
            compares(0x55, 0x55),
            "uint8_t *",
        ),
        (
            "characters past the printable ones",
            compares(0x80, 0xff),
            "uint8_t *",
        ),
        (
            "a control character beside a printable one",
            compares(0x0a, 0x55),
            "uint8_t *",
        ),
        ("a range of digits", ranged(0x30, 10), "const char *"),
        (
            "a range past the printable ones",
            ranged(0x80, 10),
            "uint8_t *",
        ),
        (
            "a range reaching past the printable ones",
            ranged(0x70, 0x20),
            "uint8_t *",
        ),
    ] {
        assert_eq!(types(&blocks, None)[0], expected, "{name}");
    }
}

#[test]
fn bytes_compared_with_or_copied_from_a_string_are_characters() {
    // A loop ends at a zero byte of a0, compares a1's bytes with a0's and
    // copies a0's bytes through a2; a3 only receives a constant.
    let at = |register| Expr::bin(BinOp::Add, Expr::reg(register, 64), Expr::reg(4, 64));
    let blocks = vec![
        Block {
            start: 0,
            stmts: vec![assign(4, Expr::Const(0))],
        },
        Block {
            start: 0x10,
            stmts: vec![
                assign(8, byte_at(at(0))),
                brif(Cond::Eq, Expr::reg(8, 64), Expr::Const(0), 0x40),
            ],
        },
        Block {
            start: 0x18,
            stmts: vec![
                brif(Cond::Ne, Expr::reg(8, 64), byte_at(at(1)), 0x40),
                store(at(2), Expr::reg(8, 64), 1),
                store(at(3), Expr::Const(0x2a), 1),
                assign(4, plus(4, 1)),
                Stmt::Br {
                    at: None,
                    target: Some(0x10),
                },
            ],
        },
        Block {
            start: 0x40,
            stmts: vec![ret(Expr::reg(4, 64))],
        },
    ];
    assert_eq!(
        types(&blocks, None),
        ["const char *", "const char *", "char *", "uint8_t *"]
    );
}

#[test]
fn a_prototype_const_pointer_loses_const_only_when_stored_through() {
    let handed = vec![call(vec![Expr::reg(0, 64)]), call(vec![Expr::reg(0, 64)])];
    let blocks = |mut stmts: Vec<Stmt>| {
        stmts.extend(handed.clone());
        stmts.push(ret(Expr::Const(0)));
        vec![Block { start: 0, stmts }]
    };
    assert_eq!(types(&blocks(Vec::new()), Some("strlen")), ["const char *"]);
    let stored = store(Expr::reg(0, 64), Expr::Const(0), 1);
    assert_eq!(types(&blocks(vec![stored]), Some("strlen")), ["char *"]);
}
