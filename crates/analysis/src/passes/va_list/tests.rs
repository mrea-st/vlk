use super::*;
use vlk_types::types::variadic::SaveArea;

fn of(convention: Convention) -> Variadic {
    convention.variadic().expect("a list")
}

/// A list whose registers are saved from `area` on, 8 bytes each.
fn joined(area: i64) -> Variadic {
    let mut layout = of(Convention::Lp64);
    layout.saves.as_mut().expect("saves").area = SaveArea::Joined(area);
    layout
}

/// What a list of one layout reads, for a list at 100 after two named
/// arguments.
struct Row {
    name: &'static str,
    layout: Variadic,
    floating: bool,
    offset: Option<i64>,
    stack: i64,
    top: i64,
    fields: &'static [(i64, u8)],
    states: &'static [i64],
    /// How far a count moves for each register taken.
    step: i64,
    /// The count -1 as its field holds it.
    counter: u64,
    /// The saves of the registers at counts 0 and 7, from the top of the
    /// save area.
    saved: [i64; 2],
    /// Whether the overflow area is first rounded up to eight bytes, and
    /// the bytes an argument takes there.
    aligned: bool,
    slot: u64,
    /// The widths an argument may have, each with where it starts in its
    /// slot on a big-endian machine.
    widths: &'static [(u8, u64)],
    incoming: i64,
}

#[test]
fn layouts_place_fields_saves_and_overflow_arguments() {
    let rows = [
        Row {
            name: "SysV general",
            layout: of(Convention::SysV),
            floating: false,
            offset: Some(100),
            stack: 108,
            top: 116,
            fields: &[(100, 4), (104, 4), (108, 8), (116, 8)],
            states: &[16, 24, 32, 40, 48],
            step: 8,
            counter: 0xffff_ffff,
            saved: [0, 7],
            aligned: false,
            slot: 8,
            widths: &[(4, 4), (8, 0)],
            incoming: 8,
        },
        Row {
            name: "SysV floating",
            layout: of(Convention::SysV),
            floating: true,
            offset: Some(104),
            stack: 108,
            top: 116,
            fields: &[(100, 4), (104, 4), (108, 8), (116, 8)],
            states: &[48, 64, 80, 96, 112, 128, 144, 160, 176],
            step: 16,
            counter: 0xffff_ffff,
            saved: [0, 7],
            aligned: false,
            slot: 8,
            widths: &[(8, 0)],
            incoming: 8,
        },
        Row {
            name: "AAPCS64 general",
            layout: of(Convention::Aapcs64),
            floating: false,
            offset: Some(124),
            stack: 100,
            top: 108,
            fields: &[(100, 8), (108, 8), (116, 8), (124, 4), (128, 4)],
            states: &[-48, -40, -32, -24, -16, -8, 0],
            step: 8,
            counter: 0xffff_ffff,
            saved: [0, 7],
            aligned: false,
            slot: 8,
            widths: &[(4, 4), (8, 0)],
            incoming: 0,
        },
        Row {
            name: "AAPCS64 floating",
            layout: of(Convention::Aapcs64),
            floating: true,
            offset: Some(128),
            stack: 100,
            top: 116,
            fields: &[(100, 8), (108, 8), (116, 8), (124, 4), (128, 4)],
            states: &[-128, -112, -96, -80, -64, -48, -32, -16, 0],
            step: 16,
            counter: 0xffff_ffff,
            saved: [0, 7],
            aligned: false,
            slot: 8,
            widths: &[(8, 0)],
            incoming: 0,
        },
        Row {
            name: "Apple general",
            layout: of(Convention::AppleArm64),
            floating: false,
            offset: None,
            stack: 100,
            top: 108,
            fields: &[(100, 8)],
            states: &[0],
            step: 8,
            counter: 0xffff_ffff,
            saved: [0, 7],
            aligned: false,
            slot: 8,
            widths: &[(4, 4), (8, 0)],
            incoming: 0,
        },
        Row {
            name: "Apple floating",
            layout: of(Convention::AppleArm64),
            floating: true,
            offset: None,
            stack: 100,
            top: 116,
            fields: &[(100, 8)],
            states: &[0],
            step: 16,
            counter: 0xffff_ffff,
            saved: [0, 7],
            aligned: false,
            slot: 8,
            widths: &[(8, 0)],
            incoming: 0,
        },
        Row {
            name: "PowerPC general",
            layout: of(Convention::PowerPc),
            floating: false,
            offset: Some(100),
            stack: 104,
            top: 108,
            fields: &[(100, 1), (101, 1), (104, 4), (108, 4)],
            states: &[2, 3, 4, 5, 6, 7, 8],
            step: 1,
            counter: 0xff,
            saved: [0, 28],
            aligned: false,
            slot: 4,
            widths: &[(4, 0)],
            incoming: 8,
        },
        // A double is saved past the eight words, and taken from the
        // overflow area at the next multiple of eight.
        Row {
            name: "PowerPC floating",
            layout: of(Convention::PowerPc),
            floating: true,
            offset: Some(101),
            stack: 104,
            top: 108,
            fields: &[(100, 1), (101, 1), (104, 4), (108, 4)],
            states: &[0, 1, 2, 3, 4, 5, 6, 7, 8],
            step: 1,
            counter: 0xff,
            saved: [32, 88],
            aligned: true,
            slot: 8,
            widths: &[(8, 0)],
            incoming: 8,
        },
        Row {
            name: "64-bit pointer general",
            layout: of(Convention::Elfv2),
            floating: false,
            offset: None,
            stack: 100,
            top: 108,
            fields: &[(100, 8)],
            states: &[0],
            step: 8,
            counter: 0xffff_ffff,
            saved: [0, 7],
            aligned: false,
            slot: 8,
            widths: &[(4, 4), (8, 0)],
            incoming: 48,
        },
        // A word fills the slot of a 32-bit list.
        Row {
            name: "32-bit pointer general",
            layout: of(Convention::Aapcs32),
            floating: false,
            offset: None,
            stack: 100,
            top: 104,
            fields: &[(100, 4)],
            states: &[0],
            step: 4,
            counter: 0xffff_ffff,
            saved: [0, 7],
            aligned: false,
            slot: 4,
            widths: &[(4, 0)],
            incoming: -8,
        },
        Row {
            name: "32-bit pointer floating",
            layout: of(Convention::Aapcs32),
            floating: true,
            offset: None,
            stack: 100,
            top: 108,
            fields: &[(100, 4)],
            states: &[0],
            step: 8,
            counter: 0xffff_ffff,
            saved: [0, 7],
            aligned: true,
            slot: 8,
            widths: &[(8, 0)],
            incoming: -8,
        },
    ];
    let slot = Expr::reg(STACK, 64);
    for row in rows {
        let list = List {
            floating: row.floating,
            pair: false,
            layout: row.layout,
            base: 100,
            sp: 0,
            named: 2,
        };
        let name = row.name;
        assert_eq!(list.offset(), row.offset, "{name}");
        assert_eq!(list.stack(), row.stack, "{name}");
        assert_eq!(
            list.base + row.layout.list.descriptor().tops[usize::from(row.floating)],
            row.top,
            "{name}"
        );
        assert_eq!(list.fields(), row.fields, "{name}");
        assert_eq!(list.states(), row.states, "{name}");
        assert_eq!(list.step(), row.step, "{name}");
        assert_eq!(list.counter(-1), Expr::number(row.counter), "{name}");
        assert_eq!(
            [list.saved(0), list.saved(7)],
            row.saved.map(|offset| address(TOP, offset)),
            "{name}"
        );
        let (argument, next) = list.overflow(slot.clone());
        if row.aligned {
            let aligned = Expr::bin(BinOp::And, address(STACK, 7), Expr::number(0xffff_fff8));
            assert_eq!(argument, aligned, "{name}");
            assert_eq!(
                next,
                Expr::bin(BinOp::Add, aligned, Expr::number(row.slot)),
                "{name}"
            );
        } else {
            assert_eq!(argument, slot, "{name}");
            assert_eq!(next, address(STACK, row.slot as i64), "{name}");
        }
        for width in [1, 2, 4, 8] {
            let start = row.widths.iter().find(|(taken, _)| *taken == width);
            assert_eq!(
                list.argument_width(width),
                start.is_some(),
                "{name} {width}"
            );
            let Some(&(_, start)) = start else {
                continue;
            };
            let big_endian = if start == 0 {
                slot.clone()
            } else {
                address(STACK, start as i64)
            };
            assert_eq!(
                list.argument_address(&slot, width, true),
                big_endian,
                "{name} {width}"
            );
            assert_eq!(
                list.argument_address(&slot, width, false),
                slot,
                "{name} {width}"
            );
        }
        assert_eq!(row.layout.incoming(2), row.incoming, "{name}");
    }
}

fn powerpc(floating: bool) -> List {
    List {
        floating,
        pair: false,
        layout: of(Convention::PowerPc),
        base: -20,
        sp: 1,
        named: 1,
    }
}

#[test]
fn a_32_bit_list_takes_the_low_word_of_an_address_as_the_address() {
    let pointer = List {
        layout: of(Convention::Aapcs32),
        ..powerpc(false)
    };
    for list in [&powerpc(false), &pointer] {
        for address in [
            address(1, -20),
            Expr::reg(TOP, 64),
            address(STACK, 4),
            Expr::bin(BinOp::And, address(STACK, 7), Expr::number(0xffff_fff8)),
        ] {
            assert_eq!(list.cut_to_word(address.clone()), address);
        }
    }
    let list = powerpc(false);
    // Not an address, nor rounded to a power of two.
    for value in [
        Expr::reg(5, 64),
        Expr::bin(BinOp::And, address(STACK, 7), Expr::number(0xffff_fff5)),
        Expr::bin(BinOp::And, address(STACK, 7), Expr::number(0x1_ffff_fff8)),
    ] {
        assert_eq!(
            list.cut_to_word(value.clone()),
            Expr::bin(BinOp::And, value, Expr::number(0xffff_ffff))
        );
    }
    let wide = List {
        layout: of(Convention::SysV),
        ..powerpc(false)
    };
    assert_eq!(
        wide.cut_to_word(address(1, -20)),
        Expr::bin(BinOp::And, address(1, -20), Expr::number(0xffff_ffff))
    );
}

#[test]
fn a_big_endian_state_reads_the_high_bytes_first() {
    let mut state = State {
        big_endian: true,
        ..State::default()
    };
    state.store(-20, 2, Expr::number(0x0100)).unwrap();
    assert_eq!(state.read(-20, 1), Some(Expr::number(1)));
    assert_eq!(state.read(-19, 1), Some(Expr::number(0)));
    state.big_endian = false;
    assert_eq!(state.read(-20, 1), Some(Expr::number(0)));
    assert_eq!(state.read(-19, 1), Some(Expr::number(1)));
}

#[test]
fn decided_selects_take_their_chosen_value() {
    let list = powerpc(false);
    let mut state = State::default();
    let select = |cond, lhs: u64| {
        Expr::choice(
            cond,
            Expr::number(lhs),
            Expr::number(7),
            Expr::number(1),
            Expr::number(0),
        )
    };
    assert_eq!(
        state.eval(&select(vlk_ir::ir::Cond::Hi, 8), &list),
        Some(Expr::number(1))
    );
    assert_eq!(
        state.eval(&select(vlk_ir::ir::Cond::Hi, 7), &list),
        Some(Expr::number(0))
    );
    let open = Expr::choice(
        vlk_ir::ir::Cond::Hi,
        Expr::reg(5, 64),
        Expr::number(7),
        Expr::number(1),
        Expr::number(0),
    );
    assert_eq!(state.eval(&open, &list), None);
}

/// A 32-bit list walked by an optimized loop: the entering block reads
/// the pointer and adds four, and each pass stores the pointer plus four
/// times the count back.
fn walked(entry: Expr, second_store: bool) -> FunctionIr {
    use vlk_ir::ir::{Block, Cond, RegRef};
    let sp = 29;
    let start = vlk_ir::ir::VARIABLE_BASE + 1;
    let counter = start + 1;
    let field = address(sp, -4);
    let assign = |index, value| Stmt::assign(RegRef { index, width: 32 }, value);
    let stored = Expr::bin(
        BinOp::Add,
        Expr::reg(start, 32),
        Expr::bin(BinOp::Shl, Expr::reg(counter, 32), Expr::number(2)),
    );
    let mut body = vec![Stmt::store(field.clone(), stored, 4)];
    if second_store {
        body.push(Stmt::store(field, Expr::number(0), 4));
    }
    body.push(assign(
        counter,
        Expr::bin(BinOp::Add, Expr::reg(counter, 32), Expr::number(1)),
    ));
    body.push(Stmt::brif(
        Cond::Ne,
        Expr::reg(counter, 32),
        Expr::reg(4, 32),
        1,
    ));
    let mut ir = FunctionIr::single_block(
        Isa::Mips32,
        vec![assign(start, entry), assign(counter, Expr::number(0))],
    );
    ir.code.blocks.push(Block {
        start: 1,
        stmts: body,
    });
    ir.code.blocks.push(Block {
        start: 2,
        stmts: vec![Stmt::ret(Expr::number(0))],
    });
    ir
}

#[test]
fn a_loop_that_stores_the_list_back_seeds_its_registers_from_the_list() {
    let list = List {
        floating: false,
        pair: false,
        layout: of(Convention::O32),
        base: -4,
        sp: 29,
        named: 1,
    };
    let read = Expr::Load {
        addr: Box::new(address(29, -4)),
        width: 4,
        signed: false,
    };
    let entry = Expr::bin(BinOp::Add, read.clone(), Expr::number(4));
    let seed = loop_seed(&walked(entry.clone(), false), &list, 1).expect("a seed");
    let start = vlk_ir::ir::VARIABLE_BASE + 1;
    assert_eq!(seed.symbols, [start + 1].into_iter().collect());
    // On entry to a pass the start is the list less four times the count,
    // plus the four the entering block added.
    assert_eq!(
        seed.values,
        vec![(
            start,
            Expr::bin(
                BinOp::Add,
                Expr::bin(
                    BinOp::Add,
                    Expr::reg(STACK, 64),
                    Expr::bin(
                        BinOp::Mul,
                        Expr::reg(start + 1, 32),
                        Expr::number(0xffff_fffc)
                    ),
                ),
                Expr::number(4),
            )
        )]
    );
    // Each pass cancels the count it stepped.
    let mut state = State {
        symbols: seed.symbols.clone(),
        bits: seed.bits,
        ..State::default()
    };
    state.regs.extend(seed.values);
    let stored = Expr::bin(
        BinOp::Add,
        Expr::reg(start, 32),
        Expr::bin(BinOp::Shl, Expr::reg(start + 1, 32), Expr::number(2)),
    );
    assert_eq!(state.eval(&stored, &list), Some(address(STACK, 4)));
    // A start not read from the list, or a second store to it, gives no
    // seed.
    assert!(loop_seed(&walked(Expr::reg(5, 32), false), &list, 1).is_none());
    assert!(
        loop_seed(
            &walked(Expr::bin(BinOp::Add, read, Expr::number(8)), false),
            &list,
            1
        )
        .is_none()
    );
    assert!(loop_seed(&walked(entry, true), &list, 1).is_none());
}

pub(super) const LIST: u16 = 7;
pub(super) const LIST_AT: u64 = 0x1_0000;
pub(super) const AREA_AT: u64 = 0x2_0000;

pub(super) fn variable(n: u16) -> u16 {
    vlk_ir::ir::VARIABLE_BASE + n
}

pub(super) fn value(n: u16, width: u8) -> Expr {
    Expr::reg(variable(n), width * 8)
}

pub(super) fn set(n: u16, width: u8, value: Expr) -> Stmt {
    Stmt::assign(
        RegRef {
            index: variable(n),
            width: width * 8,
        },
        value,
    )
}

pub(super) fn put(addr: Expr, value: Expr, width: u8) -> Stmt {
    Stmt::store(addr, value, width)
}

pub(super) fn read(addr: Expr, width: u8) -> Expr {
    Expr::Load {
        addr: Box::new(addr),
        width,
        signed: false,
    }
}

pub(super) fn field(offset: i64) -> Expr {
    address(LIST, offset)
}

pub(super) fn plus(expr: Expr, by: i64) -> Expr {
    Expr::bin(BinOp::Add, expr, Expr::number(by as u64))
}

pub(super) fn branch(cond: vlk_ir::ir::Cond, lhs: Expr, rhs: u64, target: u64) -> Stmt {
    Stmt::brif(cond, lhs, Expr::number(rhs), target)
}

pub(super) fn jump(target: u64) -> Stmt {
    Stmt::branch(target)
}

pub(super) fn give(value: Expr) -> Stmt {
    Stmt::ret(value)
}

pub(super) fn function(isa: Isa, big_endian: bool, blocks: Vec<Vec<Stmt>>) -> FunctionIr {
    let mut blocks = blocks.into_iter();
    let mut ir = FunctionIr::single_block(isa, blocks.next().expect("an entry block"));
    ir.big_endian = big_endian;
    for (start, stmts) in (ir.code.blocks[0].start + 1..).zip(blocks) {
        ir.code.blocks.push(vlk_ir::ir::Block { start, stmts });
    }
    ir
}

/// Fixed bytes for the list and the register save area, with `words` over
/// them.
pub(super) fn memory(words: &[(u64, u64)]) -> Vec<(u64, u64)> {
    let mut memory: Vec<(u64, u64)> = (LIST_AT..LIST_AT + 32)
        .step_by(8)
        .chain((AREA_AT - 0x100..AREA_AT + 0x100).step_by(8))
        .map(|at| (at, vlk_eval::eval::hash(17, at)))
        .collect();
    for (at, word) in words {
        let entry = memory
            .iter_mut()
            .find(|(place, _)| place == at)
            .expect("a word of the list");
        entry.1 = *word;
    }
    memory
}

/// Initial memory words and register values.
pub(super) type Entry = (Vec<(u64, u64)>, Vec<(u16, u64)>);

/// Runs `original` and `replaced` from each memory and register state and
/// requires the same result and the same final bytes wherever either wrote.
pub(super) fn same(original: &FunctionIr, replaced: &FunctionIr, states: &[Entry]) {
    use vlk_eval::eval::{self, Outcome};
    for (memory, registers) in states {
        let mut registers = registers.clone();
        registers.push((LIST, LIST_AT));
        let setup = eval::Setup {
            seed: 3,
            convention: eval::Convention {
                arguments: &[],
                clobbered: &[],
            },
            registers: &registers,
            memory,
            step_limit: 1024,
        };
        let initial = |at: u64| {
            let word = memory
                .iter()
                .find(|(place, _)| (*place..*place + 8).contains(&at))
                .expect("written bytes start known");
            (word.1 >> (8 * (at - word.0))) as u8
        };
        let finish = |ir: &FunctionIr| match eval::run(ir, &setup) {
            Outcome::Return { value, memory, .. } => (value, memory),
            other => panic!("{other:?}"),
        };
        let (expected, before) = finish(original);
        let (value, after) = finish(replaced);
        assert_eq!(value, expected, "{registers:x?} {memory:x?}");
        for at in before.keys().chain(after.keys()) {
            let byte = |written: &BTreeMap<u64, u8>| {
                written.get(at).copied().unwrap_or_else(|| initial(*at))
            };
            assert_eq!(byte(&before), byte(&after), "{at:x} {memory:x?}");
        }
    }
}

fn argument(isa: Isa, big_endian: bool, arg: Arg) -> FunctionIr {
    function(
        isa,
        big_endian,
        vec![vec![
            Stmt::machine(
                MachineInstruction::VaArg(arg),
                vec![Expr::reg(LIST, 64)],
                vec![RegRef {
                    index: variable(9),
                    width: arg.width * 8,
                }],
            ),
            give(value(9, arg.width)),
        ]],
    )
}

/// The overflow read every layout ends in: the argument at the pointer in
/// `field`, which then moves past it, the pointer first rounded up to
/// `alignment` where given.
fn overflow(field_at: i64, pointer: u8, width: u8, alignment: Option<u64>) -> Vec<Stmt> {
    let mut next = read(field(field_at), pointer);
    if let Some(alignment) = alignment {
        next = Expr::bin(
            BinOp::And,
            plus(next, alignment as i64 - 1),
            Expr::number(!(alignment - 1) & 0xffff_ffff),
        );
    }
    vec![
        set(4, pointer, next),
        put(
            field(field_at),
            plus(value(4, pointer), i64::from(width.max(pointer))),
            pointer,
        ),
        set(9, width, read(value(4, pointer), width)),
    ]
}

#[test]
fn each_va_arg_does_what_the_sequence_it_replaces_does() {
    use vlk_ir::ir::Cond;
    use vlk_ir::ir::va_list::Layout as Ir;
    let arg = |layout, float, width| Arg {
        layout,
        float,
        width,
        signed: false,
    };
    // System V: the count of the class at 0 or 4 is a byte offset into the
    // save area at 16, while it leaves room for one more register.
    for (float, count_at, limit, step, width) in [(false, 0, 40, 8, 4), (true, 4, 160, 16, 8)] {
        let mut taken = vec![
            set(2, 8, Expr::bin(BinOp::Add, read(field(16), 8), value(1, 4))),
            put(field(count_at), plus(value(1, 4), step), 4),
            set(9, width, read(value(2, 8), width)),
            jump(3),
        ];
        let mut past = overflow(8, 8, width, None);
        past.push(jump(3));
        let original = function(
            Isa::X86_64,
            false,
            vec![
                vec![
                    set(1, 4, read(field(count_at), 4)),
                    branch(Cond::Hi, value(1, 4), limit, 2),
                ],
                std::mem::take(&mut taken),
                past,
                vec![give(value(9, width))],
            ],
        );
        let states: Vec<_> = (0..=6)
            .flat_map(|gp| (3..=11).map(move |fp| (8 * gp, 16 * fp)))
            .map(|(gp, fp)| (memory(&[(LIST_AT, gp | fp << 32)]), Vec::new()))
            .collect();
        same(
            &original,
            &argument(Isa::X86_64, false, arg(Ir::SysV, float, width)),
            &states,
        );
    }
    // AAPCS64: the count at 24 or 28 is a negative offset below the top
    // at 8 or 16; the new count is stored before the test of whether it
    // still lies in the registers.
    for (float, count_at, top, step) in [(false, 24, 8, 8), (true, 28, 16, 16)] {
        let mut past = overflow(0, 8, 8, None);
        past.push(jump(4));
        let original = function(
            Isa::AArch64,
            false,
            vec![
                vec![
                    set(1, 4, read(field(count_at), 4)),
                    branch(Cond::Ge, value(1, 4), 0, 3),
                ],
                vec![
                    set(2, 4, plus(value(1, 4), step)),
                    put(field(count_at), value(2, 4), 4),
                    branch(Cond::Gt, value(2, 4), 0, 3),
                ],
                vec![
                    set(
                        3,
                        8,
                        Expr::bin(
                            BinOp::Add,
                            read(field(top), 8),
                            Expr::SignExtend {
                                value: Box::new(value(1, 4)),
                                width: 4,
                            },
                        ),
                    ),
                    set(9, 8, read(value(3, 8), 8)),
                    jump(4),
                ],
                past,
                vec![give(value(9, 8))],
            ],
        );
        let states: Vec<_> = (0..=8)
            .flat_map(|gp: i64| (0..=8).map(move |fp: i64| (-8 * gp, -16 * fp)))
            .map(|(gp, fp)| {
                let word = u64::from(gp as u32) | u64::from(fp as u32) << 32;
                (memory(&[(LIST_AT + 24, word)]), Vec::new())
            })
            .collect();
        same(
            &original,
            &argument(Isa::AArch64, false, arg(Ir::Aapcs64, float, 8)),
            &states,
        );
    }
    // 32-bit PowerPC: the count at 0 or 1 is of registers taken, eight of
    // each class, saved from the area at 8, the floating-point ones 32
    // bytes in; past them the count is set to eight, and a double is
    // rounded up to eight bytes.
    for (float, count_at, bias, scale, width, alignment) in
        [(false, 0, 0, 4, 4, None), (true, 1, 32, 8, 8, Some(8))]
    {
        let mut past = vec![put(field(count_at), Expr::number(8), 1)];
        past.extend(overflow(4, 4, width, alignment));
        past.push(jump(3));
        let original = function(
            Isa::PowerPc,
            true,
            vec![
                vec![
                    set(1, 4, read(field(count_at), 1)),
                    branch(Cond::Cs, value(1, 4), 8, 2),
                ],
                vec![
                    set(
                        2,
                        4,
                        plus(
                            Expr::bin(
                                BinOp::Add,
                                read(field(8), 4),
                                Expr::bin(BinOp::Mul, value(1, 4), Expr::number(scale)),
                            ),
                            bias,
                        ),
                    ),
                    put(field(count_at), plus(value(1, 4), 1), 1),
                    set(9, width, read(value(2, 4), width)),
                    jump(3),
                ],
                past,
                vec![give(value(9, width))],
            ],
        );
        let states: Vec<_> = (0..=8)
            .flat_map(|gp| (0..=8).map(move |fp| gp | fp << 8))
            .map(|counts| {
                let word = vlk_eval::eval::hash(5, counts) & !0xffff | counts;
                (memory(&[(LIST_AT, word)]), Vec::new())
            })
            .collect();
        same(
            &original,
            &argument(Isa::PowerPc, true, arg(Ir::PowerPc, float, width)),
            &states,
        );
    }
    // A `long long` there takes an even pair of registers: one past the
    // count, rounded down to even, is the first, while the pair is left;
    // the overflow area is rounded up to eight bytes. It is read a word at
    // a time, the high word first.
    let words = |at: Expr| {
        Expr::bin(
            BinOp::Or,
            Expr::bin(BinOp::Shl, read(at.clone(), 4), Expr::number(32)),
            read(
                Expr::bin(BinOp::And, plus(at, 4), Expr::number(0xffff_ffff)),
                4,
            ),
        )
    };
    let original = function(
        Isa::PowerPc,
        true,
        vec![
            vec![
                set(1, 4, plus(read(field(0), 1), 1)),
                branch(
                    Cond::Hi,
                    Expr::bin(BinOp::And, value(1, 4), Expr::number(0xff)),
                    7,
                    2,
                ),
            ],
            vec![
                set(
                    2,
                    4,
                    Expr::bin(
                        BinOp::Add,
                        read(field(8), 4),
                        Expr::bin(
                            BinOp::And,
                            Expr::bin(BinOp::Shl, value(1, 4), Expr::number(2)),
                            Expr::number(0x18),
                        ),
                    ),
                ),
                put(
                    field(0),
                    plus(Expr::bin(BinOp::And, value(1, 4), Expr::number(6)), 2),
                    1,
                ),
                set(9, 8, words(value(2, 4))),
                jump(3),
            ],
            vec![
                put(field(0), Expr::number(8), 1),
                set(
                    4,
                    4,
                    Expr::bin(
                        BinOp::And,
                        plus(read(field(4), 4), 7),
                        Expr::number(0xffff_fff8),
                    ),
                ),
                put(field(4), plus(value(4, 4), 8), 4),
                set(9, 8, words(value(4, 4))),
                jump(3),
            ],
            vec![give(value(9, 8))],
        ],
    );
    let states: Vec<_> = (0..=255)
        .map(|count| {
            let word = vlk_eval::eval::hash(5, count) & !0xff | count;
            (memory(&[(LIST_AT, word)]), Vec::new())
        })
        .collect();
    same(
        &original,
        &argument(Isa::PowerPc, true, arg(Ir::PowerPc, false, 8)),
        &states,
    );
    // A pointer to the next argument: eight bytes a slot, or four with a
    // double rounded up to eight, which i386 does not do.
    let pointer_cases = [
        (Isa::AArch64, 8, false, 4, None),
        (Isa::AArch64, 8, false, 8, None),
        (Isa::AArch64, 8, true, 8, None),
        (Isa::Mips32, 4, false, 4, None),
        (Isa::Mips32, 4, true, 8, Some(8)),
        (Isa::I386, 4, true, 8, None),
    ];
    for (isa, word, float, width, alignment) in pointer_cases {
        let mut sequence = overflow(0, word, width, alignment);
        sequence.push(give(value(9, width)));
        let original = function(isa, false, vec![sequence]);
        let layout = Ir::Pointer {
            word,
            pairs_aligned: isa != Isa::I386,
        };
        let states: Vec<_> = (0..8)
            .map(|seed| {
                let pointer = vlk_eval::eval::hash(seed, 1);
                (memory(&[(LIST_AT, pointer)]), Vec::new())
            })
            .collect();
        same(
            &original,
            &argument(isa, false, arg(layout, float, width)),
            &states,
        );
    }
}

/// The integer argument registers from position `first` to `count`, then
/// `floats` floating-point values, as the inputs of `va_start`.
fn saved_values(first: u16, count: u16, floats: u16) -> (Vec<Expr>, Vec<Expr>) {
    (
        (first..count).map(|n| value(20 + n, 8)).collect(),
        (0..floats).map(|n| value(40 + n, 8)).collect(),
    )
}

#[test]
fn each_va_start_does_what_the_sequence_it_replaces_does() {
    use vlk_ir::ir::Cond;
    use vlk_ir::ir::va_list::Layout as Ir;
    let started = |isa, big_endian, start: Start, inputs: Vec<Expr>| {
        function(
            isa,
            big_endian,
            vec![vec![
                Stmt::machine(MachineInstruction::VaStart(start), inputs, Vec::new()),
                give(Expr::number(0)),
            ]],
        )
    };
    let area = Expr::number(AREA_AT);
    let incoming = Expr::number(AREA_AT + 0x200);
    let guard = value(60, 8);
    let guarded = |stores: Vec<Stmt>, floats: Vec<Stmt>, list: Vec<Stmt>| {
        let mut entry = stores;
        entry.push(branch(
            Cond::Eq,
            Expr::bin(BinOp::And, guard.clone(), Expr::number(0xff)),
            0,
            2,
        ));
        let mut floats = floats;
        floats.push(jump(2));
        let mut list = list;
        list.push(give(Expr::number(0)));
        vec![entry, floats, list]
    };
    let states: Vec<_> = [0, 1, 0x100]
        .into_iter()
        .map(|guard| (memory(&[]), vec![(variable(60), guard)]))
        .collect();
    let at = |base: &Expr, by: i64| plus(base.clone(), by);
    // System V: rsi to r9 at 8 bytes each into the area, then xmm0 to xmm7
    // at 16 each from 48 when al is not zero.
    let (saved, floats) = saved_values(1, 6, 16);
    let original = function(
        Isa::X86_64,
        false,
        guarded(
            (1..)
                .zip(&saved)
                .map(|(n, v)| put(at(&area, 8 * n), v.clone(), 8))
                .collect(),
            (0..)
                .zip(&floats)
                .map(|(n, v)| put(at(&area, 48 + 8 * n), v.clone(), 8))
                .collect(),
            vec![
                put(field(0), Expr::number(8), 4),
                put(field(4), Expr::number(48), 4),
                put(field(8), incoming.clone(), 8),
                put(field(16), area.clone(), 8),
            ],
        ),
    );
    let mut inputs = vec![Expr::reg(LIST, 64), incoming.clone(), area.clone()];
    inputs.extend(saved.iter().chain(&floats).cloned());
    inputs.push(guard.clone());
    let start = Start {
        layout: Ir::SysV,
        named: 1,
        named_floats: 0,
        first: 1,
        floats: 8,
        guarded: true,
        again: false,
    };
    same(
        &original,
        &started(Isa::X86_64, false, start, inputs),
        &states,
    );
    // AAPCS64: x1 to x7 below the top of the integer area, q0 to q7 below
    // the top of the floating-point one, and the counts as negative offsets
    // from each top.
    let (integer_top, float_top) = (area.clone(), Expr::number(AREA_AT - 64));
    let (saved, floats) = saved_values(1, 8, 16);
    let mut stores: Vec<Stmt> = (1..)
        .zip(&saved)
        .map(|(n, v)| put(at(&integer_top, -8 * (8 - n)), v.clone(), 8))
        .collect();
    stores.extend((0..).zip(&floats).map(|(n, v)| {
        put(
            at(&float_top, -16 * (8 - n / 2) + 8 * (n % 2)),
            v.clone(),
            8,
        )
    }));
    stores.extend([
        put(field(0), incoming.clone(), 8),
        put(field(8), integer_top.clone(), 8),
        put(field(16), float_top.clone(), 8),
        put(field(24), Expr::number(u64::from(-56i32 as u32)), 4),
        put(field(28), Expr::number(u64::from(-128i32 as u32)), 4),
        give(Expr::number(0)),
    ]);
    let original = function(Isa::AArch64, false, vec![stores]);
    let mut inputs = vec![
        Expr::reg(LIST, 64),
        incoming.clone(),
        integer_top,
        float_top,
    ];
    inputs.extend(saved.iter().chain(&floats).cloned());
    let start = Start {
        layout: Ir::Aapcs64,
        named: 1,
        named_floats: 0,
        first: 1,
        floats: 8,
        guarded: false,
        again: false,
    };
    same(
        &original,
        &started(Isa::AArch64, false, start, inputs),
        &states,
    );
    // 32-bit PowerPC: r4 to r10 at 4 bytes each into the area, then f1 to
    // f8 at 8 each from 32 when the condition bit is set, and the counts
    // of registers taken.
    let (saved, floats) = saved_values(1, 8, 8);
    let original = function(
        Isa::PowerPc,
        true,
        guarded(
            (1..)
                .zip(&saved)
                .map(|(n, v)| put(at(&area, 4 * n), v.clone(), 4))
                .collect(),
            (0..)
                .zip(&floats)
                .map(|(n, v)| put(at(&area, 32 + 8 * n), v.clone(), 8))
                .collect(),
            vec![
                put(field(0), Expr::number(1), 1),
                put(field(1), Expr::number(0), 1),
                put(field(4), incoming.clone(), 4),
                put(field(8), area.clone(), 4),
            ],
        ),
    );
    let mut inputs = vec![Expr::reg(LIST, 64), incoming, area.clone()];
    inputs.extend(saved.iter().chain(&floats).cloned());
    inputs.push(guard.clone());
    let start = Start {
        layout: Ir::PowerPc,
        named: 1,
        named_floats: 0,
        first: 1,
        floats: 8,
        guarded: true,
        again: false,
    };
    same(
        &original,
        &started(Isa::PowerPc, true, start, inputs),
        &states,
    );
    // A pointer: a1 to a3 at 4 bytes each from the first unnamed argument,
    // which the list then points to.
    let (saved, _) = saved_values(1, 4, 0);
    let mut stores: Vec<Stmt> = (0..)
        .zip(&saved)
        .map(|(n, v)| put(at(&area, 4 * n), v.clone(), 4))
        .collect();
    stores.extend([put(field(0), area.clone(), 4), give(Expr::number(0))]);
    let original = function(Isa::Mips32, false, vec![stores]);
    let mut inputs = vec![Expr::reg(LIST, 64), area];
    inputs.extend(saved);
    let start = Start {
        layout: Ir::Pointer {
            word: 4,
            pairs_aligned: true,
        },
        named: 1,
        named_floats: 0,
        first: 1,
        floats: 0,
        guarded: false,
        again: false,
    };
    same(
        &original,
        &started(Isa::Mips32, false, start, inputs),
        &states,
    );
}

#[test]
fn word_pairs_are_read_at_once_where_nothing_between_changes_them() {
    let sp = vlk_arch::arch::stack_pointer(Isa::PowerPc);
    let pointer = value(3, 4);
    let low = read(
        Expr::bin(
            BinOp::And,
            plus(pointer.clone(), 4),
            Expr::number(0xffff_ffff),
        ),
        4,
    );
    let block = |between: Vec<Stmt>| {
        let mut stmts = vec![set(1, 4, low.clone())];
        stmts.extend(between);
        stmts.push(set(2, 4, read(pointer.clone(), 4)));
        stmts.push(give(Expr::bin(
            BinOp::Xor,
            value(1, 4),
            Expr::bin(BinOp::Shl, value(2, 4), Expr::number(1)),
        )));
        function(Isa::PowerPc, true, vec![stmts])
    };
    let original = block(Vec::new());
    let mut joined = original.clone();
    join_word_pairs(&mut joined, sp, &mut FxHashSet::default());
    let stmts = &joined.code.blocks[0].stmts;
    assert_eq!(stmts.len(), 4, "{stmts:?}");
    let pair = Expr::bin(
        BinOp::Or,
        Expr::bin(BinOp::Shl, read(pointer.clone(), 4), Expr::number(32)),
        low.clone(),
    );
    assert!(
        matches!(&stmts[0].kind, StmtKind::Assign { value, .. } if *value == pair),
        "{stmts:?}"
    );
    same(
        &original,
        &joined,
        &[(memory(&[]), vec![(variable(3), AREA_AT)])],
    );
    for between in [
        put(field(0), Expr::number(1), 1),
        set(3, 4, plus(pointer.clone(), 8)),
    ] {
        let original = block(vec![between]);
        let mut joined = original.clone();
        join_word_pairs(&mut joined, sp, &mut FxHashSet::default());
        let stmts = |ir: &FunctionIr| -> Vec<Vec<Stmt>> {
            ir.code
                .blocks
                .iter()
                .map(|block| block.stmts.clone())
                .collect()
        };
        assert_eq!(stmts(&joined), stmts(&original));
    }
}

#[test]
fn a_narrow_argument_is_signed_when_no_use_needs_its_upper_bits() {
    use vlk_ir::ir::va_list::Layout as Ir;
    use vlk_types::types::CType;
    let read = Stmt::machine(
        MachineInstruction::VaArg(Arg {
            layout: Ir::SysV,
            float: false,
            width: 4,
            signed: false,
        }),
        vec![Expr::reg(7, 64)],
        vec![RegRef {
            index: 9,
            width: 64,
        }],
    );
    let signed = |ir: &FunctionIr| {
        ir.code
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .find_map(|stmt| match &stmt.kind {
                StmtKind::Machine {
                    instruction: MachineInstruction::VaArg(arg),
                    ..
                } => Some(arg.signed),
                _ => None,
            })
            .unwrap()
    };
    let program = |ret_type, uses: Vec<Stmt>| {
        let mut stmts = vec![read.clone()];
        stmts.extend(uses);
        let mut ir = FunctionIr::single_block(Isa::X86_64, stmts);
        ir.declaration.ret_type = ret_type;
        ir
    };
    let sum = Stmt::assign(
        RegRef {
            index: 0,
            width: 64,
        },
        Expr::bin(BinOp::Add, Expr::reg(9, 64), Expr::reg(6, 64)),
    );
    let ret = Stmt::ret(Expr::reg(0, 64));
    // Used through a sum that only an `int` result keeps.
    let mut ir = program(CType::I32, vec![sum.clone(), ret.clone()]);
    sign_unextended_arguments(&mut ir);
    assert!(signed(&ir));
    // A 64-bit result keeps the bits the extension sets.
    let mut ir = program(CType::U64, vec![sum, ret]);
    sign_unextended_arguments(&mut ir);
    assert!(!signed(&ir));
    // So does a 64-bit store of it, though a 32-bit one does not.
    for (width, expected) in [(8, false), (4, true)] {
        let mut ir = program(
            CType::Void,
            vec![
                Stmt::store(Expr::reg(6, 64), Expr::reg(9, 64), width),
                Stmt::ret(Expr::number(0)),
            ],
        );
        sign_unextended_arguments(&mut ir);
        assert_eq!(signed(&ir), expected, "{width}");
    }
}

/// Whether `ir` reads variable `n`.
fn reads_variable(ir: &FunctionIr, n: u16) -> bool {
    ir.code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| vlk_ir::ir::visit::statement_reads(stmt).contains(&variable(n)))
}

#[test]
fn registers_that_hold_fields_of_the_list_are_read_from_it() {
    let list = |layout| List {
        layout,
        base: 0,
        sp: LIST,
        ..powerpc(false)
    };
    let from_list = |original: &FunctionIr, layout| {
        let mut replaced = original.clone();
        read_from_list(&mut replaced, &list(layout));
        replaced
    };
    let word = |words: &[(u64, u64)]| (memory(words), Vec::new());

    // The pointer read once and stored back past each of two arguments.
    let pointer = function(
        Isa::AArch64,
        false,
        vec![vec![
            set(1, 8, read(field(0), 8)),
            set(2, 8, plus(value(1, 8), 8)),
            put(field(0), value(2, 8), 8),
            set(3, 8, read(value(1, 8), 8)),
            set(2, 8, plus(value(1, 8), 16)),
            put(field(0), value(2, 8), 8),
            set(4, 8, read(plus(value(1, 8), 8), 8)),
            give(Expr::bin(BinOp::Sub, value(3, 8), value(4, 8))),
        ]],
    );
    let replaced = from_list(&pointer, of(Convention::AppleArm64));
    assert!(!reads_variable(&replaced, 1) && !reads_variable(&replaced, 2));
    same(&pointer, &replaced, &[word(&[(LIST_AT, AREA_AT)])]);

    // The count kept over a branch that stores it on one side only.
    let count = |stored: i64| {
        let step = |by| Expr::bin(BinOp::And, plus(value(1, 4), by), Expr::number(0xffff_ffff));
        function(
            Isa::X86_64,
            false,
            vec![
                vec![
                    set(1, 8, read(field(0), 4)),
                    branch(vlk_ir::ir::Cond::Hi, value(1, 4), 40, 2),
                ],
                vec![set(1, 8, step(8)), put(field(0), step(stored), 4), jump(2)],
                vec![give(plus(value(1, 8), 1))],
            ],
        )
    };
    let states: Vec<_> = [8, 40, 48, 0xffff_fffc]
        .map(|count| word(&[(LIST_AT, count)]))
        .into();
    let kept = count(0);
    let replaced = from_list(&kept, of(Convention::SysV));
    assert!(!reads_variable(&replaced, 1));
    same(&kept, &replaced, &states);
    // What is stored is not what the register holds.
    let apart = count(8);
    let replaced = from_list(&apart, of(Convention::SysV));
    assert!(reads_variable(&replaced, 1));
    same(&apart, &replaced, &states);

    // A register may hold bits the field does not, which a use that drops
    // them does not need.
    let narrow = |used: Expr| {
        function(
            Isa::PowerPc,
            true,
            vec![vec![put(field(0), value(1, 4), 1), give(used)]],
        )
    };
    let entry = [(memory(&[]), vec![(variable(1), 0x1234_5678)])];
    let masked = narrow(Expr::bin(BinOp::And, plus(value(1, 4), 1), Expr::number(6)));
    let replaced = from_list(&masked, of(Convention::PowerPc));
    assert_eq!(
        replaced.code.blocks[0].stmts[1],
        give(Expr::bin(
            BinOp::And,
            plus(read(field(0), 1), 1),
            Expr::number(6)
        ))
    );
    same(&masked, &replaced, &entry);
    let whole = narrow(plus(value(1, 4), 1));
    assert!(reads_variable(
        &from_list(&whole, of(Convention::PowerPc)),
        1
    ));
}

#[test]
fn a_store_that_may_reach_the_list_ends_what_registers_hold() {
    let list = List {
        layout: of(Convention::AppleArm64),
        base: 0,
        sp: LIST,
        ..powerpc(false)
    };
    let stored = |kept_at| {
        function(
            Isa::AArch64,
            false,
            vec![vec![
                put(field(kept_at), field(0), 8),
                set(1, 8, read(field(0), 8)),
                put(value(5, 8), Expr::number(1), 8),
                give(value(1, 8)),
            ]],
        )
    };
    // What the list itself holds points to arguments, never to the list.
    for (kept_at, taken) in [(-16, true), (0, false)] {
        let mut ir = stored(kept_at);
        read_from_list(&mut ir, &list);
        assert_eq!(reads_variable(&ir, 1), taken);
    }
}

/// The splits of `ir`, whose arguments past the parameters start at 16.
fn splits(ir: &FunctionIr, declared: bool) -> Vec<FunctionIr> {
    let layout = joined(16);
    let facts = Facts {
        format: None,
        declared_variadic: declared,
        takes_list: &|_| None,
    };
    split_setups(
        ir,
        layout,
        &facts,
        declared,
        LIST,
        &mut FxHashSet::default(),
    )
}

fn uses_arguments(ir: &FunctionIr) -> bool {
    ir.code.blocks[1..]
        .iter()
        .flat_map(|block| &block.stmts)
        .flat_map(Stmt::operands)
        .any(|expr| mentions_arguments(expr, 16, LIST))
}

#[test]
fn a_setup_that_reads_an_argument_reads_it_through_the_list() {
    let first = |stored_first: bool, moved_first: bool| {
        // The slot of the list is at -8.
        let argument = Expr::bin(BinOp::And, field(16 + 7), Expr::number(!7));
        let mut stmts = vec![put(field(16), value(5, 8), 8)];
        if stored_first {
            stmts.push(put(field(-8), field(16), 8));
        }
        stmts.push(set(1, 8, argument));
        let load = set(2, 8, read(value(1, 8), 8));
        let moved = put(field(-8), plus(value(1, 8), 8), 8);
        stmts.extend(if moved_first {
            [moved, load]
        } else {
            [load, moved]
        });
        stmts.push(give(plus(value(2, 8), 1)));
        function(Isa::RiscV64, false, vec![stmts])
    };
    let mut words = memory(&[]);
    words.push((LIST_AT - 8, 0));
    let states = [(words, vec![(variable(5), 0x1234)])];
    for (stored, moved) in [(false, false), (false, true), (true, false), (true, true)] {
        let ir = first(stored, moved);
        let [split] = splits(&ir, true).try_into().expect("one slot");
        assert_eq!(
            split.code.blocks[0].stmts.last(),
            Some(&put(field(-8), field(16), 8))
        );
        assert!(!uses_arguments(&split), "{}", split.render());
        same(&ir, &split, &states);
    }

    // A slot that held something else keeps it.
    let mut ir = first(false, false);
    ir.code.blocks[0]
        .stmts
        .insert(0, put(field(-8), value(5, 8), 8));
    assert!(splits(&ir, true).is_empty());
}

#[test]
fn arguments_read_without_a_list_get_one_when_they_are_read_in_order() {
    let reading = |offsets: &[i64]| {
        let mut stmts: Vec<_> = (1..)
            .zip(offsets)
            .map(|(n, offset)| set(n, 8, read(field(*offset), 8)))
            .collect();
        stmts.push(give(plus(value(1, 8), 1)));
        function(Isa::AArch64, false, vec![stmts])
    };
    let ir = reading(&[16, 24]);
    let [split] = splits(&ir, true).try_into().expect("a list");
    assert!(!uses_arguments(&split), "{}", split.render());
    let moves = split
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter(|stmt| matches!(&stmt.kind, StmtKind::Store { .. }))
        .count();
    assert_eq!(moves, 3);
    // Only a declaration tells them from parameters on the stack, and a list
    // does not read the second alone, or before the first.
    assert!(splits(&ir, false).is_empty());
    for offsets in [&[24][..], &[24, 16]] {
        assert!(splits(&reading(offsets), true).is_empty(), "{offsets:?}");
    }
    // One read again is read from the list once.
    let ir = reading(&[16, 16]);
    let [split] = splits(&ir, true).try_into().expect("a list");
    let stores = split
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter(|stmt| matches!(&stmt.kind, StmtKind::Store { .. }))
        .count();
    assert_eq!(stores, 2, "{}", split.render());
    assert!(!uses_arguments(&split), "{}", split.render());
}

#[test]
fn a_call_takes_the_list_past_the_arguments_read_before() {
    let program = vlk_program::program::Program::new(vlk_loader::loader::Image::from_code(
        Isa::RiscV64,
        0,
        Vec::new(),
    ));
    let call = |taken: i64| {
        let mut call = crate::lift::call(
            vlk_types::types::CallKind::Invoke,
            &program,
            &|_| Default::default(),
            Some(0x1000),
            0,
        );
        if let StmtKind::Call(Call { args, .. }) = &mut call.kind {
            *args = Some(vec![value(1, 8), field(taken)]);
        }
        let stmts = vec![
            set(1, 8, read(field(16), 8)),
            put(field(-8), field(24), 8),
            call,
            give(Expr::number(0)),
        ];
        let mut ir = function(Isa::RiscV64, false, vec![stmts]);
        ir.declaration.convention = Convention::Lp64;
        splits(&ir, true)
    };
    let taken = |split: &FunctionIr| {
        split.code.blocks[1].stmts.iter().any(|stmt| {
            matches!(&stmt.kind, StmtKind::Call(Call { args: Some(args), .. })
                if matches!(&args[1], Expr::Load { addr, .. }
                    if slot(addr, LIST).is_some_and(|at| at < 0)))
        })
    };
    assert!(call(24).iter().any(taken));
    // The list stands at neither the argument read nor the one after next.
    for other in [16, 32] {
        assert!(!call(other).iter().any(taken), "{other}");
    }
}

#[test]
fn bits_the_entry_alignment_leaves_clear_are_added() {
    let normalized = |convention, offset, bits| {
        let or = Expr::unfolded(BinOp::Or, field(offset), Expr::number(bits));
        let mut ir = function(Isa::RiscV64, false, vec![vec![give(or)]]);
        ir.declaration.convention = convention;
        normalize_addresses(&mut ir, LIST);
        ir.code.blocks[0].stmts[0]
            .operands()
            .into_iter()
            .next()
            .and_then(|expr| slot(expr, LIST))
    };
    assert_eq!(normalized(Convention::Lp64, -48, 8), Some(-40));
    // The bit is set already, or the alignment does not reach it.
    assert_eq!(normalized(Convention::Lp64, -40, 8), None);
    assert_eq!(normalized(Convention::Lp64, -48, 16), None);
    assert_eq!(normalized(Convention::SysV, -48, 8), None);
    assert_eq!(normalized(Convention::SysV, -40, 8), Some(-32));
}

#[test]
fn a_register_is_read_as_what_it_holds_until_it_changes() {
    let argument = Convention::Lp64.arguments()[1];
    let copy = |width| Expr::Reg {
        index: variable(1),
        width,
    };
    let mut stmts = vec![
        set(1, 8, Expr::reg(argument, 64)),
        put(field(-8), copy(64), 8),
        set(1, 8, field(16)),
        put(field(-16), copy(64), 8),
        // Half of an address is no address.
        put(field(-24), copy(32), 4),
        set(1, 8, Expr::number(1)),
        put(field(-32), copy(64), 8),
    ];
    forward(&mut stmts, &[argument], (LIST, 64));
    let stored = |position: usize| match &stmts[position].kind {
        StmtKind::Store { value, .. } => value.clone(),
        _ => unreachable!(),
    };
    assert_eq!(stored(1), Expr::reg(argument, 64));
    assert_eq!(stored(3), field(16));
    assert_eq!(stored(4), copy(32));
    assert_eq!(stored(6), copy(64));
}

#[test]
fn registers_past_the_parameters_are_read_where_a_list_would_find_them() {
    let layout = joined(16);
    let saved = |big_endian: bool, stmts: Vec<Stmt>| {
        let mut ir = function(Isa::RiscV64, big_endian, vec![stmts]);
        ir.declaration.convention = Convention::Lp64;
        let mut used = FxHashSet::from_iter([variable(1), variable(2)]);
        let saved = read_registers_from_saves(&ir, layout, LIST, &mut used);
        (ir, saved)
    };
    let arguments = Convention::Lp64.arguments();
    let argument = |position: usize, width| Expr::reg(arguments[position], width);
    let states: [Entry; 1] = [(
        memory(&[]),
        (0..)
            .zip(arguments)
            .map(|(n, register)| (*register, 0x8765_4321_0000_0007 + n))
            .collect(),
    )];
    for big_endian in [false, true] {
        // The first whole, the second in its low half alone.
        let low = Expr::bin(BinOp::And, argument(1, 64), Expr::number(0xffff_ffff));
        let (ir, read) = saved(
            big_endian,
            vec![give(Expr::bin(BinOp::Sub, argument(0, 64), low))],
        );
        let read = read.expect("both read from their saves");
        assert_eq!(read.code.blocks[0].stmts.len(), arguments.len() + 3);
        let widths: Vec<_> = read.code.blocks[0].stmts[arguments.len()..][..2]
            .iter()
            .map(|stmt| match &stmt.kind {
                StmtKind::Assign {
                    value: Expr::Load { width, .. },
                    ..
                } => *width,
                _ => panic!("{}", read.render()),
            })
            .collect();
        assert_eq!(widths, [8, 4]);
        let value = |ir: &FunctionIr| {
            let setup = vlk_eval::eval::Setup {
                seed: 3,
                convention: vlk_eval::eval::Convention {
                    arguments: &[],
                    clobbered: &[],
                },
                registers: &[(LIST, LIST_AT), states[0].1[0], states[0].1[1]],
                memory: &states[0].0,
                step_limit: 1000,
            };
            match vlk_eval::eval::run(ir, &setup) {
                vlk_eval::eval::Outcome::Return { value, .. } => value,
                other => panic!("{other:?}"),
            }
        };
        assert_eq!(value(&ir), value(&read));
        // Saved, and its low half read back from there.
        let (ir, read) = saved(
            big_endian,
            vec![
                put(field(16), argument(0, 64), 8),
                give(Expr::Load {
                    addr: Box::new(field(16 + padding(8, 4, big_endian))),
                    width: 4,
                    signed: true,
                }),
            ],
        );
        let read = read.expect("read from its save");
        assert_eq!(value(&ir), value(&read));
    }
    // One left out, one written before it is read, and a save area used for
    // something else.
    for stmts in [
        vec![give(argument(1, 64))],
        vec![
            Stmt::assign(
                RegRef {
                    index: arguments[0],
                    width: 64,
                },
                Expr::number(1),
            ),
            give(argument(0, 64)),
        ],
        vec![put(field(24), Expr::number(1), 8), give(argument(0, 64))],
    ] {
        assert!(saved(false, stmts).1.is_none());
    }
}

#[test]
fn an_argument_read_where_it_arrives_is_recovered() {
    for (isa, convention) in [
        (Isa::RiscV64, Convention::Lp64),
        (Isa::PowerPc64, Convention::Elfv2),
    ] {
        let arguments = convention.arguments();
        let mut ir = FunctionIr::single_block(
            isa,
            vec![give(Expr::bin(
                BinOp::Add,
                Expr::reg(arguments[1], 64),
                Expr::reg(arguments[0], 64),
            ))],
        );
        ir.declaration.convention = convention;
        ir.declaration.variadic = true;
        ir.declaration.params = vec![vlk_types::types::Param {
            index: arguments[0],
            ty: CType::I64,
            name: "count".to_owned(),
        }];
        let facts = Facts {
            format: Some(Format::Elf),
            declared_variadic: false,
            takes_list: &|_| None,
        };
        recover(&mut ir, &facts);
        let instructions: Vec<_> = ir.code.blocks[0]
            .stmts
            .iter()
            .filter(|stmt| matches!(&stmt.kind, StmtKind::Machine { .. }))
            .collect();
        assert_eq!(instructions.len(), 2, "{}", ir.render());
    }
}

#[test]
fn registers_are_saved_once_where_the_function_starts_with_its_loop() {
    let argument = Expr::reg(Convention::Lp64.arguments()[0], 64);
    let mut ir = function(
        Isa::RiscV64,
        false,
        vec![
            vec![
                put(Expr::number(0x4000), argument.clone(), 8),
                branch(vlk_ir::ir::Cond::Ne, value(1, 8), 0, 0),
            ],
            vec![give(argument)],
        ],
    );
    ir.declaration.convention = Convention::Lp64;
    let layout = joined(16);
    let mut used = FxHashSet::from_iter([variable(1)]);
    let read = read_registers_from_saves(&ir, layout, LIST, &mut used).expect("read from saves");
    let entry = &read.code.blocks[0];
    assert_eq!(vlk_ir::ir::cfg::Cfg::of(&read).entries(entry.start), 0);
    assert_eq!(entry.stmts.len(), Convention::Lp64.arguments().len() + 1);
}

#[test]
fn a_number_is_stored_as_wide_as_the_store() {
    let ir = FunctionIr::single_block(Isa::AArch64, vec![Stmt::ret(Expr::number(0))]);
    let mut state = State::new(&ir);
    // A count of -48, computed in 64 bits and stored in 32.
    state.store(-8, 4, Expr::number(-48i64 as u64)).unwrap();
    assert_eq!(state.read(-8, 4), Some(Expr::number(0xffff_ffd0)));
}

#[test]
fn a_narrow_read_of_a_wider_store_is_a_part_of_what_was_stored() {
    let list = powerpc(false);
    let slot = |offset, width, signed| Expr::Load {
        addr: Box::new(address(1, offset)),
        width,
        signed,
    };
    let mut state = State::default();
    let stored = Expr::reg(5, 64);
    state.store(-20, 8, stored.clone()).unwrap();
    assert_eq!(
        state.eval(&slot(-20, 4, false), &list),
        Some(stored.clone().low(32))
    );
    assert_eq!(
        state.eval(&slot(-16, 2, false), &list),
        Some(Expr::bin(BinOp::Shr, stored.clone(), Expr::number(32)).low(16))
    );
    // Half of it is what the slot held before.
    let unknown = Some(Expr::reg(super::UNKNOWN, 64));
    assert_eq!(state.eval(&slot(-24, 8, false), &list), unknown);
    let apart = slot(-28, 8, false);
    assert_eq!(state.eval(&apart, &list), Some(apart));
    // The sign is that of the bytes read.
    state.store(-20, 2, stored.clone()).unwrap();
    assert_eq!(
        state.eval(&slot(-20, 2, true), &list),
        Some(Expr::SignExtend {
            value: Box::new(stored),
            width: 2,
        })
    );
}

#[test]
fn a_read_across_stored_constants_joins_them() {
    let [first, second] = [0x11, 0x2233].map(Expr::number);
    let slots = [((-4, 1), &first), ((-3, 2), &second)];
    let read = |field, big_endian| super::stored(slots.into_iter(), field, big_endian);
    assert_eq!(read((-4, 2), false), Some(Expr::number(0x3311)));
    assert_eq!(read((-4, 2), true), Some(Expr::number(0x1122)));
    assert_eq!(read((-2, 1), true), Some(Expr::number(0x33)));
    // The last byte is none that was stored.
    assert_eq!(read((-4, 4), false), Some(Expr::reg(super::UNKNOWN, 64)));
    assert_eq!(read((-8, 4), false), None);
}
