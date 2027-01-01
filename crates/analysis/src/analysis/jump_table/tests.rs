use super::*;
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::{Call, Cond, RegRef};

#[test]
fn absolute32_entries_are_unsigned_and_checked() {
    let start = 0x8000_0000u64;
    let mut bytes = vec![0; 40];
    bytes[16..20].copy_from_slice(&((start + 32) as u32).to_le_bytes());
    let program = vlk_program::program::Program::new(Image::from_code(
        vlk_base::target::Isa::I386,
        start,
        bytes,
    ));
    let block = |table| Block {
        start,
        stmts: vec![Stmt::jump(Expr::load(Expr::number(table), 4))],
    };
    let recovered = recover(
        &[block(start + 16)],
        &program,
        start..start + 40,
        &FxHashSet::default(),
    );
    assert_eq!(recovered.len(), 1);
    assert_eq!(recovered[0].cases, [(0, start + 32)]);
    assert_eq!(recovered[0].table, (start + 16, 4));
    for table in [start + 20, start + 38, u64::MAX - 1] {
        assert!(
            recover(
                &[block(table)],
                &program,
                start..start + 40,
                &FxHashSet::default()
            )
            .is_empty()
        );
    }
    // Only an index times four reads whole entries.
    for (stride, found) in [(1, 0), (2, 0), (4, 1), (8, 0)] {
        let target = Expr::load(
            Expr::bin(
                BinOp::And,
                Expr::bin(
                    BinOp::Add,
                    Expr::bin(BinOp::Mul, Expr::reg(0, 32), Expr::number(stride)),
                    Expr::number(0xffff_ffff_8000_0010),
                ),
                Expr::number(0xffff_ffff),
            ),
            4,
        );
        let mut words = vec![0; 40];
        for at in [16, 20, 24] {
            words[at..at + 4].copy_from_slice(&((start + 32) as u32).to_le_bytes());
        }
        let program = vlk_program::program::Program::new(Image::from_code(
            vlk_base::target::Isa::I386,
            start,
            words,
        ));
        let block = Block {
            start,
            stmts: vec![Stmt::jump(target)],
        };
        let recovered = recover(&[block], &program, start..start + 40, &FxHashSet::default());
        assert_eq!(recovered.len(), found, "{stride}");
        for table in recovered {
            assert_eq!(table.index, Expr::reg(0, 32));
            assert_eq!(table.table, (start + 16, 12));
        }
    }
}

#[test]
fn an_index_of_one_value_reads_its_entry_from_data_never_written() {
    let start = 0x8000_0000u64;
    let mut bytes = vec![0; 40];
    bytes[16..20].copy_from_slice(&((start + 32) as u32).to_le_bytes());
    let mut image = Image::from_code(vlk_base::target::Isa::I386, start, bytes);
    image.constant_sections.push(start + 16..start + 24);
    let program = vlk_program::program::Program::new(image);
    let blocks = [Block {
        start,
        stmts: vec![
            Stmt::assign(
                vlk_ir::ir::RegRef::new(0, 64),
                Expr::load(Expr::number(start + 16), 4),
            ),
            Stmt::jump(Expr::reg(0, 32)),
        ],
    }];
    let recovered = recover(&blocks, &program, start..start + 40, &FxHashSet::default());
    assert_eq!(recovered.len(), 1);
    assert_eq!(recovered[0].cases, [(0, start + 32)]);
    assert_eq!(recovered[0].table, (start + 16, 4));
}

const START: u64 = 0x2_0000;

/// Three 4-byte offsets at `START + 8` to cases on either side of the table,
/// and the jump through them, added in 32 bits, on `r0`.
fn offsets_table() -> (vlk_program::program::Program, Expr) {
    let table = START + 8;
    let mut bytes = vec![0; 64];
    for (position, case) in [START + 32, START + 40, START].into_iter().enumerate() {
        let offset = (case as u32).wrapping_sub(table as u32);
        bytes[8 + position * 4..12 + position * 4].copy_from_slice(&offset.to_le_bytes());
    }
    // What follows the table reads as an offset far outside the code.
    bytes[20..24].copy_from_slice(&0xe59f_0430u32.to_le_bytes());
    let program = vlk_program::program::Program::new(Image::from_code(
        vlk_base::target::Isa::Arm32,
        START,
        bytes,
    ));
    let entry = Expr::load(
        low(Expr::bin(
            BinOp::Add,
            Expr::number(table),
            Expr::bin(BinOp::Shl, Expr::reg(0, 32), Expr::number(2)),
        )),
        4,
    );
    (
        program,
        low(Expr::bin(BinOp::Add, Expr::number(table), low(entry))),
    )
}

fn low(value: Expr) -> Expr {
    Expr::bin(BinOp::And, value, Expr::number(0xffff_ffff))
}

#[test]
fn offsets_added_in_32_bits_reach_cases_on_either_side_of_the_table() {
    let (program, target) = offsets_table();
    let block = Block {
        start: START,
        stmts: vec![Stmt::jump(target)],
    };
    let recovered = recover(&[block], &program, START..START + 64, &FxHashSet::default());
    assert_eq!(recovered.len(), 1);
    assert_eq!(
        recovered[0].cases,
        [(0, START + 32), (1, START + 40), (2, START)]
    );
}

#[test]
fn an_index_scaled_by_a_shift_up_and_a_shorter_shift_down_counts_entries() {
    // Four 4-byte offsets at start + 64, each to its own case; the
    // index is `(x << 32) >> 30`, four times the low half of x.
    let start = 0x2_0000u64;
    let table = start + 64;
    let cases = [start + 8, start + 16, start + 24, start + 32];
    let mut bytes = vec![0; 96];
    for (position, case) in cases.into_iter().enumerate() {
        let offset = (case as u32).wrapping_sub(table as u32);
        bytes[64 + position * 4..68 + position * 4].copy_from_slice(&offset.to_le_bytes());
    }
    let mut program = vlk_program::program::Program::new(Image::from_code(
        vlk_base::target::Isa::RiscV64,
        start,
        bytes,
    ));
    program.image_mut().sections[0].read_only = true;
    let scaled = Expr::unfolded(
        BinOp::Shr,
        Expr::unfolded(BinOp::Shl, Expr::reg(0, 64), Expr::number(32)),
        Expr::number(30),
    );
    let entry = Expr::Load {
        addr: Box::new(Expr::bin(BinOp::Add, scaled, Expr::number(table))),
        width: 4,
        signed: true,
    };
    let check = Block {
        start,
        stmts: vec![Stmt::brif(
            Cond::Cc,
            Expr::number(3),
            Expr::reg(0, 64),
            start + 40,
        )],
    };
    let dispatch = Block {
        start: start + 4,
        stmts: vec![Stmt::jump(Expr::bin(
            BinOp::Add,
            entry,
            Expr::number(table),
        ))],
    };
    let recovered = recover(
        &[check, dispatch],
        &program,
        start..start + 64,
        &FxHashSet::default(),
    );
    assert_eq!(recovered.len(), 1);
    assert_eq!(
        recovered[0].cases,
        [
            (0, start + 8),
            (1, start + 16),
            (2, start + 24),
            (3, start + 32)
        ]
    );
}

#[test]
fn a_byte_table_ends_at_its_first_case_and_at_a_case_inside_itself() {
    let start = 0x2_0000u64;
    let table = start + 4;
    let byte_table = |entries: &[u8]| {
        let mut bytes = vec![0xff; 64];
        bytes[4..4 + entries.len()].copy_from_slice(entries);
        let mut program = vlk_program::program::Program::new(Image::from_code(
            vlk_base::target::Isa::Arm32,
            start,
            bytes,
        ));
        program.image_mut().arm_modes.insert(start, ArmMode::Thumb);
        let low = |value| Expr::bin(BinOp::And, value, Expr::number(0xffff_ffff));
        let entry = Expr::load(
            low(Expr::bin(
                BinOp::Add,
                Expr::number(table),
                low(Expr::reg(0, 32)),
            )),
            1,
        );
        let block = Block {
            start,
            stmts: vec![Stmt::jump(low(Expr::bin(
                BinOp::Add,
                Expr::number(table | 1),
                Expr::bin(BinOp::Shl, entry, Expr::number(1)),
            )))],
        };
        recover(&[block], &program, start..start + 64, &FxHashSet::default())
            .into_iter()
            .map(|table| table.cases)
            .collect::<Vec<_>>()
    };
    // Four entries; the first case begins right after them, so the byte
    // there, which would read as a fifth entry, is code.
    assert_eq!(
        byte_table(&[2, 5, 9, 12, 6]),
        [vec![
            (0, table + 4),
            (1, table + 10),
            (2, table + 18),
            (3, table + 24)
        ]]
    );
    // Three entries and a padding byte, whose case would be the table.
    assert_eq!(
        byte_table(&[4, 6, 8, 0, 7]),
        [vec![(0, table + 8), (1, table + 12), (2, table + 16)]]
    );
}

/// The lowest bit of an ARM jump's target selects the instruction set, which is that of
/// the code there or the jump leaves the function.
#[test]
fn a_thumb_table_reached_only_through_another_is_found() {
    // Each byte counts halfwords from its own table: the first leads to the second jump.
    let start = 0x2_0000u64;
    let mut bytes = vec![0; 32];
    (bytes[8], bytes[12]) = (4, 6);
    let mut program =
        vlk_program::program::Program::new(Image::from_code(Isa::Arm32, start, bytes));
    program.image_mut().arm_modes.insert(start, ArmMode::Thumb);
    let block = |at: u64, table: u64| {
        let entry = Expr::load(Expr::number(table), 1);
        let distance = Expr::bin(BinOp::Shl, entry, Expr::number(1));
        Block {
            start: at,
            stmts: vec![Stmt::jump(Expr::bin(
                BinOp::Add,
                Expr::number(table | 1),
                distance,
            ))],
        }
    };
    let blocks = [
        block(start, start + 8),
        block(start + 16, start + 12),
        Block {
            start: start + 24,
            stmts: returned(),
        },
    ];
    let recovered = recover(&blocks, &program, start..start + 32, &FxHashSet::default());
    let targets: Vec<u64> = recovered.iter().flat_map(JumpTable::targets).collect();
    assert_eq!(targets, [start + 16, start + 24]);
}

#[test]
fn a_table_of_functions_is_none_of_cases() {
    use vlk_loader::loader::{Function, NameSource};
    let start = 0x2_0000u64;
    let words = [start + 0x40, start + 0x48, start + 0x50];
    let mut bytes = vec![0; 0x80];
    for (position, word) in words.iter().enumerate() {
        bytes[0x60 + 8 * position..][..8].copy_from_slice(&word.to_le_bytes());
    }
    let index = Expr::bin(BinOp::And, Expr::reg(0, 64), Expr::number(1));
    let entry = Expr::bin(
        BinOp::Add,
        Expr::bin(BinOp::Mul, index, Expr::number(8)),
        Expr::number(start + 0x60),
    );
    let sp = RegRef::new(
        vlk_arch::arch::stack_pointer(vlk_base::target::Isa::X86_64),
        64,
    );
    let moved = |by: u64| {
        Stmt::assign(
            sp,
            Expr::bin(
                BinOp::Add,
                Expr::Reg {
                    index: sp.index,
                    width: 64,
                },
                Expr::number(by),
            ),
        )
    };
    // The function ends at +0x20, where another starts, or runs up to that at +0x40; the
    // jump is made with the stack as on entry, or with a frame open.
    for (next, released, found) in [(0x20, true, 0), (0x40, true, 1), (0x20, false, 1)] {
        let image = Image::from_code(vlk_base::target::Isa::X86_64, start, bytes.clone());
        let mut program = vlk_program::program::Program::new(image);
        let functions = &mut program.image_mut().functions;
        functions.clear();
        for (addr, size) in [(start, 0x20), (start + next, 8)] {
            functions.insert(
                addr,
                Function {
                    addr,
                    size: Some(size),
                    size_estimated: false,
                    name: None,
                    aliases: Vec::new(),
                    library: None,
                    sources: vec![NameSource::Prologue],
                },
            );
        }
        let opened = vec![moved(8u64.wrapping_neg()), Stmt::branch(start + 8)];
        let mut stmts = Vec::new();
        stmts.extend(released.then(|| moved(8)));
        stmts.push(Stmt::jump(Expr::load(entry.clone(), 8)));
        let recovered = recover(
            &[
                Block {
                    start,
                    stmts: opened,
                },
                Block {
                    start: start + 8,
                    stmts,
                },
            ],
            &program,
            start..start + 0x80,
            &FxHashSet::default(),
        );
        assert_eq!(recovered.len(), found, "{next:#x} {released}");
    }
}

#[test]
fn an_entry_that_selects_the_other_instruction_set_is_no_case() {
    let start = 0x2_0000u64;
    for (mode, word, cases) in [
        (ArmMode::Arm, start + 16, vec![(0, start + 16)]),
        (ArmMode::Arm, start + 17, vec![]),
        // No A32 instruction lies there.
        (ArmMode::Arm, start + 18, vec![]),
        (ArmMode::Thumb, start + 17, vec![(0, start + 16)]),
        (ArmMode::Thumb, start + 16, vec![]),
    ] {
        let mut bytes = vec![0; 32];
        bytes[8..12].copy_from_slice(&(word as u32).to_le_bytes());
        let mut program =
            vlk_program::program::Program::new(Image::from_code(Isa::Arm32, start, bytes));
        program.image_mut().arm_modes.insert(start, mode);
        let block = Block {
            start,
            stmts: vec![Stmt::jump(Expr::load(Expr::number(start + 8), 4))],
        };
        let recovered = recover(&[block], &program, start..start + 32, &FxHashSet::default());
        let found: Vec<_> = recovered
            .into_iter()
            .flat_map(|table| table.cases)
            .collect();
        assert_eq!(found, cases, "{mode:?} {word:#x}");
    }
}

#[test]
fn a_table_is_estimated_only_where_its_end_and_not_its_index_limits_it() {
    let start = 0x2_0000u64;
    let table = start + 4;
    let mut bytes = vec![0xff; 64];
    bytes[4..9].copy_from_slice(&[2, 5, 9, 12, 6]);
    let mut program = vlk_program::program::Program::new(Image::from_code(
        vlk_base::target::Isa::Arm32,
        start,
        bytes,
    ));
    program.image_mut().arm_modes.insert(start, ArmMode::Thumb);
    let low = |value| Expr::bin(BinOp::And, value, Expr::number(0xffff_ffff));
    let recovered = |index: Expr| {
        let entry = Expr::load(low(Expr::bin(BinOp::Add, Expr::number(table), index)), 1);
        let block = Block {
            start,
            stmts: vec![Stmt::jump(low(Expr::bin(
                BinOp::Add,
                Expr::number(table | 1),
                Expr::bin(BinOp::Shl, entry, Expr::number(1)),
            )))],
        };
        recover(&[block], &program, start..start + 64, &FxHashSet::default())
            .into_iter()
            .map(|table| (table.cases.len(), table.estimated))
            .collect::<Vec<_>>()
    };
    let masked = |mask| Expr::bin(BinOp::And, Expr::reg(0, 32), Expr::number(mask));
    // The mask allows exactly the four entries before the first case.
    assert_eq!(recovered(masked(3)), [(4, false)]);
    // The mask allows fewer entries than the table seems to hold.
    assert_eq!(recovered(masked(1)), [(2, false)]);
    // The mask allows entries past where the table seems to end.
    assert_eq!(recovered(masked(7)), [(4, true)]);
    // Nothing limits the index.
    assert_eq!(recovered(low(Expr::reg(0, 32))), [(4, true)]);
}

#[test]
fn direct_control_flow_does_not_scan_table_addresses() {
    let program = vlk_program::program::Program::new(Image::from_code(
        vlk_base::target::Isa::X86_64,
        0,
        Vec::new(),
    ));
    let blocks = vec![
        Block {
            start: 0,
            stmts: vec![Stmt::brif(Cond::Eq, Expr::reg(0, 32), Expr::number(0), 8)],
        },
        Block {
            start: 4,
            stmts: vec![Stmt::ret(Expr::number(1))],
        },
        Block {
            start: 8,
            stmts: vec![Stmt::ret(Expr::number(2))],
        },
    ];
    assert!(recover(&blocks, &program, 0..12, &FxHashSet::default()).is_empty());
    assert!(program.facts().addressed.get().is_none());
}

#[test]
fn table_data_keeps_normal_exceptional_and_unknown_entries() {
    let table = JumpTable {
        block_start: 0,
        index: Expr::number(0),
        width: 64,
        read_at: None,
        cases: vec![(0, 20)],
        default: None,
        table: (10, 4),
        estimated: false,
    };
    let ret = || Stmt::ret(Expr::number(0));
    let blocks = |entry| {
        vec![
            Block {
                start: 0,
                stmts: vec![entry],
            },
            Block {
                start: 10,
                stmts: vec![ret()],
            },
            Block {
                start: 20,
                stmts: vec![ret()],
            },
        ]
    };
    let mut dead = blocks(Stmt::branch(20));
    drop_data(&mut dead, std::slice::from_ref(&table), &[]);
    assert_eq!(
        dead.iter().map(|block| block.start).collect::<Vec<_>>(),
        [0, 20]
    );
    for entry in [Stmt::branch(10), Stmt::jump(Expr::reg(0, 64))] {
        let mut live = blocks(entry);
        drop_data(&mut live, std::slice::from_ref(&table), &[]);
        assert_eq!(live.len(), 3);
    }
    let mut exceptional = blocks(ret());
    exceptional[0].stmts.insert(
        0,
        Stmt::from(StmtKind::Unsupported {
            text: "unknown call".into(),
            writes: Some(Vec::new()),
            reads: None,
        }),
    );
    drop_data(&mut exceptional, &[table], &[(10, vec![(0, 1)])]);
    assert_eq!(exceptional.len(), 3);
}

#[test]
fn registers_doubled_in_place_are_not_resolved_for_the_table() {
    // The offsets table behind a check of r0 against 2; both blocks also
    // double r5 in place, which resolving every register through the block
    // would grow to 2^64 terms.
    let (program, target) = offsets_table();
    let doubled = || {
        (0..64).map(|_| {
            Stmt::assign(
                vlk_ir::ir::RegRef::new(5, 64),
                low(Expr::bin(BinOp::Add, Expr::reg(5, 32), Expr::reg(5, 32))),
            )
        })
    };
    let check = Block {
        start: START + 44,
        stmts: doubled()
            .chain([Stmt::brif(
                Cond::Hi,
                Expr::reg(0, 32),
                Expr::number(2),
                START + 4,
            )])
            .collect(),
    };
    let dispatch = Block {
        start: START + 48,
        stmts: doubled().chain([Stmt::jump(target)]).collect(),
    };
    let mut blocks = [check, dispatch];
    let recovered = recover(&blocks, &program, START..START + 64, &FxHashSet::default());
    assert_eq!(recovered.len(), 1);
    assert_eq!(
        recovered[0].cases,
        [(0, START + 32), (1, START + 40), (2, START)]
    );
    assert_eq!(recovered[0].default, Some(START + 4));
    apply(&mut blocks, &recovered);
    assert!(matches!(
        blocks[1].stmts.last(),
        Some(Stmt { kind: StmtKind::Switch { index, .. }, .. }) if *index == Expr::reg(0, 32)
    ));
}

const TABLE: u64 = START + 0x1000;

/// The case of the entry at `position`; all of them lie before the table.
fn case(position: u64) -> u64 {
    START + 0x100 + position % 960 * 4
}

/// Code with a table of 4-byte offsets from itself at `TABLE`, one to each case.
fn table_of(entries: u64) -> vlk_program::program::Program {
    // An offset of zero after them leads to the table, which is no code.
    let mut bytes = vec![0; 0x1000 + 4 * entries as usize + 0x100];
    for position in 0..entries {
        let offset = case(position).wrapping_sub(TABLE) as u32;
        let at = 0x1000 + 4 * position as usize;
        bytes[at..at + 4].copy_from_slice(&offset.to_le_bytes());
    }
    vlk_program::program::Program::new(Image::from_code(
        vlk_base::target::Isa::X86_64,
        START,
        bytes,
    ))
}

fn entry_at(address: Expr) -> Expr {
    Expr::bin(
        BinOp::Add,
        Expr::Load {
            addr: Box::new(address),
            width: 4,
            signed: true,
        },
        Expr::number(TABLE),
    )
}

fn through(index: Expr) -> Stmt {
    Stmt::jump(entry_at(Expr::bin(
        BinOp::Add,
        Expr::number(TABLE),
        Expr::bin(BinOp::Shl, index, Expr::number(2)),
    )))
}

fn set(register: RegisterIndex, value: Expr) -> Stmt {
    Stmt::assign(vlk_ir::ir::RegRef::new(register, 64), value)
}

fn branch(cond: Cond, lhs: Expr, rhs: Expr, target: usize) -> Stmt {
    Stmt::brif(cond, lhs, rhs, START + 8 * target as u64)
}

fn returned() -> Vec<Stmt> {
    vec![Stmt::ret(Expr::number(0))]
}

/// Blocks eight bytes apart from `START` on.
fn blocks_of(bodies: Vec<Vec<Stmt>>) -> Vec<Block> {
    bodies
        .into_iter()
        .enumerate()
        .map(|(position, stmts)| Block {
            start: START + 8 * position as u64,
            stmts,
        })
        .collect()
}

fn only(program: &vlk_program::program::Program, bodies: Vec<Vec<Stmt>>) -> JumpTable {
    let recovered = recover(
        &blocks_of(bodies),
        program,
        START..TABLE,
        &FxHashSet::default(),
    );
    let [table] = &recovered[..] else {
        panic!("{recovered:?}");
    };
    table.clone()
}

fn labels(table: &JumpTable) -> Vec<i64> {
    table.cases.iter().map(|(value, _)| *value).collect()
}

#[test]
fn a_check_of_another_value_does_not_bound_the_table() {
    let table = only(
        &table_of(6),
        vec![
            vec![branch(Cond::Hi, Expr::reg(1, 32), Expr::number(3), 2)],
            vec![set(2, low(Expr::reg(0, 32))), through(Expr::reg(2, 64))],
            returned(),
        ],
    );
    assert_eq!(labels(&table), [0, 1, 2, 3, 4, 5]);
    assert_eq!((table.default, table.estimated), (None, true));
}

#[test]
fn a_check_bounds_the_table_wherever_it_lies_before_the_jump() {
    let program = table_of(6);
    let bounded = |table: JumpTable| {
        assert_eq!(labels(&table), [0, 1, 2, 3]);
        assert_eq!(table.default, Some(START + 8));
        assert!(!table.estimated);
    };
    // if (x <= 3) goto third; return; third: goto fourth; fourth: the jump
    bounded(only(
        &program,
        vec![
            vec![branch(Cond::Ls, Expr::reg(0, 32), Expr::number(3), 2)],
            returned(),
            vec![Stmt::branch(START + 24)],
            vec![set(2, low(Expr::reg(0, 32))), through(Expr::reg(2, 64))],
        ],
    ));
    // Without flags: v = x < 4 ? 1 : 0; if (v == 0) goto third
    let check = |otherwise: Expr| {
        vec![
            vec![Stmt::branch(START + 16)],
            returned(),
            vec![
                set(
                    3,
                    low(Expr::choice(
                        Cond::Cc,
                        Expr::reg(0, 64),
                        Expr::number(4),
                        Expr::number(1),
                        otherwise,
                    )),
                ),
                branch(Cond::Eq, Expr::reg(3, 32), Expr::number(0), 1),
            ],
            vec![through(Expr::reg(0, 64))],
        ]
    };
    bounded(only(&program, check(Expr::number(0))));
    // Where neither answer has to be zero, the check says nothing.
    assert!(only(&program, check(Expr::reg(5, 64))).estimated);
}

#[test]
fn every_way_to_the_jump_adds_the_values_it_brings() {
    // if (x > 1) goto third; goto the jump; third: x = 4; the jump
    let table = only(
        &table_of(6),
        vec![
            vec![branch(Cond::Hi, Expr::reg(0, 64), Expr::number(1), 2)],
            vec![Stmt::branch(START + 24)],
            vec![set(0, Expr::number(4))],
            vec![through(Expr::reg(0, 64))],
        ],
    );
    assert_eq!(labels(&table), [0, 1, 4]);
    assert!(!table.estimated);
}

#[test]
fn a_bounded_table_has_as_many_entries_as_its_bound() {
    let program = table_of(5000);
    let table = only(
        &program,
        vec![
            vec![branch(Cond::Cs, Expr::reg(0, 32), Expr::number(5000), 2)],
            vec![through(low(Expr::reg(0, 32)))],
            returned(),
        ],
    );
    assert_eq!(table.cases.len(), 5000);
    assert_eq!(table.table, (TABLE, 20000));
    assert!(!table.estimated);
}

#[test]
fn an_index_that_comes_round_to_an_entry_again_counts_none() {
    // if (x < 5000) goto *table[x << 31], where addresses have 32 bits.
    let (start, table) = (0x1000u64, 0x1020u64);
    let mut bytes = vec![0; 0x40];
    bytes[0x20..0x24].copy_from_slice(&0x1010u32.to_le_bytes());
    let mut image = Image::from_code(vlk_base::target::Isa::I386, start, bytes);
    let mut other = image.sections[0].clone();
    other.vaddr += 1 << 31;
    image.sections.push(other);
    let program = vlk_program::program::Program::new(image);
    let index = Expr::bin(BinOp::Shl, Expr::reg(0, 32), Expr::number(31));
    let entry = Expr::bin(
        BinOp::And,
        Expr::bin(BinOp::Add, index, Expr::address(table)),
        Expr::number(0xffff_ffff),
    );
    let block = |start, stmts| Block { start, stmts };
    let blocks = [
        block(
            start,
            vec![Stmt::brif(
                Cond::Cs,
                Expr::reg(0, 32),
                Expr::number(5000),
                start + 8,
            )],
        ),
        block(start + 4, vec![Stmt::jump(Expr::load(entry, 4))]),
        block(start + 8, vec![Stmt::ret(Expr::number(0))]),
    ];
    assert!(recover(&blocks, &program, start..table, &FxHashSet::default()).is_empty());
}

#[test]
fn an_index_moves_through_the_table_by_what_it_is_scaled_by() {
    // Every other entry.
    let bodies = |bound: Vec<Stmt>| {
        vec![
            bound,
            vec![Stmt::jump(entry_at(Expr::bin(
                BinOp::Add,
                Expr::number(TABLE),
                Expr::bin(BinOp::Shl, Expr::reg(0, 64), Expr::number(3)),
            )))],
            returned(),
        ]
    };
    let check = vec![branch(Cond::Hi, Expr::reg(0, 64), Expr::number(2), 2)];
    let table = only(&table_of(6), bodies(check));
    assert_eq!(table.cases, [(0, case(0)), (1, case(2)), (2, case(4))]);
    let unbounded = blocks_of(bodies(vec![set(1, Expr::number(0))]));
    assert!(
        recover(
            &unbounded,
            &table_of(6),
            START..TABLE,
            &FxHashSet::default()
        )
        .is_empty()
    );
}

#[test]
fn cases_name_the_value_a_constant_was_added_to() {
    // if (x + 6 > 7) goto third; the jump on x + 6, at `bits`
    let shifted = |bits: u8, by: u64| {
        let sum = Expr::bin(
            BinOp::And,
            Expr::bin(BinOp::Add, Expr::reg(0, bits), Expr::number(by)),
            Expr::number(mask(u32::from(bits))),
        );
        only(
            &table_of(8),
            vec![
                vec![
                    set(2, sum),
                    branch(Cond::Hi, Expr::reg(2, bits), Expr::number(7), 2),
                ],
                vec![through(Expr::reg(2, 64))],
                returned(),
            ],
        )
    };
    let negative = shifted(32, 6);
    assert_eq!(
        labels(&negative),
        [
            0xffff_fffa,
            0xffff_fffb,
            0xffff_fffc,
            0xffff_fffd,
            0xffff_fffe,
            0xffff_ffff,
            0,
            1
        ]
    );
    assert_eq!(negative.index, Expr::reg(0, 32));
    assert_eq!(labels(&shifted(64, 6)), [-6, -5, -4, -3, -2, -1, 0, 1]);
    assert_eq!(
        labels(&shifted(32, 0xffff_fffb)),
        [5, 6, 7, 8, 9, 10, 11, 12]
    );
    assert_eq!(case_value(i64::MIN as u64 + 1, 1 << 63, 64), 1);
}

#[test]
fn tables_reached_only_through_others_are_found() {
    // Each table's one case is the next jump.
    let count = 6;
    let next = |position: u64| START + 8 * (position + 1);
    let mut bytes = vec![0xff; 0x1000 + 8 * count as usize];
    for position in 0..count {
        let at = 0x1000 + 8 * position as usize;
        bytes[at..at + 8].copy_from_slice(&next(position).to_le_bytes());
    }
    let program = vlk_program::program::Program::new(Image::from_code(
        vlk_base::target::Isa::X86_64,
        START,
        bytes,
    ));
    let mut bodies: Vec<Vec<Stmt>> = (0..count)
        .map(|_| {
            // The table each jump goes through follows the last one's.
            vec![
                set(1, Expr::bin(BinOp::Add, Expr::reg(1, 64), Expr::number(8))),
                Stmt::jump(Expr::load(Expr::reg(1, 64), 8)),
            ]
        })
        .collect();
    bodies[0].insert(0, set(1, Expr::number(TABLE - 8)));
    bodies.push(returned());
    let recovered = recover(
        &blocks_of(bodies),
        &program,
        START..TABLE,
        &FxHashSet::default(),
    );
    let targets: Vec<u64> = recovered.iter().flat_map(JumpTable::targets).collect();
    assert_eq!(targets, (0..count).map(next).collect::<Vec<_>>());
}

#[test]
fn what_a_check_read_from_memory_is_what_the_jump_reads_there() {
    let slot = || Expr::load(Expr::bin(BinOp::Add, Expr::reg(5, 64), Expr::number(8)), 4);
    let bodies = |between: Vec<Stmt>| {
        let mut jump = between;
        jump.extend([set(2, slot()), through(Expr::reg(2, 64))]);
        vec![
            vec![branch(Cond::Hi, slot(), Expr::number(3), 2)],
            jump,
            returned(),
        ]
    };
    let program = table_of(6);
    assert!(!only(&program, bodies(Vec::new())).estimated);
    let store = |register: RegisterIndex, offset: u64| {
        Stmt::store(
            Expr::bin(BinOp::Add, Expr::reg(register, 64), Expr::number(offset)),
            Expr::number(1 << 40),
            8,
        )
    };
    assert!(!only(&program, bodies(vec![store(5, 12)])).estimated);
    assert!(only(&program, bodies(vec![store(6, 12)])).estimated);
}

#[test]
fn an_index_overwritten_on_the_way_to_the_jump_is_read_before() {
    // r2 = [r2]; r2 = r2 & 3; r2 = the entry; jump to r2
    let mut blocks = blocks_of(vec![vec![
        set(2, Expr::load(Expr::reg(2, 64), 8)),
        set(2, Expr::bin(BinOp::And, Expr::reg(2, 64), Expr::number(3))),
        set(
            2,
            entry_at(Expr::bin(
                BinOp::Add,
                Expr::number(TABLE),
                Expr::bin(BinOp::Shl, Expr::reg(2, 64), Expr::number(2)),
            )),
        ),
        Stmt::jump(Expr::reg(2, 64)),
    ]]);
    let recovered = recover(&blocks, &table_of(6), START..TABLE, &FxHashSet::default());
    assert_eq!(recovered[0].cases.len(), 4);
    assert!(!recovered[0].estimated);
    assert_eq!(recovered[0].read_at, Some(2));
    apply(&mut blocks, &recovered);
    assert!(matches!(
        &blocks[0].stmts[2].kind,
        StmtKind::Assign { dest, value, .. }
            if dest.index == vlk_ir::ir::SWITCH_INDEX && *value == Expr::reg(2, 64)
    ));
}

#[test]
fn a_table_address_kept_in_a_frame_slot_is_read_only_where_every_path_stores_it() {
    let sp = vlk_arch::arch::stack_pointer(vlk_base::target::Isa::X86_64);
    let slot = |offset: u64| Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset));
    let store = |offset: u64, value: Expr, width: u8| Stmt::store(slot(offset), value, width);
    let when_zero = |target| branch(Cond::Eq, Expr::reg(0, 32), Expr::number(0), target);
    let jump = || {
        let table = Expr::load(slot(0x20), 8);
        let index = Expr::bin(BinOp::And, Expr::reg(1, 64), Expr::number(3));
        vec![
            set(3, table),
            Stmt::jump(Expr::bin(
                BinOp::Add,
                Expr::Load {
                    addr: Box::new(Expr::bin(
                        BinOp::Add,
                        Expr::reg(3, 64),
                        Expr::bin(BinOp::Shl, index, Expr::number(2)),
                    )),
                    width: 4,
                    signed: true,
                },
                Expr::reg(3, 64),
            )),
        ]
    };
    let on_entry = |second: Stmt| {
        vec![
            vec![store(0x20, Expr::number(TABLE), 8), when_zero(2)],
            vec![second],
            jump(),
        ]
    };
    let given = |offset: u64| {
        let mut bodies = on_entry(set(7, slot(offset)));
        bodies[1].push(Stmt::from(Call::to(
            START + 0x80,
            vlk_types::types::Convention::SysV,
        )));
        bodies
    };
    for (name, bodies, found) in [
        ("stored on entry", on_entry(set(5, Expr::number(1))), true),
        (
            "another slot stored to",
            on_entry(store(0x28, Expr::reg(5, 64), 8)),
            true,
        ),
        (
            "a call that may write other locals",
            {
                let mut bodies = on_entry(store(0x28, Expr::reg(5, 64), 8));
                bodies[1].push(Stmt::from(Call::to(
                    START + 0x80,
                    vlk_types::types::Convention::of(
                        vlk_base::target::Isa::X86_64,
                        vlk_base::target::Format::Elf,
                        false,
                    ),
                )));
                bodies
            },
            true,
        ),
        ("a call given the slot", given(0x20), false),
        ("a call given what lies below it", given(0x10), false),
        ("a call given what lies above it", given(0x28), true),
        (
            "another word stored on one path",
            on_entry(store(0x20, Expr::reg(5, 64), 8)),
            false,
        ),
        (
            "a byte stored over it on one path",
            on_entry(store(0x22, Expr::reg(5, 32), 1)),
            false,
        ),
        (
            "stored on one path only",
            vec![
                vec![when_zero(2)],
                vec![store(0x20, Expr::number(TABLE), 8)],
                jump(),
            ],
            false,
        ),
    ] {
        let recovered = recover(
            &blocks_of(bodies),
            &table_of(6),
            START..TABLE,
            &FxHashSet::default(),
        );
        assert_eq!(recovered.len(), usize::from(found), "{name}");
    }
}

#[test]
fn an_index_kept_in_a_frame_slot_is_read_from_it() {
    let sp = vlk_arch::arch::stack_pointer(vlk_base::target::Isa::X86_64);
    let index = Expr::load(Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(8)), 8);
    let low = |value: Expr| Expr::bin(BinOp::And, value, Expr::number(3));
    let shifted = Expr::bin(BinOp::Shl, low(Expr::reg(0, 64)), Expr::number(2));
    // The register that held the index is written again before the jump.
    let table = only(
        &table_of(6),
        vec![vec![
            set(0, index.clone()),
            set(
                1,
                entry_at(Expr::bin(BinOp::Add, Expr::number(TABLE), shifted)),
            ),
            set(0, Expr::number(0)),
            set(2, Expr::number(0)),
            Stmt::jump(Expr::reg(1, 64)),
        ]],
    );
    assert_eq!(labels(&table), [0, 1, 2, 3]);
    assert_eq!((table.index, table.read_at), (low(index), None));
}

/// The masked value the entries are counted from is in no register at the jump, and nothing
/// keeps the index, one less, from being negative.
#[test]
fn an_index_moved_down_from_a_value_not_kept_is_read() {
    let loaded = Expr::load(Expr::reg(5, 64), 4);
    let masked = Expr::bin(BinOp::And, loaded, Expr::number(3));
    let moved = Expr::bin(BinOp::Add, masked, Expr::number(u64::MAX));
    let table = only(
        &table_of(3),
        vec![vec![set(2, moved), through(Expr::reg(2, 64))]],
    );
    assert_eq!(labels(&table), [1, 2, 3]);
    assert!(!table.estimated);
}

#[test]
fn the_index_is_what_counts_the_entries_not_their_address() {
    for size in [1u8, 2, 4, 8] {
        // Each entry is the distance of its case from the start of the code, in words.
        let mut bytes = vec![0; 0x1000];
        for position in 0..6 {
            let words = (case(position) - START) / 4;
            bytes.extend_from_slice(&words.to_le_bytes()[..usize::from(size)]);
        }
        bytes.resize(0x1100, 0);
        let program = vlk_program::program::Program::new(Image::from_code(
            vlk_base::target::Isa::X86_64,
            START,
            bytes,
        ));
        let scaled = Expr::bin(BinOp::Mul, Expr::reg(1, 64), Expr::number(size.into()));
        let entry = Expr::load(Expr::reg(2, 64), size);
        let table = only(
            &program,
            vec![
                vec![branch(Cond::Hi, Expr::reg(1, 64), Expr::number(3), 2)],
                vec![
                    set(2, Expr::bin(BinOp::Add, Expr::number(TABLE), scaled)),
                    set(3, entry),
                    Stmt::jump(Expr::bin(
                        BinOp::Add,
                        Expr::number(START),
                        Expr::bin(BinOp::Shl, Expr::reg(3, 64), Expr::number(2)),
                    )),
                ],
                returned(),
            ],
        );
        assert_eq!(table.index, Expr::reg(1, 64), "{size}");
        assert_eq!(labels(&table), [0, 1, 2, 3], "{size}");
        assert!(!table.estimated, "{size}");
    }
}

/// The address of an entry differs where the compiled code puts the table elsewhere.
#[test]
fn an_address_kept_of_the_index_is_counted_from_the_table() {
    let scaled = Expr::bin(BinOp::Shl, Expr::reg(1, 64), Expr::number(2));
    let table = only(
        &table_of(6),
        vec![
            vec![branch(Cond::Hi, Expr::reg(1, 64), Expr::number(3), 3)],
            vec![
                set(2, Expr::bin(BinOp::Add, Expr::address(TABLE), scaled)),
                set(1, Expr::number(0)),
            ],
            vec![Stmt::jump(entry_at(Expr::reg(2, 64)))],
            returned(),
        ],
    );
    let distance = Expr::bin(BinOp::Sub, Expr::reg(2, 64), Expr::address(TABLE));
    assert_eq!(
        table.index,
        Expr::bin(BinOp::Shr, distance, Expr::number(2))
    );
    assert_eq!(labels(&table), [0, 1, 2, 3]);
}

#[test]
fn an_index_scaled_in_its_own_register_is_counted_from_the_product() {
    let index = || Expr::reg(1, 32);
    let table = only(
        &table_of(6),
        vec![
            vec![
                set(3, Expr::truth(Cond::Cc, index(), Expr::number(4))),
                set(1, low(Expr::bin(BinOp::Shl, index(), Expr::number(2)))),
                branch(Cond::Eq, Expr::reg(3, 64), Expr::number(0), 2),
            ],
            vec![
                set(
                    2,
                    Expr::bin(BinOp::Add, Expr::number(TABLE), Expr::reg(1, 64)),
                ),
                Stmt::jump(entry_at(Expr::reg(2, 64))),
            ],
            returned(),
        ],
    );
    assert_eq!(labels(&table), [0, 1, 2, 3]);
    assert_eq!(
        table.index,
        Expr::bin(BinOp::Shr, Expr::reg(1, 64), Expr::number(2))
    );
    assert!(!table.estimated);
}

#[test]
fn a_block_nothing_enters_brings_no_values() {
    // base = TABLE; goto third; second: nothing enters it, and it runs on into the third
    let table = only(
        &table_of(6),
        vec![
            vec![set(3, Expr::number(TABLE)), Stmt::branch(START + 16)],
            Vec::new(),
            vec![branch(Cond::Hi, Expr::reg(1, 64), Expr::number(3), 4)],
            vec![Stmt::jump(Expr::bin(
                BinOp::Add,
                Expr::Load {
                    addr: Box::new(Expr::bin(
                        BinOp::Add,
                        Expr::reg(3, 64),
                        Expr::bin(BinOp::Shl, Expr::reg(1, 64), Expr::number(2)),
                    )),
                    width: 4,
                    signed: true,
                },
                Expr::reg(3, 64),
            ))],
            returned(),
        ],
    );
    assert_eq!(labels(&table), [0, 1, 2, 3]);
}

#[test]
fn an_index_from_other_memory_is_read_once() {
    let index = Expr::load(Expr::reg(6, 64), 4);
    let blocks = |jump: Vec<Stmt>| {
        vec![
            vec![
                set(0, low(index.clone())),
                branch(Cond::Hi, Expr::reg(0, 64), Expr::number(3), 2),
            ],
            jump,
            returned(),
        ]
    };
    // The register that holds it is written again before the jump.
    let entry = entry_at(Expr::bin(
        BinOp::Add,
        Expr::number(TABLE),
        Expr::bin(BinOp::Shl, Expr::reg(0, 64), Expr::number(2)),
    ));
    let table = only(
        &table_of(6),
        blocks(vec![set(0, entry), Stmt::jump(Expr::reg(0, 64))]),
    );
    assert_eq!(labels(&table), [0, 1, 2, 3]);
    assert_eq!((table.index, table.read_at), (Expr::reg(0, 64), Some(0)));
}

/// `lea rcx, [rip + d]` that computes `address`, in the code of `table_of`.
fn compute(program: &mut vlk_program::program::Program, address: u64) {
    let site = START + 0x200;
    let mut lea = vec![0x48, 0x8d, 0x0d];
    lea.extend_from_slice(&(address.wrapping_sub(site + 7) as u32).to_le_bytes());
    let mut bytes = program
        .image()
        .read_vaddr(START, program.image().sections[0].size)
        .expect("the code")
        .to_vec();
    bytes[0x200..0x207].copy_from_slice(&lea);
    *program = vlk_program::program::Program::new(Image::from_code(Isa::X86_64, START, bytes));
}

fn byte_at(register: RegisterIndex) -> Expr {
    Expr::load(Expr::reg(register, 64), 1)
}

#[test]
fn a_table_ends_where_the_next_begins_when_nothing_checks_its_index() {
    // r0 = x == 0 ? [r5] : [r6], each a byte; the jump on r0
    let bodies = || {
        vec![
            vec![branch(Cond::Eq, Expr::reg(1, 64), Expr::number(0), 2)],
            vec![set(0, byte_at(5)), Stmt::branch(START + 24)],
            vec![set(0, byte_at(6))],
            vec![through(Expr::reg(0, 64))],
        ]
    };
    let mut program = table_of(300);
    compute(&mut program, TABLE + 28);
    let table = only(&program, bodies());
    assert_eq!(labels(&table), [0, 1, 2, 3, 4, 5, 6]);
    assert_eq!((table.table, table.estimated), ((TABLE, 28), true));
}

#[test]
fn no_entry_is_read_before_the_address_of_the_table() {
    // r0 = 31, 46 or 59; the jump on r0 - 46
    let table = only(
        &table_of(14),
        vec![
            vec![
                set(0, Expr::number(31)),
                branch(Cond::Eq, Expr::reg(1, 64), Expr::number(0), 3),
            ],
            vec![
                set(0, Expr::number(46)),
                branch(Cond::Eq, Expr::reg(1, 64), Expr::number(1), 3),
            ],
            vec![set(0, Expr::number(59))],
            vec![through(Expr::bin(
                BinOp::Sub,
                Expr::reg(0, 64),
                Expr::number(46),
            ))],
        ],
    );
    assert_eq!(
        table.cases,
        [(46, case(0)), (47, case(1)), (58, case(12)), (59, case(13))]
    );
    assert_eq!(table.index, Expr::reg(0, 64));
}

/// r3 = the table; loop: goto *(r3 + r3[a byte]), whose cases go on with the loop.
fn loop_through_a_table() -> Vec<Block> {
    let mut blocks = blocks_of(vec![
        vec![set(3, Expr::number(TABLE))],
        vec![
            set(0, byte_at(5)),
            Stmt::jump(Expr::bin(
                BinOp::Add,
                Expr::Load {
                    addr: Box::new(Expr::bin(
                        BinOp::Add,
                        Expr::reg(3, 64),
                        Expr::bin(BinOp::Shl, Expr::reg(0, 64), Expr::number(2)),
                    )),
                    width: 4,
                    signed: true,
                },
                Expr::reg(3, 64),
            )),
        ],
    ]);
    blocks.extend((0..6).map(|position| Block {
        start: case(position),
        stmts: vec![Stmt::branch(START + 8)],
    }));
    blocks
}

#[test]
fn a_table_whose_cases_lead_back_to_its_jump_keeps_its_address() {
    let mut blocks = loop_through_a_table();
    // One case computes the address again.
    blocks[4].stmts.insert(0, set(3, Expr::number(TABLE)));
    let cases = |blocks: &[Block]| {
        recover(blocks, &table_of(6), START..TABLE, &FxHashSet::default())
            .iter()
            .map(labels)
            .collect::<Vec<_>>()
    };
    assert_eq!(cases(&blocks), [[0, 1, 2, 3, 4, 5]]);
    blocks[4].stmts[0] = set(3, Expr::reg(7, 64));
    assert!(cases(&blocks).is_empty());
}

#[test]
fn an_address_a_register_holds_is_no_part_of_the_index() {
    // r3 = the table + 0x100; r0 = a byte ^ 1; goto *(t + *(t + r0 * 4)), t = r3 - 0x100
    let base = || Expr::bin(BinOp::Sub, Expr::reg(3, 64), Expr::number(0x100));
    let scaled = Expr::bin(BinOp::Shl, Expr::reg(0, 64), Expr::number(2));
    let entry = Expr::Load {
        addr: Box::new(Expr::bin(BinOp::Add, base(), scaled)),
        width: 4,
        signed: true,
    };
    let blocks = blocks_of(vec![vec![
        set(3, Expr::number(TABLE + 0x100)),
        set(0, Expr::bin(BinOp::Xor, byte_at(5), Expr::number(1))),
        Stmt::jump(Expr::bin(BinOp::Add, entry, base())),
    ]]);
    let recovered = recover(&blocks, &table_of(6), START..TABLE, &FxHashSet::default());
    let [table] = &recovered[..] else {
        panic!("{recovered:?}");
    };
    assert_eq!(labels(table), [0, 1, 2, 3, 4, 5]);
    assert_eq!(table.index, Expr::reg(0, 64));
}

#[test]
fn an_index_set_before_the_loop_and_by_the_cases_is_read() {
    let mut blocks = loop_through_a_table();
    let index = blocks[1].stmts.remove(0);
    blocks[0].stmts.push(index.clone());
    for case in &mut blocks[2..] {
        case.stmts.insert(0, index.clone());
    }
    let recovered = recover(&blocks, &table_of(6), START..TABLE, &FxHashSet::default());
    let [table] = &recovered[..] else {
        panic!("{recovered:?}");
    };
    assert_eq!(labels(table), [0, 1, 2, 3, 4, 5]);
    assert_eq!(table.index, Expr::reg(0, 64));
}

#[test]
fn a_table_ends_at_an_entry_that_leads_between_two_instructions() {
    let mut starts = FxHashSet::default();
    let lift = |starts: &FxHashSet<u64>| {
        let mut blocks = blocks_of(vec![vec![set(0, byte_at(5)), through(Expr::reg(0, 64))]]);
        let mut begun: Vec<u64> = starts.iter().copied().collect();
        begun.retain(|start| *start != case(3));
        begun.sort_unstable();
        blocks.extend(begun.into_iter().map(|start| Block {
            start,
            stmts: returned(),
        }));
        Ok::<_, ()>(blocks)
    };
    let mut blocks = lift(&starts).expect("it lifts");
    let tables = super::super::lifted::find_tables(
        &table_of(6),
        START..TABLE,
        &mut starts,
        &mut blocks,
        lift,
    )
    .expect("it lifts");
    let [table] = &tables[..] else {
        panic!("{tables:?}");
    };
    assert_eq!((labels(table), table.estimated), (vec![0, 1, 2], true));
    assert_eq!(starts, (0..3).map(case).collect());
}

#[test]
fn an_index_is_scaled_whichever_side_the_factor_stands_on() {
    let index = || Expr::reg(0, 64);
    let factor = || Expr::number(4);
    for scaled in [
        Expr::unfolded(BinOp::Mul, index(), factor()),
        Expr::unfolded(BinOp::Mul, factor(), index()),
    ] {
        let entry = Expr::bin(BinOp::Add, Expr::number(TABLE), scaled);
        let table = only(
            &table_of(6),
            vec![
                vec![branch(Cond::Cs, index(), Expr::number(6), 2)],
                vec![Stmt::jump(entry_at(entry))],
                returned(),
            ],
        );
        assert_eq!(table.cases.len(), 6);
        assert!(!table.estimated);
    }
}
