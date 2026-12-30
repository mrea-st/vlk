use crate::testing::assign;
use rustc_hash::FxHashSet;
use vlk_arch::arch::RegisterIndex;

use super::{Facts, Known, Rules, apply, entries, entries_with_cases};
use crate::lift::calls::bare;
use vlk_arch::arch::mips32::{FP, GP, SP};
use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, Block, Cond, Expr, Origin, Stmt};
use vlk_loader::loader::Image;
use vlk_types::types::CallKind;

const START: u64 = 0x1000;
/// t9 and s0, as the IR numbers them.
const T9: RegisterIndex = 15;
const S0: RegisterIndex = 16;
const S1: RegisterIndex = 17;

fn image() -> Image {
    Image::from_code(Isa::Mips32, START, vec![0; 64])
}

fn rules() -> Rules {
    Rules {
        at_entry: Known::from_iter([(T9, (START, Origin::Address))]),
        fixed: &[GP, S1],
        frame: &[SP, FP],
        saved: &[S1],
        stored_by_calls: None,
        folds: true,
        calls_through_registers: true,
    }
}

fn slot(offset: u64) -> Expr {
    Expr::bin(BinOp::Add, Expr::reg(SP, 64), Expr::number(offset))
}

fn store(addr: Expr, value: Expr) -> Stmt {
    Stmt::store(addr, value, 4)
}

fn load(addr: Expr) -> Expr {
    Expr::load(addr, 4)
}

fn follow(stmts: &[Stmt]) -> Facts {
    let (image, rules) = (image(), rules());
    let mut known = Facts::of(&rules.at_entry);
    for stmt in stmts {
        apply(&mut known, stmt, &image, &rules);
    }
    known
}

#[test]
fn straight_line_code_keeps_the_values_it_can_prove() {
    let program = vlk_program::program::Program::new(image());
    let call = || bare(CallKind::Invoke, &program, Some(0x2000));
    let signed = |op, by| Expr::op(op, 32, Expr::reg(1, 32), by);
    for (name, stmts, expected) in [
        (
            "an assignment makes its register known or unknown",
            vec![
                assign(1, Expr::number(0x40)),
                assign(2, Expr::bin(BinOp::Add, Expr::reg(1, 64), Expr::number(8))),
                assign(1, load(Expr::reg(5, 64))),
            ],
            &[(2, Some(0x48)), (1, None), (T9, Some(START))][..],
        ),
        (
            "a shift or a division of a word reads the sign of the word",
            vec![
                assign(1, Expr::number(0x8000_0000)),
                assign(2, signed(BinOp::Sar, Expr::number(3))),
                assign(3, signed(BinOp::DivS, Expr::number(4))),
                assign(4, signed(BinOp::ModS, Expr::number(3))),
            ],
            &[
                (2, Some(0xf000_0000)),
                (3, Some(0xe000_0000)),
                (4, Some(0xffff_fffe)),
            ],
        ),
        (
            "a word stored in the frame is read back",
            vec![
                assign(1, Expr::number(0x5a_4c90)),
                store(slot(16), Expr::reg(1, 64)),
                assign(2, load(slot(16))),
                assign(3, load(slot(20))),
            ],
            &[(2, Some(0x5a_4c90)), (3, None)],
        ),
        (
            "a 32-bit address kept to its width names the same slot",
            vec![
                store(
                    Expr::bin(BinOp::And, slot(16), Expr::number(0xffff_ffff)),
                    Expr::number(0x99),
                ),
                assign(2, load(slot(16))),
            ],
            &[(2, Some(0x99))],
        ),
        (
            "a word stored over another is not known",
            vec![
                store(slot(16), Expr::number(1)),
                store(slot(16), Expr::reg(9, 64)),
                assign(2, load(slot(16))),
            ],
            &[(2, None)],
        ),
        (
            "a byte stored into a word leaves none of it known",
            vec![
                store(slot(16), Expr::number(0x1234)),
                store(slot(20), Expr::number(5)),
                Stmt::store(slot(17), Expr::number(7), 1),
                assign(2, load(slot(16))),
                assign(3, load(slot(20))),
            ],
            &[(2, None), (3, Some(5))],
        ),
        (
            "a word stored across two leaves neither known",
            vec![
                store(slot(16), Expr::number(1)),
                store(slot(20), Expr::number(2)),
                store(slot(18), Expr::number(3)),
                assign(2, load(slot(16))),
                assign(3, load(slot(20))),
                assign(4, load(slot(18))),
            ],
            &[(2, None), (3, None), (4, Some(3))],
        ),
        (
            "moving the stack pointer forgets its slots",
            vec![
                store(slot(16), Expr::number(1)),
                assign(
                    SP,
                    Expr::bin(BinOp::Add, Expr::reg(SP, 64), Expr::number(32)),
                ),
                assign(2, load(slot(16))),
            ],
            &[(2, None)],
        ),
        (
            // gp keeps its value through the function, s0 is saved by the
            // callee, an argument register is not, and nothing took the
            // slot's address.
            "a call keeps what its convention keeps",
            vec![
                assign(GP, Expr::number(0x5a_4c90)),
                assign(S0, Expr::number(0x40)),
                assign(2, Expr::number(0x41)),
                store(slot(16), Expr::number(7)),
                call(),
                assign(3, load(slot(16))),
            ],
            &[
                (GP, Some(0x5a_4c90)),
                (S0, Some(0x40)),
                (2, None),
                (3, Some(7)),
            ],
        ),
        (
            // The address of the slot at 24 goes to a register: the callee
            // may write from there on.
            "a call may write the frame from an address the code took",
            vec![
                store(slot(16), Expr::number(7)),
                store(slot(32), Expr::number(8)),
                assign(2, slot(24)),
                call(),
                assign(3, load(slot(16))),
                assign(4, load(slot(32))),
            ],
            &[(3, Some(7)), (4, None)],
        ),
        (
            "so may an instruction that is not lifted",
            vec![
                store(slot(16), Expr::number(7)),
                store(slot(32), Expr::number(8)),
                assign(2, slot(24)),
                Stmt::unsupported("frob"),
                assign(3, load(slot(16))),
                assign(4, load(slot(32))),
            ],
            &[(4, None)],
        ),
        (
            "a register read back from the frame holds what is there",
            vec![
                store(slot(20), Expr::reg(GP, 64)),
                assign(GP, Expr::number(0x40)),
                assign(S0, Expr::number(0x41)),
                assign(GP, load(slot(20))),
                assign(S0, load(slot(24))),
            ],
            &[(GP, Some(0x40)), (S0, None)],
        ),
        (
            "a register that holds one value keeps it when its first is restored",
            vec![
                store(slot(20), Expr::reg(S1, 32)),
                assign(S1, Expr::number(0x40)),
                assign(S1, load(slot(20))),
            ],
            &[(S1, Some(0x40))],
        ),
        (
            "a register that holds a variable loses its constant",
            vec![
                store(slot(20), Expr::reg(S1, 32)),
                assign(S1, load(Expr::reg(5, 64))),
                store(slot(24), Expr::reg(S1, 32)),
                assign(S1, Expr::number(0x40)),
                assign(S1, load(slot(24))),
            ],
            &[(S1, None)],
        ),
        (
            "a part of the slot of a saved register restores nothing",
            vec![
                store(slot(20), Expr::reg(S1, 32)),
                assign(S1, Expr::number(0x40)),
                assign(S1, Expr::load(slot(20), 1)),
            ],
            &[(S1, None)],
        ),
    ] {
        let known = follow(&stmts);
        for (register, value) in expected {
            assert_eq!(
                known.registers.get(register).map(|known| known.0),
                *value,
                "{name}: register {register}"
            );
        }
    }
}

fn block(start: u64, stmts: Vec<Stmt>) -> Block {
    Block { start, stmts }
}

fn branch(register: RegisterIndex, target: u64) -> Stmt {
    Stmt::brif(Cond::Eq, Expr::reg(register, 64), Expr::number(0), target)
}

fn jump(target: u64) -> Stmt {
    Stmt::branch(target)
}

#[test]
fn a_block_begins_with_what_the_blocks_before_it_agree_on() {
    let (image, rules) = (image(), rules());
    // 0x1000 branches to 0x1020 or falls into 0x1010, which jumps there.
    let blocks = vec![
        block(
            0x1000,
            vec![
                assign(1, Expr::number(5)),
                assign(2, Expr::number(6)),
                branch(9, 0x1020),
            ],
        ),
        block(0x1010, vec![assign(2, Expr::number(7)), jump(0x1020)]),
        block(0x1020, vec![assign(3, Expr::reg(1, 64))]),
    ];
    let begins = entries(&image, &blocks, &FxHashSet::default(), &rules);
    let joined = &begins[&0x1020];
    assert_eq!(joined.registers.get(&1).map(|known| known.0), Some(5));
    assert_eq!(joined.registers.get(&2), None);
    assert_eq!(
        begins[&0x1010].registers.get(&2).map(|known| known.0),
        Some(6)
    );
}

#[test]
fn a_fixed_register_is_known_in_every_block() {
    let (image, rules) = (image(), rules());
    // gp is set in the second block; the third is a jump table's case and
    // the fourth has no branch leading to it.
    let blocks = vec![
        block(0x1000, vec![assign(1, Expr::number(5))]),
        block(
            0x1010,
            vec![assign(GP, Expr::number(0x5a_4c90)), jump(0x1040)],
        ),
        block(0x1020, vec![jump(0x1040)]),
        block(0x1030, vec![jump(0x1040)]),
        block(0x1040, Vec::new()),
    ];
    let cases = FxHashSet::from_iter([0x1020]);
    let begins = entries(&image, &blocks, &cases, &rules);
    for start in [0x1020, 0x1030, 0x1040] {
        assert_eq!(
            begins[&start].registers.get(&GP).map(|known| known.0),
            Some(0x5a_4c90),
            "{start:x}"
        );
        assert_eq!(begins[&start].registers.get(&1), None, "{start:x}");
    }
    let mut differing = blocks;
    differing[2]
        .stmts
        .insert(0, assign(GP, Expr::number(0x5b_0000)));
    let begins = entries(&image, &differing, &cases, &rules);
    assert!(
        begins
            .get(&0x1030)
            .is_none_or(|known| !known.registers.contains_key(&GP))
    );
}

#[test]
fn a_word_the_first_block_stores_stays_where_nothing_can_change_it() {
    let (program, rules) = (vlk_program::program::Program::new(image()), rules());
    let image = program.image();
    let first = vec![
        store(slot(16), Expr::number(7)),
        store(slot(20), Expr::number(8)),
    ];
    let read = |blocks: &[Block]| {
        let begins = entries(image, blocks, &FxHashSet::from_iter([0x1020]), &rules);
        let mut known = begins.get(&0x1020).cloned().unwrap_or_default();
        apply(&mut known, &assign(1, load(slot(16))), image, &rules);
        apply(&mut known, &assign(2, load(slot(20))), image, &rules);
        (
            known.registers.get(&1).map(|known| known.0),
            known.registers.get(&2).map(|known| known.0),
        )
    };
    let blocks = vec![
        block(0x1000, first),
        block(0x1010, vec![jump(0x1030)]),
        block(0x1020, vec![jump(0x1030)]),
        block(0x1030, Vec::new()),
    ];
    assert_eq!(read(&blocks), (Some(7), Some(8)));
    let mut stored = blocks.clone();
    stored[1].stmts.insert(0, store(slot(20), Expr::reg(9, 64)));
    assert_eq!(read(&stored), (Some(7), None));
    let mut taken = blocks.clone();
    taken[1].stmts.splice(
        0..0,
        [
            assign(2, slot(20)),
            bare(CallKind::Invoke, &program, Some(0x2000)),
        ],
    );
    assert_eq!(read(&taken), (Some(7), None));
    let mut moved = blocks;
    moved[3].stmts.push(assign(
        SP,
        Expr::bin(BinOp::Add, Expr::reg(SP, 64), Expr::number(32)),
    ));
    assert_eq!(read(&moved), (None, None));
}

#[test]
fn a_fixed_register_a_block_changes_unknowably_is_not_kept() {
    let (image, rules) = (image(), rules());
    // gp is set once, then stepped in a loop: no one value holds it.
    let blocks = vec![
        block(0x1000, vec![assign(GP, Expr::number(0x5a_4c90))]),
        block(
            0x1010,
            vec![
                assign(
                    GP,
                    Expr::bin(BinOp::Add, Expr::reg(GP, 64), Expr::number(4)),
                ),
                branch(1, 0x1010),
            ],
        ),
        block(0x1020, Vec::new()),
    ];
    let begins = entries(&image, &blocks, &FxHashSet::default(), &rules);
    for start in [0x1010, 0x1020] {
        assert!(
            begins
                .get(&start)
                .is_none_or(|known| !known.registers.contains_key(&GP)),
            "{start:x}"
        );
    }
}

#[test]
fn a_fixed_register_reloaded_after_the_cases_of_a_switch_is_kept_in_them() {
    let (program, rules) = (vlk_program::program::Program::new(image()), rules());
    // The second and third blocks are cases; the last restores gp as the function ends.
    let blocks = vec![
        block(
            0x1000,
            vec![
                store(slot(16), Expr::reg(GP, 64)),
                assign(GP, Expr::number(0x5a_4c90)),
            ],
        ),
        block(
            0x1010,
            vec![bare(CallKind::Invoke, &program, Some(0x2000)), jump(0x1030)],
        ),
        block(0x1020, vec![jump(0x1030)]),
        block(0x1030, vec![assign(GP, load(slot(16)))]),
    ];
    let cases = FxHashSet::from_iter([0x1010, 0x1020]);
    let begins = entries(program.image(), &blocks, &cases, &rules);
    for start in [0x1010, 0x1020, 0x1030] {
        assert_eq!(
            begins
                .get(&start)
                .and_then(|known| known.registers.get(&GP))
                .map(|known| known.0),
            Some(0x5a_4c90),
            "{start:x}"
        );
    }
}

#[test]
fn the_cases_of_a_switch_begin_with_what_its_jump_leaves() {
    let (image, rules) = (image(), rules());
    // A loop around a switch: the second block jumps, and each case leads back to it.
    let through = Stmt {
        at: None,
        kind: vlk_ir::ir::StmtKind::BrIndirect {
            target: Expr::reg(9, 64),
        },
    };
    let blocks = vec![
        block(
            0x1000,
            vec![assign(S0, Expr::number(5)), assign(2, Expr::number(6))],
        ),
        block(0x1010, vec![assign(3, Expr::number(7)), through]),
        block(0x1020, vec![jump(0x1010)]),
        block(0x1030, vec![assign(2, Expr::reg(9, 64)), jump(0x1010)]),
    ];
    let cases = FxHashSet::from_iter([0x1020, 0x1030]);
    let begins = entries_with_cases(&image, &blocks, &cases, &rules);
    for case in &cases {
        let known = |register| begins[case].registers.get(&register).map(|known| known.0);
        assert_eq!(known(S0), Some(5));
        assert_eq!(known(3), Some(7));
        assert_eq!(known(2), None);
    }
}

/// Code that needs no gp uses the register for other values.
#[test]
fn a_fixed_register_loaded_from_where_it_was_not_stored_is_a_variable() {
    let image = image();
    let mut rules = rules();
    rules.at_entry.insert(GP, (0x5a_4c90, Origin::Address));
    let blocks = |saved| {
        let first = if saved {
            vec![store(slot(16), Expr::reg(GP, 64))]
        } else {
            Vec::new()
        };
        let reload = Expr::bin(BinOp::Add, Expr::reg(FP, 64), Expr::number(16));
        vec![
            block(0x1000, first),
            block(0x1010, vec![assign(GP, load(reload))]),
            block(0x1020, Vec::new()),
        ]
    };
    for saved in [false, true] {
        let begins = entries(&image, &blocks(saved), &FxHashSet::default(), &rules);
        let held = begins
            .get(&0x1020)
            .and_then(|known| known.registers.get(&GP));
        assert_eq!(held.is_some(), saved);
    }
}

#[test]
fn a_value_is_computed_in_the_width_of_its_operands() {
    let known = follow(&[
        assign(1, Expr::number(0x8000_0000)),
        assign(
            2,
            Expr::unfolded(BinOp::Sar, Expr::reg(1, 32), Expr::number(4)),
        ),
        assign(
            3,
            Expr::SignExtend {
                value: Box::new(Expr::reg(1, 32)),
                width: 4,
            },
        ),
    ]);
    assert_eq!(
        known.registers.get(&2).map(|known| known.0),
        Some(0xf800_0000)
    );
    assert_eq!(
        known.registers.get(&3).map(|known| known.0),
        Some(0xffff_ffff_8000_0000)
    );
}
