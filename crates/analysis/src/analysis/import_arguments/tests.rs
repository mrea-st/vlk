use super::{
    Leading, Register, Site, count, count_floats, entry_reads, leading_floats, positions,
    results_of, returns_in_memory, sites_of, undecided, unshown,
};
use rustc_hash::FxHashSet;

use crate::testing::assign;
use vlk_ir::ir::{BinOp, Block, Call, Cond, Expr, RegRef, Stmt, StmtKind};
use vlk_program::program::Arguments;
use vlk_types::types::{CallKind, Convention, Precision};

const IMPORT: u64 = 0x9000;
const OTHER: u64 = 0x8000;
const SP: u16 = 31;

fn arguments(sites: &[Site], convention: Convention) -> Arguments {
    super::arguments(sites, convention, convention.float_arguments()).expect("known arguments")
}

fn at(position: u64) -> Option<u64> {
    Some(0x1000 + 4 * position)
}

fn load(base: u16) -> Expr {
    Expr::Load {
        addr: Box::new(Expr::bin(BinOp::Add, Expr::reg(base, 64), Expr::number(8))),
        width: 8,
        signed: false,
    }
}

fn call_as(kind: CallKind, target: u64) -> Stmt {
    Stmt {
        at: None,
        kind: StmtKind::Call(Call {
            target: Some(target),
            outputs: vlk_ir::ir::fallback_call_outputs(
                Convention::Aapcs64,
                vlk_base::target::Isa::AArch64,
                None,
            ),
            ..Call::new(kind, Convention::Aapcs64)
        }),
    }
}

fn call(target: u64) -> Stmt {
    call_as(CallKind::Invoke, target)
}

fn ret() -> Stmt {
    Stmt::ret(Expr::reg(0, 64))
}

/// Branches to the block `target` where `register` is zero.
fn branch(register: u16, target: u64) -> Stmt {
    Stmt::brif(
        Cond::Eq,
        Expr::reg(register, 64),
        Expr::number(0),
        0x1000 + 0x100 * target,
    )
}

fn image() -> vlk_loader::loader::Image {
    vlk_loader::loader::Image::from_code(vlk_base::target::Isa::AArch64, 0, Vec::new())
}

/// Each statement as an instruction of its own.
fn sites(blocks: Vec<Vec<Stmt>>) -> Vec<Site> {
    let mut next = 0;
    let blocks: Vec<Block> = blocks
        .into_iter()
        .enumerate()
        .map(|(index, mut stmts)| {
            for stmt in &mut stmts {
                match stmt {
                    Stmt {
                        at: origin,
                        kind: StmtKind::Assign { .. },
                    }
                    | Stmt {
                        at: origin,
                        kind: StmtKind::Store { .. },
                    } if origin.is_none() => {
                        *origin = at(next);
                        next += 1;
                    }
                    _ => {}
                }
            }
            Block {
                start: 0x1000 + 0x100 * index as u64,
                stmts,
            }
        })
        .collect();
    sites_of(
        &image(),
        &blocks,
        Convention::Aapcs64,
        &std::iter::once(IMPORT).collect(),
        &Default::default(),
    )
}

fn integers(blocks: Vec<Vec<Stmt>>) -> Vec<Register> {
    let sites = sites(blocks);
    assert_eq!(sites.len(), 1);
    sites[0].integers.clone()
}

fn counted(functions: Vec<Vec<Vec<Stmt>>>) -> Option<usize> {
    let sites: Vec<Site> = functions.into_iter().flat_map(sites).collect();
    count(sites.iter().map(|site| site.integers.as_slice()))
}

#[test]
fn one_call_that_sets_the_argument_shows_it_for_those_that_pass_a_result() {
    // f(x); isError(its result), and isError(*p) elsewhere.
    let passed_on = vec![vec![call(OTHER), call(IMPORT), ret()]];
    let sets = vec![vec![assign(0, load(19)), call(IMPORT), ret()]];
    assert_eq!(counted(vec![passed_on.clone(), sets]), Some(1));
    // Nowhere set, it stays unknown: x0 merely holds the last result.
    assert_eq!(counted(vec![passed_on.clone(), passed_on]), None);
}

#[test]
fn a_write_that_something_else_reads_shows_no_argument() {
    // ldr w0, [x22]; cbz w0; bl clock
    assert_eq!(
        integers(vec![
            vec![assign(0, load(22)), branch(0, 2)],
            vec![call(IMPORT)],
            vec![assign(0, Expr::number(1)), ret()],
        ])[0],
        Register::Held
    );
    // mov w0, #0; cbz x9; bl __error, and on the other path that 0 is
    // returned.
    assert_eq!(
        integers(vec![
            vec![assign(0, Expr::number(0)), branch(9, 2)],
            vec![call(IMPORT), assign(0, Expr::number(1)), ret()],
            vec![ret()],
        ])[0],
        Register::Held
    );
    // Overwritten on the other path, it is there for the call.
    assert_eq!(
        integers(vec![
            vec![assign(0, Expr::number(0)), branch(9, 2)],
            vec![call(IMPORT), ret()],
            vec![assign(0, Expr::number(1)), ret()],
        ])[0],
        Register::Set
    );
}

#[test]
fn a_write_an_instruction_makes_beside_another_shows_no_argument() {
    // ldr x0, [x1], #8
    let beside = |index, value| Stmt {
        at: Some(0x4000),
        kind: StmtKind::Assign {
            dest: RegRef { index, width: 64 },
            value,
        },
    };
    let step = Expr::bin(BinOp::Add, Expr::reg(1, 64), Expr::number(8));
    let shown = integers(vec![vec![
        beside(0, load(1)),
        beside(1, step),
        call(IMPORT),
        ret(),
    ]]);
    assert_eq!(shown[1], Register::Held);
}

#[test]
fn calls_with_different_counts_show_the_least() {
    // g(1, 2), and g(1) after a call that leaves x1 changed.
    let two = vec![vec![
        assign(0, Expr::number(1)),
        assign(1, Expr::number(2)),
        call(IMPORT),
        ret(),
    ]];
    let one = vec![vec![
        call(OTHER),
        assign(0, Expr::number(1)),
        call(IMPORT),
        ret(),
    ]];
    assert_eq!(counted(vec![two, one]), Some(1));
}

#[test]
fn a_register_another_call_changed_contradicts_the_count() {
    // x2 is written, but x1 holds nothing.
    let gap = vec![vec![
        call(OTHER),
        assign(2, Expr::number(1)),
        call(IMPORT),
        ret(),
    ]];
    assert_eq!(counted(vec![gap.clone()]), None);
    let three = vec![vec![
        assign(0, Expr::number(1)),
        assign(1, Expr::number(1)),
        assign(2, Expr::number(1)),
        call(IMPORT),
        ret(),
    ]];
    assert_eq!(counted(vec![three, gap]), None);
}

#[test]
fn a_tail_call_shows_no_argument_by_what_leaving_restores_or_clears() {
    let left = |value| {
        integers(vec![vec![
            assign(0, value),
            call_as(CallKind::Tail, IMPORT),
            ret(),
        ]])[0]
    };
    assert_eq!(left(load(SP)), Register::Held);
    assert_eq!(left(Expr::number(0)), Register::Held);
    assert_eq!(left(Expr::number(5)), Register::Set);
    assert_eq!(left(load(19)), Register::Set);
}

#[test]
fn code_nothing_reaches_shows_nothing() {
    let unreached = vec![
        vec![ret()],
        vec![assign(0, Expr::number(5)), call(IMPORT), ret()],
    ];
    assert!(sites(unreached).is_empty());
    // Past an instruction not decoded, no register is known.
    let unknown = Stmt {
        at: at(100),
        kind: StmtKind::Unsupported {
            text: String::new(),
            writes: None,
        },
    };
    assert_eq!(
        integers(vec![vec![
            assign(0, Expr::number(5)),
            unknown,
            call(IMPORT),
            ret()
        ]])[0],
        Register::Lost
    );
}

#[test]
fn floating_point_arguments_count_apart() {
    let floats = Convention::Aapcs64.float_arguments();
    let sites = sites(vec![vec![
        assign(0, Expr::number(1)),
        assign(floats[0], Expr::number(1)),
        assign(floats[1], Expr::number(1)),
        call(IMPORT),
        ret(),
    ]]);
    let integers = count(sites.iter().map(|site| site.integers.as_slice()));
    let floats = count(sites.iter().map(|site| site.floats.as_slice()));
    assert_eq!((integers, floats), (Some(1), Some(2)));
}

#[test]
fn floating_point_arguments_take_the_positions_no_integer_does() {
    let site = |integers: &[usize], floats: &[usize]| Site {
        target: IMPORT,
        at: None,
        integers: registers(4, integers),
        floats: registers(4, floats),
        result_address: None,
        full: false,
        unused: 0,
    };
    fn registers(count: usize, set: &[usize]) -> Vec<Register> {
        (0..count)
            .map(|position| {
                if set.contains(&position) {
                    Register::Set
                } else {
                    Register::Held
                }
            })
            .collect()
    }
    // f(double, int, double).
    let mixed = || site(&[1], &[0, 2]);
    assert_eq!(positions(&[mixed()], Convention::Win64), Some((0b101, 3)));
    // The second floating-point register, whatever the position of its argument.
    assert_eq!(
        positions(&[site(&[1], &[0, 1])], Convention::Elfv2),
        Some((0b101, 3))
    );
    // f(x, y + 1, 3.0) with x in place already, beside a call that sets all three.
    for convention in [Convention::Win64, Convention::Elfv2] {
        let sites = [site(&[], &[1, 2]), site(&[], &[0, 1, 2])];
        assert_eq!(positions(&sites, convention), Some((0b111, 3)));
    }
    // A variadic call passes a float in both registers of its position.
    assert_eq!(
        positions(&[site(&[0, 1], &[1])], Convention::Win64),
        Some((0b10, 2))
    );
    // Calls that differ in the first position agree on none.
    assert_eq!(
        positions(&[mixed(), site(&[0], &[1])], Convention::Win64),
        Some((0, 0))
    );
    assert_eq!(
        positions(&[mixed(), site(&[], &[])], Convention::Win64),
        Some((0b101, 3))
    );
}

#[test]
fn a_float_used_right_after_the_call_is_its_result() {
    use vlk_ir::ir::Operation;
    let slot = Convention::Aapcs64.float_arguments()[0];
    let sum = |register| {
        let one = Expr::number(1f64.to_bits());
        let args = vec![Expr::reg(register, 64), one];
        assign(
            slot,
            Expr::apply(Operation::FloatAdd(Precision::Double), args),
        )
    };
    let results = |stmts| {
        let block = Block {
            start: 0x1000,
            stmts,
        };
        results_of(&image(), &[block], slot, &std::iter::once(IMPORT).collect())
    };
    let found = vec![(IMPORT, Precision::Double)];
    assert_eq!(results(vec![call(IMPORT), sum(slot), ret()]), found);
    // Written first, or left by another call.
    let written = vec![
        call(IMPORT),
        assign(slot, Expr::number(0)),
        sum(slot),
        ret(),
    ];
    assert_eq!(results(written), []);
    assert_eq!(
        results(vec![call(IMPORT), call(OTHER), sum(slot), ret()]),
        []
    );
    assert_eq!(results(vec![call(IMPORT), sum(slot + 2), ret()]), []);
}

#[test]
fn a_float_a_wrapper_hands_back_is_the_result_of_its_import() {
    // wrapper: str x30, [sp, #-16]!; bl 0x1000; ldr x30, [sp], #16; ret
    // user: the same with a call of the wrapper, then fadd d0, d0, d0
    let words = [
        0xf81f_0ffe_u32,
        0x9400_03ff,
        0xf841_07fe,
        0xd65f_03c0,
        0xf81f_0ffe,
        0x97ff_fffb,
        0x1e60_2800,
        0xf841_07fe,
        0xd65f_03c0,
    ];
    let returned = |words: &[u32]| {
        let code: Vec<u8> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
        let isa = vlk_base::target::Isa::AArch64;
        let mut image = vlk_loader::loader::Image::from_code(isa, 0, code);
        image.imports.insert(0x1000, "make".to_owned());
        for (addr, size) in [(0, 16), (16, words.len() as u64 * 4 - 16)] {
            let function = vlk_loader::loader::Function {
                addr,
                size: Some(size),
                size_estimated: false,
                name: None,
                aliases: Vec::new(),
                library: None,
                sources: Vec::new(),
            };
            image.functions.insert(addr, function);
        }
        let program = vlk_program::program::Program::new(image);
        crate::analysis::summary::summary(&program, 0x1000).float_return
    };
    assert_eq!(returned(&words), 8);
    // The user leaves the register alone.
    let unread = words.map(|word| {
        if word == 0x1e60_2800 {
            0xd503_201f
        } else {
            word
        }
    });
    assert_eq!(returned(&unread), 0);
}

#[test]
fn a_float_an_import_called_through_its_slot_returns_is_returned() {
    let code = [
        // push rax; call [rip + 0xffa], the slot at 0x1001; pop rcx; ret
        &[0x50, 0xff, 0x15, 0xfa, 0x0f, 0, 0, 0x59, 0xc3][..],
        // push rax; call 0; addsd xmm0, xmm0; pop rcx; ret
        &[0x50, 0xe8, 0xf1, 0xff, 0xff, 0xff],
        &[0xf2, 0x0f, 0x58, 0xc0, 0x59, 0xc3],
        // push rax; call [rip + 0xfe5]; pop rcx; ret
        &[0x50, 0xff, 0x15, 0xe5, 0x0f, 0, 0, 0x59, 0xc3],
    ]
    .concat();
    let isa = vlk_base::target::Isa::X86_64;
    let mut image = vlk_loader::loader::Image::from_code(isa, 0, code);
    image.imports.insert(0x1001, "make".to_owned());
    for (addr, size) in [(0, 9), (9, 12), (21, 9)] {
        let function = vlk_loader::loader::Function {
            addr,
            size: Some(size),
            size_estimated: false,
            name: None,
            aliases: Vec::new(),
            library: None,
            sources: Vec::new(),
        };
        image.functions.insert(addr, function);
    }
    let program = vlk_program::program::Program::new(image);
    let returned = |addr| crate::analysis::summary::summary(&program, addr).float_return;
    assert_eq!([0, 9, 21].map(returned), [8; 3]);
}

#[test]
fn a_float_write_that_clears_the_rest_of_its_register_shows_an_argument() {
    // ldr d0, [x19]
    let slot = Convention::Aapcs64.float_arguments()[0];
    let part = |index, value| Stmt {
        at: Some(0x4000),
        kind: StmtKind::Assign {
            dest: RegRef { index, width: 64 },
            value,
        },
    };
    let sites = sites(vec![vec![
        part(slot, load(19)),
        part(slot + 1, Expr::number(0)),
        call(IMPORT),
        ret(),
    ]]);
    assert_eq!(sites[0].floats[0], Register::Set);
}

#[test]
fn a_register_also_kept_in_the_frame_counts_as_the_other_calls_show() {
    let keep = || {
        Stmt::store(
            Expr::bin(BinOp::Add, Expr::reg(SP, 64), Expr::number(8)),
            Expr::bin(BinOp::And, Expr::reg(1, 64), Expr::number(0xffff_ffff)),
            4,
        )
    };
    // fill(p, 1), whose 1 is kept for the next call.
    let kept = vec![vec![
        assign(0, load(SP)),
        assign(1, Expr::number(1)),
        keep(),
        call(IMPORT),
        ret(),
    ]];
    let shown = integers(kept.clone());
    assert_eq!(shown[..2], [Register::Set, Register::Kept]);
    let both = vec![vec![
        assign(0, load(SP)),
        assign(1, load(SP)),
        call(IMPORT),
        ret(),
    ]];
    let one = vec![vec![assign(0, load(SP)), call(IMPORT), ret()]];
    assert_eq!(counted(vec![kept.clone(), both]), Some(2));
    // A variable set before a call that takes one argument.
    assert_eq!(counted(vec![kept.clone(), one]), Some(1));
    assert_eq!(counted(vec![kept]), Some(1));
    // A store through another register is a use of the value.
    let through = Stmt::store(Expr::reg(19, 64), Expr::reg(1, 32), 4);
    assert_eq!(
        integers(vec![vec![
            assign(1, Expr::number(1)),
            through,
            call(IMPORT),
            ret(),
        ]])[1],
        Register::Held
    );
}

#[test]
fn the_address_of_a_local_may_be_an_argument_though_the_local_is_reached_by_it() {
    let local = || Expr::bin(BinOp::Add, Expr::reg(SP, 64), Expr::number(8));
    let shown = |use_of_it: Stmt| {
        integers(vec![vec![
            assign(0, load(19)),
            assign(1, local()),
            use_of_it,
            call(IMPORT),
            ret(),
        ]])[1]
    };
    let through = Stmt::store(Expr::reg(1, 64), Expr::number(0), 4);
    assert_eq!(shown(through), Register::Shared);
    // Its address is a value of its own once something else has it.
    let elsewhere = Stmt::store(Expr::reg(19, 64), Expr::reg(1, 64), 8);
    assert_eq!(shown(elsewhere), Register::Held);
}

#[test]
fn a_value_copied_to_another_argument_of_the_call_may_be_an_argument_itself() {
    let shown = |after: Vec<Stmt>| {
        let mut code = vec![assign(1, load(SP)), assign(0, Expr::reg(1, 64))];
        code.extend(after);
        code.extend([call(IMPORT), ret()]);
        integers(vec![code])
    };
    assert_eq!(shown(vec![])[..2], [Register::Set, Register::Shared]);
    // Not where what else is copied from it is no argument of the call.
    let kept = Stmt::store(Expr::reg(19, 64), Expr::reg(0, 64), 8);
    assert_eq!(shown(vec![kept])[..2], [Register::Held, Register::Held]);
}

#[test]
fn the_register_that_holds_where_a_call_goes_is_no_argument() {
    let slot = || Expr::Load {
        addr: Box::new(Expr::number(IMPORT)),
        width: 8,
        signed: false,
    };
    let jump = Stmt {
        at: None,
        kind: StmtKind::Call(Call {
            target: Some(IMPORT),
            through: Some(slot()),
            ..Call::new(CallKind::Tail, Convention::Aapcs64)
        }),
    };
    let shown = integers(vec![vec![
        assign(0, load(19)),
        assign(1, slot()),
        jump.clone(),
    ]]);
    assert_eq!(shown[..2], [Register::Set, Register::Held]);
    // Another value in the same register is one.
    let shown = integers(vec![vec![assign(0, load(19)), assign(1, load(19)), jump]]);
    assert_eq!(shown[..2], [Register::Set, Register::Set]);
}

fn site(integers: [Register; 4], floats: [Register; 3]) -> Site {
    Site {
        target: IMPORT,
        at: None,
        integers: integers.to_vec(),
        floats: floats.to_vec(),
        result_address: None,
        full: false,
        unused: 0,
    }
}

#[test]
fn a_register_as_the_function_was_entered_yields_to_a_float_and_to_other_calls() {
    use Register::{Entered, Held, Lost, Set};
    // f(1.0, x, x), whose second argument the third is copied from.
    for integer in [Entered, Lost] {
        let call = site([integer; 4], [Set, Held, Set]);
        assert_eq!(positions(&[call], Convention::Win64), Some((0b111, 3)));
    }
    // g(k, x + 1.0) in a function that only hands k on, alone and beside g(3, 4.0).
    let call = site([Entered; 4], [Set, Entered, Entered]);
    let alone = positions(std::slice::from_ref(&call), Convention::Elfv2);
    assert_eq!(alone, Some((0b1, 1)));
    let sets = site([Set, Entered, Entered, Entered], [Set, Entered, Entered]);
    let both = positions(&[call, sets], Convention::Elfv2);
    assert_eq!(both, Some((0b10, 2)));
}

#[test]
fn a_parameter_handed_on_is_passed_before_a_later_argument_and_open_after_the_last() {
    use Register::{Entered, Handed, Held, Lost, Set};
    let open = |sites: &[Site], convention: Convention| {
        let floats = convention.float_arguments();
        let known = super::arguments(sites, convention, floats);
        undecided(&sites[0], sites, known.as_ref(), convention, floats).map(|call| call.known)
    };
    // f(x, k, 2.0) in a function of x and k.
    let call = site([Handed, Held, Held, Held], [Handed, Set, Held]);
    let sites = [call.clone()];
    assert_eq!(count_floats(&arguments(&sites, Convention::SysV)), 2);
    assert_eq!(open(&sites, Convention::SysV), Some(2));
    // Another call sets the integer, or leaves its register changed.
    let sets = site([Set, Held, Held, Held], [Set, Set, Held]);
    let sites = [call.clone(), sets];
    assert_eq!(
        arguments(&sites, Convention::SysV).counted(Convention::SysV),
        1
    );
    assert_eq!(open(&sites, Convention::SysV), None);
    let lost = site([Lost; 4], [Set, Set, Lost]);
    assert_eq!(open(&[call, lost], Convention::SysV), None);
    // Of a position, the register that holds the parameter passes it.
    let call = site([Held, Handed, Held, Held], [Handed, Held, Set]);
    assert_eq!(
        positions(std::slice::from_ref(&call), Convention::Win64),
        Some((0b101, 3))
    );
    assert_eq!(open(&[call], Convention::Win64), None);
    // Under the PowerPC ELF v2 ABI a float takes the place of an integer though not its
    // register: a third integer would be in the register after. Another call that sets all
    // three settles it, but not one in a function nothing shows to have the parameter.
    let call = site([Held, Handed, Held, Held], [Handed, Set, Held]);
    let read = [call.clone()];
    assert_eq!(positions(&read, Convention::Elfv2), Some((0b11, 2)));
    assert_eq!(open(&read, Convention::Elfv2), Some(2));
    // Nothing else explains a parameter the function does not read.
    let call = Site {
        unused: 0b10,
        ..call
    };
    let untouched = site([Entered; 4], [Handed, Set, Entered]);
    for sites in [vec![call.clone()], vec![call.clone(), untouched]] {
        assert_eq!(positions(&sites, Convention::Elfv2), Some((0b101, 3)));
        assert_eq!(open(&sites, Convention::Elfv2), Some(3));
    }
    // One that leaves the register changed passes two floats.
    let floats = site([Held, Lost, Held, Held], [Set, Set, Held]);
    let sites = [call.clone(), floats];
    assert_eq!(positions(&sites, Convention::Elfv2), Some((0b11, 2)));
    assert_eq!(open(&sites, Convention::Elfv2), None);
    let sets = site([Held, Set, Held, Held], [Set, Set, Held]);
    let sites = [call, sets];
    assert_eq!(positions(&sites, Convention::Elfv2), Some((0b101, 3)));
    assert_eq!(open(&sites, Convention::Elfv2), None);
    // A call that sets one more settles what a parameter in place is.
    let one = site([Set, Handed, Held, Held], [Held; 3]);
    let two = site([Set, Set, Held, Held], [Held; 3]);
    let sites = [one.clone(), two];
    assert_eq!(
        arguments(&sites, Convention::SysV).counted(Convention::SysV),
        2
    );
    assert_eq!(open(&sites, Convention::SysV), None);
    assert_eq!(open(&[one], Convention::SysV), Some(1));
}

#[test]
fn calls_that_show_no_argument_do_not_say_that_the_import_takes_none() {
    use Register::{Entered, Given, Held, Lost, Set};
    let shown = |sites: &[Site], convention: Convention| {
        super::arguments(sites, convention, convention.float_arguments())
    };
    let sets = site([Set, Set, Held, Held], [Held; 3]);
    let untouched = site([Entered; 4], [Held; 3]);
    // The two words of a result handed on, of which only the first is known to be one.
    let result = site([Given, Lost, Lost, Lost], [Lost; 3]);
    for convention in [Convention::Aapcs32, Convention::SysV, Convention::Win64] {
        assert!(shown(std::slice::from_ref(&untouched), convention).is_none());
        assert!(shown(&[sets.clone(), result.clone()], convention).is_none());
        let known = shown(&[sets.clone(), untouched.clone()], convention).unwrap();
        assert_eq!(known.counted(convention), 2, "{convention:?}");
    }
}

#[test]
fn a_call_that_shows_no_argument_is_open_while_the_first_register_is_untouched() {
    use Register::{Entered, Held, Lost, Set};
    let call = site([Entered; 4], [Entered; 3]);
    for convention in [Convention::SysV, Convention::Win64] {
        let open = |others: &[Site]| {
            let sites = [std::slice::from_ref(&call), others].concat();
            let shown = super::arguments(&sites, convention, convention.float_arguments());
            unshown(&call, &sites, shown.as_ref(), convention).is_some()
        };
        assert!(open(&[]), "{convention:?}");
        // Another call shows what the import takes, or that it takes nothing.
        assert!(!open(&[site([Set, Held, Held, Held], [Held; 3])]));
        assert!(!open(&[site([Lost; 4], [Lost; 3])]));
        // Where a third passes fewer, each tells its own.
        let sets = site([Set, Set, Held, Held], [Held; 3]);
        let fewer = site([Register::Given, Lost, Lost, Lost], [Lost; 3]);
        assert!(open(&[sets, fewer]), "{convention:?}");
        // What the last call returned may be what this one takes.
        let result = site([Register::Given, Held, Held, Held], [Held; 3]);
        assert!(unshown(&result, std::slice::from_ref(&result), None, convention).is_some());
        // So may what the function also keeps in its frame.
        let kept = site([Register::Kept, Register::Kept, Held, Held], [Held; 3]);
        assert_eq!(
            unshown(&kept, std::slice::from_ref(&kept), None, convention),
            Some(super::Undecided {
                known: 0,
                handed: convention.arguments()[..2].to_vec(),
            })
        );
        let held = site([Held; 4], [Held; 3]);
        assert_eq!(
            unshown(&held, std::slice::from_ref(&held), None, convention),
            None
        );
    }
}

#[test]
fn an_integer_may_follow_the_words_of_the_floats_of_o32() {
    use Register::{Entered, Held, Lost, Set};
    let open = |integers| {
        let sites = [site(integers, [Set, Entered, Held])];
        let shown = arguments(&sites, Convention::O32);
        unshown(&sites[0], &sites, Some(&shown), Convention::O32).is_some()
    };
    assert!(open([Entered; 4]));
    assert!(open([Lost, Lost, Entered, Entered]));
    assert!(!open([Entered, Entered, Lost, Lost]));
}

#[test]
fn a_call_that_hands_on_its_float_may_hand_on_an_integer() {
    use Register::{Entered, Set};
    let handed = site([Entered; 4], [Entered; 3]);
    let sites = [handed.clone(), site([Entered; 4], [Set, Entered, Entered])];
    for convention in [Convention::SysV, Convention::O32] {
        let shown = arguments(&sites, convention);
        assert!(
            unshown(&handed, &sites, Some(&shown), convention).is_some(),
            "{convention:?}"
        );
    }
}

#[test]
fn an_open_call_hands_on_the_parameters_up_to_the_first_other_register() {
    use Register::{Handed, Held, Lost, Set};
    let handed = |sites: &[Site], convention: Convention| {
        let floats = convention.float_arguments();
        let known = super::arguments(sites, convention, floats);
        undecided(&sites[0], sites, known.as_ref(), convention, floats)
            .map(|call| (call.known, call.handed))
    };
    let (integers, floats) = (
        Convention::SysV.arguments(),
        Convention::SysV.float_arguments(),
    );
    let call = site([Set, Handed, Handed, Held], [Handed, Held, Handed]);
    let expected = vec![integers[1], integers[2], floats[0]];
    assert_eq!(
        handed(std::slice::from_ref(&call), Convention::SysV),
        Some((1, expected))
    );
    // Another call leaves the third register changed, so it passes nothing.
    let lost = site([Held, Held, Lost, Held], [Held; 3]);
    let expected = vec![integers[1], floats[0]];
    assert_eq!(handed(&[call, lost], Convention::SysV), Some((1, expected)));
    // Of a position, the register that holds the parameter.
    let call = site([Handed, Held, Handed, Held], [Held, Handed, Held]);
    let expected = vec![
        Convention::Win64.arguments()[0],
        Convention::Win64.float_arguments()[1],
        Convention::Win64.arguments()[2],
    ];
    assert_eq!(handed(&[call], Convention::Win64), Some((0, expected)));
}

#[test]
fn leading_floats_of_o32_take_the_words_of_the_integer_registers() {
    use Register::{Held, Set};
    let shown = |integers, floats| {
        arguments(&[site(integers, floats)], Convention::O32)
            .registers()
            .collect::<Vec<_>>()
    };
    let two = site([Held; 4], [Set, Set, Held]);
    let leading = |floats: &[Precision], words, integers| Leading {
        floats: floats.to_vec(),
        words,
        integers,
    };
    let (single, double) = (Precision::Single, Precision::Double);
    assert_eq!(leading_floats(&[two]), Some(leading(&[double; 2], 4, 0)));
    // The integer after them shows how wide they are.
    let after = site([Held, Held, Set, Held], [Set, Set, Held]);
    assert_eq!(leading_floats(&[after]), Some(leading(&[single; 2], 2, 3)));
    let after = site([Held, Held, Held, Set], [Set, Set, Held]);
    let mixed = leading(&[double, single], 3, 4);
    assert_eq!(leading_floats(&[after]), Some(mixed));
    // f(double, int), f(float, int), f(double, double) and f(int, int).
    let registers = Convention::O32.arguments();
    let floats = Convention::O32.float_arguments();
    let integers = [Held, Held, Set, Held];
    assert_eq!(
        shown(integers, [Set, Held, Held]),
        [floats[0], registers[2]]
    );
    let integers = [Held, Set, Held, Held];
    assert_eq!(
        shown(integers, [Set, Held, Held]),
        [floats[0], registers[1]]
    );
    assert_eq!(shown([Held; 4], [Set, Set, Held]), floats);
    assert_eq!(shown([Set, Set, Held, Held], [Held; 3]), registers[..2]);
}

#[test]
fn a_write_of_part_of_a_register_reads_no_parameter() {
    let low = |rest: Expr| {
        Expr::bin(
            BinOp::Or,
            Expr::bin(BinOp::And, rest, Expr::number(!0xff)),
            Expr::number(1),
        )
    };
    let read = |value: Expr| {
        let blocks = [Block {
            start: 0,
            stmts: vec![assign(3, value)],
        }];
        let reads = entry_reads(&image(), &blocks, Convention::Aapcs64);
        reads.into_keys().collect::<FxHashSet<u16>>()
    };
    assert!(read(low(Expr::reg(3, 64))).is_empty());
    assert!(read(low(Expr::reg(2, 64))).contains(&2));
}

#[test]
fn the_name_of_an_import_bounds_its_arguments() {
    use Register::{Entered, Handed, Held, Lost, Set};
    let settled = |name: &str, convention, integers| {
        let mut image = image();
        image.imports.insert(IMPORT, name.to_owned());
        let site = site(integers, [Held; 3]);
        let named = super::Named::of(&image, IMPORT, convention)?;
        let settled = named.settle(&image, std::slice::from_ref(&site), convention)?;
        let further = settled
            .undecided(&site, convention, || unreachable!("the name bounds them"))
            .map(|call| call.handed.len());
        Some((
            settled.arguments.counted(convention),
            count_floats(&settled.arguments),
            further,
        ))
    };
    // release(void *), whose result may be a structure only where x0 tells of it.
    let release = "_Z7releasePv";
    let untouched = [Entered; 4];
    assert_eq!(
        settled(release, Convention::Aapcs64, untouched),
        Some((1, 0, None))
    );
    assert_eq!(
        settled(release, Convention::SysV, [Handed, Handed, Handed, Held]),
        Some((1, 0, Some(1)))
    );
    assert_eq!(
        settled(release, Convention::SysV, [Handed, Lost, Lost, Lost]),
        Some((1, 0, None))
    );
    // A::f(int) takes the object where a call sets both registers.
    let member = "_ZN1A1fEi";
    assert_eq!(
        settled(member, Convention::Aapcs64, [Held, Set, Held, Held]),
        Some((2, 0, None))
    );
    assert_eq!(
        settled(member, Convention::Aapcs64, [Handed, Handed, Held, Held]),
        Some((1, 0, Some(1)))
    );
    // A::f(int) const
    assert_eq!(
        settled("_ZNK1A1fEi", Convention::Aapcs64, untouched),
        Some((2, 0, None))
    );
    // std::f(float, char const *, double)
    assert_eq!(
        settled("_ZSt1ffPKcd", Convention::Aapcs64, untouched),
        Some((1, 2, None))
    );
    // f(A) may take a structure or an enumeration.
    assert_eq!(settled("_Z1f1A", Convention::Aapcs64, untouched), None);
}

#[test]
fn a_register_only_the_calls_of_an_import_read_holds_the_address_of_its_result() {
    let shown = |functions: Vec<Vec<Vec<Stmt>>>| {
        let sites: Vec<Site> = functions.into_iter().flat_map(sites).collect();
        returns_in_memory(sites.iter())
    };
    let store = |value: u16| Stmt::store(Expr::reg(19, 64), Expr::reg(value, 64), 8);
    // mov x8, sp; bl make
    let sets = || vec![vec![assign(8, Expr::reg(SP, 64)), call(IMPORT), ret()]];
    // ldr x8, [x19, #8]; str x8, [x19]; bl make
    let scratch = || vec![vec![assign(8, load(19)), store(8), call(IMPORT), ret()]];
    // b make
    let handed = || vec![vec![call_as(CallKind::Tail, IMPORT)]];
    // bl other; bl make
    let lost = || vec![vec![call(OTHER), call(IMPORT), ret()]];
    assert!(shown(vec![sets()]));
    assert!(shown(vec![sets(), handed()]));
    assert!(!shown(vec![handed()]));
    assert!(!shown(vec![sets(), scratch()]));
    assert!(!shown(vec![sets(), lost()]));
}

#[test]
fn an_import_is_declared_with_the_float_that_c_would_pass_elsewhere() {
    use vlk_base::target::{FloatAbi, Isa};
    let words = [
        // addi sp, sp, -16; sw ra, 12(sp); fadd.s fa0, fa0, fa0; addi a0, a0, 1
        0xff01_0113_u32,
        0x0011_2623,
        0x00a5_7553,
        0x0015_0513,
        // jal 0x1000; lw ra, 12(sp); addi sp, sp, 16; addi a0, a0, 1; ret
        0x7f10_00ef,
        0x00c1_2083,
        0x0101_0113,
        0x0015_0513,
        0x0000_8067,
    ];
    let code: Vec<u8> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
    let types = |abi| {
        let mut image = vlk_loader::loader::Image::from_code(Isa::RiscV32, 0, code.clone());
        image.float_abi = abi;
        image.imports.insert(0x1000, "draw".to_owned());
        let function = vlk_loader::loader::Function {
            addr: 0,
            size: Some(code.len() as u64),
            size_estimated: false,
            name: None,
            aliases: Vec::new(),
            library: None,
            sources: Vec::new(),
        };
        image.functions.insert(0, function.clone());
        let program = vlk_program::program::Program::new(image);
        let ir = crate::analysis::analyze(&program, &function, None)
            .expect("the function is analyzed")
            .ir;
        let callee = ir.callee(0x1000).expect("the import is called");
        assert!(callee.float_bits.is_some(), "{abi:?}");
        let types = callee.arguments.as_ref();
        types.map(|types| types.iter().map(ToString::to_string).collect::<Vec<_>>())
    };
    assert_eq!(
        types(FloatAbi::Single),
        Some(vec!["uint32_t".to_owned(), "float".to_owned()])
    );
    assert_eq!(types(FloatAbi::Double), None);
}

/// `runtime.vgetrandom1` calls the kernel's code with the arguments Go gave it, which on
/// `AArch64` are where C takes them: its code never names them.
#[test]
fn go_s_assembly_hands_its_arguments_on_to_c() {
    let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .join("tests/fixtures/go_probe_arm64_1_27");
    let program = vlk_program::program::Program::new(crate::lift::load(&path).unwrap());
    let addr = program
        .image()
        .functions
        .values()
        .find(|function| function.name.as_deref() == Some("runtime.vgetrandom1"))
        .unwrap()
        .addr;
    let summary = crate::analysis::summary(&program, addr);
    let arguments = summary.arguments.expect("known arguments");
    assert_eq!(arguments.registers().collect::<Vec<_>>(), [0, 1, 2, 3, 4]);
}

/// A variadic function saves the registers past its named parameters; one that saves them all,
/// as unoptimized code does, reads a parameter from each.
#[test]
fn a_saved_register_of_a_variadic_function_is_no_parameter() {
    let read = |first: u16| {
        let store = |register: u16, at: i64| {
            let to = Expr::bin(BinOp::Add, Expr::reg(SP, 64), Expr::number(at as u64));
            Stmt::store(to, Expr::reg(register, 64), 8)
        };
        let mut stmts: Vec<Stmt> = (first..8)
            .map(|register| store(register, -0x40 + 8 * i64::from(register)))
            .collect();
        stmts.extend((32..48).map(|half| store(half, -0xc0 + 8 * i64::from(half - 32))));
        stmts.push(Stmt::ret(Expr::reg(0, 64)));
        let blocks = [Block { start: 0, stmts }];
        super::Read::of(&image(), &blocks, Convention::Aapcs64)
    };
    let variadic = read(2);
    assert_eq!(variadic.parameters, [0].into_iter().collect());
    assert_eq!(variadic.further, (2..8).collect());
    let spilled = read(0);
    assert!((0..8).all(|register| spilled.parameters.contains(&register)));
    assert!(spilled.further.is_empty());
}

#[test]
fn calls_agree_up_to_where_one_passes_an_integer_and_one_a_float() {
    use Register::{Entered, Held, Lost, Set};
    let kinds = |site: &Site, sites: &[Site], convention: Convention| {
        let floats = convention.float_arguments();
        let shown = arguments(sites, convention);
        let own = super::passed(site, &shown, convention, floats);
        let own: Vec<bool> = own.pieces().map(super::is_float).collect();
        (shown.values.len(), own)
    };
    // f(k, 7, 2.5) beside f(k, 2.5, 9).
    let two = site([Set, Set, Lost, Lost], [Held, Held, Set]);
    let three = site([Set, Lost, Set, Lost], [Held, Set, Held]);
    let sites = [two, three];
    for convention in [Convention::Win64, Convention::N64] {
        let (agreed, own) = kinds(&sites[0], &sites, convention);
        assert_eq!((agreed, own), (1, vec![false, false, true]));
        let (_, own) = kinds(&sites[1], &sites, convention);
        assert_eq!(own, [false, true, false]);
    }
    // Windows passes a float in both registers where no prototype names it.
    let doubled = site([Set, Set, Lost, Lost], [Held, Set, Held]);
    let (_, own) = kinds(&doubled, std::slice::from_ref(&doubled), Convention::Win64);
    assert_eq!(own, [false, true]);
    // Under the PowerPC ELF v2 ABI the first float registers hold them. g(x, 2.5) uses the
    // first integer register for something else, which g(k, x, 7) sets.
    let integers = site([Set, Set, Lost, Lost], [Held; 3]);
    let floats = site([Held, Entered, Lost, Lost], [Set, Set, Held]);
    let sites = [integers, floats];
    let (_, own) = kinds(&sites[1], &sites, Convention::Elfv2);
    assert_eq!(own, [true, true]);
    // Where that may be a parameter it hands on, it is one.
    let floats = site([Entered, Set, Lost, Lost], [Set, Held, Held]);
    let sites = [sites[0].clone(), floats];
    let (_, own) = kinds(&sites[1], &sites, Convention::Elfv2);
    assert_eq!(own, [false, false, true]);
}

#[test]
fn a_call_is_open_while_the_register_after_its_arguments_is_untouched() {
    use Register::{Entered, Held, Lost, Set};
    let open = |site: &Site, sites: &[Site], convention: Convention| {
        let floats = convention.float_arguments();
        let shown = arguments(sites, convention);
        let own = super::passed(site, &shown, convention, floats);
        super::untouched(site, sites, &own, convention).map(|call| (call.known, call.handed))
    };
    let call = site([Set, Entered, Entered, Entered], [Entered; 3]);
    let changed = site([Set, Lost, Lost, Lost], [Lost; 3]);
    let more = site([Set, Set, Held, Held], [Held; 3]);
    for convention in [
        Convention::SysV,
        Convention::Win64,
        Convention::O32,
        Convention::Elfv2,
    ] {
        let alone = std::slice::from_ref(&call);
        assert_eq!(open(&call, alone, convention), Some((1, vec![])));
        let settled = [call.clone(), changed.clone()];
        assert_eq!(open(&call, &settled, convention), None, "{convention:?}");
        assert_eq!(open(&more, std::slice::from_ref(&more), convention), None);
    }
    // Under the PowerPC ELF v2 ABI the third place, a float's, may hold a parameter, as the
    // other call has an integer there.
    let float = site([Set, Set, Entered, Lost], [Set, Held, Held]);
    let integer = site([Set, Lost, Set, Lost], [Set, Held, Held]);
    let sites = [float, integer];
    assert_eq!(
        open(&sites[0], &sites, Convention::Elfv2),
        Some((3, vec![]))
    );
    let alone = std::slice::from_ref(&sites[0]);
    assert_eq!(open(&sites[0], alone, Convention::Elfv2), None);
}
