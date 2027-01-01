use super::{
    Leading, Register, Site, count, count_floats, entry_reads, leading_floats,
    may_return_in_memory, positions, results_of, returns_in_memory, sites_of, undecided, unshown,
};
use rustc_hash::FxHashSet;
use vlk_arch::arch::RegisterIndex;

use crate::testing::assign;
use vlk_ir::ir::{BinOp, Block, Call, Cond, Expr, RegRef, Stmt, StmtKind};
use vlk_program::program::Arguments;
use vlk_types::types::{CallKind, Convention, Precision};

const IMPORT: u64 = 0x9000;
const OTHER: u64 = 0x8000;
const SP: RegisterIndex = 31;

fn arguments(sites: &[Site], convention: Convention) -> Arguments {
    super::arguments(sites, convention, convention.float_arguments()).expect("known arguments")
}

fn at(position: u64) -> Option<u64> {
    Some(0x1000 + 4 * position)
}

fn load(base: RegisterIndex) -> Expr {
    Expr::load(
        Expr::bin(BinOp::Add, Expr::reg(base, 64), Expr::number(8)),
        8,
    )
}

fn call_as(kind: CallKind, target: u64) -> Stmt {
    Stmt::from(Call {
        target: Some(target),
        outputs: vlk_ir::ir::fallback_call_outputs(
            Convention::Aapcs64,
            vlk_base::target::Isa::AArch64,
            None,
        ),
        ..Call::new(kind, Convention::Aapcs64)
    })
}

fn call(target: u64) -> Stmt {
    call_as(CallKind::Invoke, target)
}

fn ret() -> Stmt {
    Stmt::ret(Expr::reg(0, 64))
}

/// Branches to the block `target` where `register` is zero.
fn branch(register: RegisterIndex, target: u64) -> Stmt {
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

fn sites(blocks: Vec<Vec<Stmt>>) -> Vec<Site> {
    sites_to(blocks, &[IMPORT])
}

/// Each statement as an instruction of its own.
fn sites_to(blocks: Vec<Vec<Stmt>>, targets: &[u64]) -> Vec<Site> {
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
        &|target| targets.contains(&target),
        &Default::default(),
        &|_| vlk_program::program::FloatLeft::Float,
        &|| false,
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
            dest: RegRef::new(index, 64),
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
fn an_instruction_that_loads_a_pair_sets_two_arguments() {
    // ldp x0, x1, [x2]
    let loaded = |index| Stmt {
        at: Some(0x4000),
        kind: StmtKind::Assign {
            dest: RegRef::new(index, 64),
            value: load(2),
        },
    };
    let shown = integers(vec![vec![loaded(0), loaded(1), call(IMPORT), ret()]]);
    assert_eq!(shown[..2], [Register::Set; 2]);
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
            reads: None,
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
        further: false,
        unused: 0,
        values: Default::default(),
        counts_vectors: false,
        tail: false,
        aligned: false,
        doubles: Default::default(),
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
        results_of(&image(), &[block], slot, &|target| target == IMPORT)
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
fn each_result_a_statement_uses_is_found() {
    use vlk_ir::ir::Operation;
    let slot = Convention::Aapcs64.float_arguments()[0];
    let kept = slot + 16;
    let args = vec![Expr::reg(kept, 64), Expr::reg(slot, 64)];
    let sum = Expr::apply(Operation::FloatAdd(Precision::Double), args);
    let block = Block {
        start: 0x1000,
        stmts: vec![
            call(IMPORT),
            assign(kept, Expr::reg(slot, 64)),
            call(OTHER),
            assign(slot, sum),
            ret(),
        ],
    };
    assert_eq!(
        results_of(&image(), &[block], slot, &|_| true),
        [(IMPORT, Precision::Double), (OTHER, Precision::Double)]
    );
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

/// What an import may have left in `r1` on one way to a call of a function that calls it too is
/// read of its callers before their registers are paired, which takes what is asked here.
#[test]
fn a_second_result_on_one_way_to_a_call_is_told_without_the_imports() {
    let words = [
        // push {r4, lr}; cmp r0, #0; beq 16; bl 52; bl 28; add r0, r0, #1; pop {r4, pc}
        0xe92d_4010_u32,
        0xe350_0000,
        0x0a00_0000,
        0xeb00_0008,
        0xeb00_0001,
        0xe280_0001,
        0xe8bd_8010,
        // push {r4, lr}; add r0, r1, r0; mov r4, r1; bl 52; add r0, r0, r4; pop {r4, pc}
        0xe92d_4010,
        0xe081_0000,
        0xe1a0_4001,
        0xeb00_0001,
        0xe080_0004,
        0xe8bd_8010,
        // bx lr
        0xe12f_ff1e,
    ];
    let code: Vec<u8> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
    let mut image = vlk_loader::loader::Image::from_code(vlk_base::target::Isa::Arm32, 0, code);
    for (addr, size, name) in [(0, 28, None), (28, 24, None), (52, 4, Some("make"))] {
        let function = vlk_loader::loader::Function {
            addr,
            size: Some(size),
            size_estimated: false,
            name: name.map(str::to_owned),
            aliases: Vec::new(),
            library: None,
            sources: name
                .map(|_| vlk_loader::loader::NameSource::Plt)
                .into_iter()
                .collect(),
        };
        image.functions.insert(addr, function);
    }
    let program = vlk_program::program::Program::new(image);
    let shown = crate::analysis::summary::summary(&program, 52);
    let arguments = shown.arguments.expect("the calls show arguments");
    assert_eq!(arguments.values.len(), 1);
}

#[test]
fn a_float_write_that_clears_the_rest_of_its_register_shows_an_argument() {
    // ldr d0, [x19]
    let slot = Convention::Aapcs64.float_arguments()[0];
    let part = |index, value| Stmt {
        at: Some(0x4000),
        kind: StmtKind::Assign {
            dest: RegRef::new(index, 64),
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
fn what_moves_an_object_through_a_vector_register_is_no_float() {
    // ldr q0, [x19]; str q0, [sp, #8]
    let slot = Convention::Aapcs64.float_arguments()[0];
    let vector = |high: Expr| {
        let part = |index, value| Stmt {
            at: Some(0x4000),
            kind: StmtKind::Assign {
                dest: RegRef::new(index, 64),
                value,
            },
        };
        let keep = |offset, register| {
            let addr = Expr::bin(BinOp::Add, Expr::reg(SP, 64), Expr::number(offset));
            Stmt::store(addr, Expr::reg(register, 64), 8)
        };
        sites(vec![vec![
            part(slot, load(19)),
            part(slot + 1, high),
            keep(8, slot),
            keep(16, slot + 1),
            call(IMPORT),
            ret(),
        ]])
    };
    let moved = vector(load(20));
    assert_eq!(moved[0].floats[0], Register::Lost);
    let taken = arguments_further(&[Site {
        integers: vec![Register::Set, Register::Held],
        ..moved[0].clone()
    }]);
    assert!(!taken);
    // So is one with a value the code uses elsewhere.
    assert!(!arguments_further(&[site(
        [
            Register::Set,
            Register::Held,
            Register::Held,
            Register::Held
        ],
        [Register::Held; 3],
    )]));
    // The rest of a register that holds a float is clear, or what it was.
    for high in [Expr::number(0), Expr::reg(slot + 3, 64)] {
        assert_eq!(vector(high)[0].floats[0], Register::Kept);
    }
}

/// Whether the calls at `sites` leave open that the import takes floats.
fn arguments_further(sites: &[Site]) -> bool {
    let further = arguments(sites, Convention::Aapcs64).further;
    further.is_some_and(|further| further.floats)
}

#[test]
fn a_call_whose_integer_result_is_read_leaves_no_float() {
    let slot = Convention::Aapcs64.float_arguments()[0];
    let state = |between: Vec<Stmt>| {
        let mut stmts = vec![call(OTHER)];
        stmts.extend(between);
        stmts.extend([call(IMPORT), ret()]);
        sites(vec![stmts])[0].floats[0]
    };
    let keep = |register| Stmt::store(Expr::reg(SP, 64), Expr::reg(register, 64), 8);
    assert_eq!(state(vec![]), Register::Given);
    assert_eq!(state(vec![keep(19)]), Register::Given);
    assert_eq!(state(vec![keep(0)]), Register::Lost);
    // What is read is no result once it is written again.
    let written = assign(0, Expr::number(1));
    assert_eq!(state(vec![written, keep(0)]), Register::Given);
    assert_eq!(state(vec![assign(slot, load(19)), keep(0)]), Register::Set);
}

#[test]
fn a_float_that_another_call_may_have_returned_is_open() {
    use Register::{Entered, Given, Held, Lost, Set};
    let open = |sites: &[Site], convention: Convention| {
        let own = arguments(sites, convention);
        super::float_given(&sites[0], sites, Some(&own), convention).is_some_and(|call| call.float)
    };
    let given = site([Set, Held, Held, Held], [Given, Held, Held]);
    for convention in [Convention::SysV, Convention::Lp64, Convention::Aapcs64] {
        assert!(
            open(std::slice::from_ref(&given), convention),
            "{convention:?}"
        );
        // Another call with nothing there shows that the import takes none.
        let none = site([Set, Held, Held, Held], [Lost, Held, Held]);
        assert!(!open(&[given.clone(), none], convention));
        let entered = site([Set, Held, Held, Held], [Entered, Held, Held]);
        assert!(!open(&[entered], convention));
    }
    // An integer is in the place of the first float.
    assert!(!open(&[given], Convention::Win64));
}

#[test]
fn a_float_beside_an_integer_result_is_kept_where_a_structure_returns_both() {
    use super::Source::{Entered, Given, Lost, Write};
    use super::given::Floats;
    use vlk_program::program::FloatLeft as Left;
    let blocks = [Block {
        start: 0,
        stmts: vec![call(OTHER)],
    }];
    let result = Given(Some((0, 0)));
    let settled = |before, read: bool, convention, left| {
        let mut floats = Floats::default();
        floats.before.insert((0, 0), [before].into());
        floats.integer_read.extend(read.then_some((0, 0)));
        floats.settled(&[result], &blocks, convention, &|_| left, &|_, _| false)
    };
    // Without such structures an integer that is read is the whole result.
    assert!(settled(Entered, true, Convention::Aapcs64, Left::Float) == [Lost]);
    assert!(settled(Entered, false, Convention::Aapcs64, Left::Float) == [result]);
    for convention in [Convention::SysV, Convention::Lp64, Convention::Ilp32] {
        assert!(settled(Entered, true, convention, Left::Float) == [result]);
        assert!(settled(Entered, true, convention, Left::Nothing) == [Lost]);
        // What the callee leaves alone is what was there, or a member it was passed.
        assert!(settled(Entered, true, convention, Left::Unchanged) == [Entered]);
        assert!(settled(Write(0, 0), true, convention, Left::Unchanged) == [result]);
        // Of a callee nothing tells of, an integer that is read is the whole result.
        assert!(settled(Entered, true, convention, Left::Open) == [Lost]);
        assert!(settled(Entered, false, convention, Left::Open) == [result]);
    }
    // One the next call is handed may be a member of a structure, as the float then is.
    let handed = |passed| {
        let mut floats = Floats::default();
        floats.before.insert((0, 0), [Entered].into());
        floats.moved.insert((0, 0), vec![((0, 1), 7)]);
        let open = |_: &Stmt| Left::Open;
        let passes = |write, register| passed && (write, register) == ((0, 1), 7);
        floats.settled(&[result], &blocks, Convention::SysV, &open, &passes)
    };
    assert!(handed(true) == [result]);
    assert!(handed(false) == [Lost]);
}

#[test]
fn the_address_of_a_local_after_a_register_with_nothing_is_no_sure_argument() {
    use Register::{Held, Lost, Set, Shared};
    let surplus = |integers| super::surplus(&site(integers, [Held; 3]), Convention::SysV);
    // read_list(count, list), after the list was copied through rdx by its address in rcx.
    assert_eq!(surplus([Set, Set, Held, Shared]), Some((2, 4)));
    assert_eq!(surplus([Set, Set, Lost, Shared]), Some((2, 4)));
    assert_eq!(surplus([Set, Set, Shared, Held]), None);
    assert_eq!(surplus([Set, Set, Held, Set]), None);
}

#[test]
fn floats_that_fill_the_places_of_integers_leave_none() {
    use Register::{Held, Set};
    let fills = |floats: [Register; 3], integers, further, convention| {
        let shown = arguments(&[site(integers, floats)], convention);
        super::fills_places(&shown, further, convention)
    };
    // plot(1.0, x), and with an integer after a single double.
    assert!(fills([Set, Set, Held], [Held; 4], 0, Convention::O32));
    assert!(!fills([Set, Held, Held], [Held; 4], 0, Convention::O32));
    assert!(!fills([Set, Held, Held], [Held; 4], 1, Convention::O32));
    assert!(fills([Set, Held, Held], [Held; 4], 2, Convention::O32));
    // Registers of their own leave those for integers free.
    assert!(!fills([Set; 3], [Held; 4], 4, Convention::SysV));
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
    let slot = || Expr::load(Expr::number(IMPORT), 8);
    let jump = Stmt::from(Call {
        target: Some(IMPORT),
        through: Some(slot()),
        ..Call::new(CallKind::Tail, Convention::Aapcs64)
    });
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
        further: false,
        unused: 0,
        values: Default::default(),
        counts_vectors: false,
        tail: false,
        aligned: false,
        doubles: Default::default(),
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
                float: false,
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
        reads.into_keys().collect::<FxHashSet<RegisterIndex>>()
    };
    assert!(read(low(Expr::reg(3, 64))).is_empty());
    assert!(read(low(Expr::reg(2, 64))).contains(&2));
}

#[test]
fn a_call_through_a_parameter_reads_it_and_no_argument() {
    // blr x2
    let mut through = call(OTHER);
    let StmtKind::Call(call) = &mut through.kind else {
        unreachable!()
    };
    call.target = None;
    call.through = Some(Expr::reg(2, 64));
    call.args = Some(vec![Expr::reg(0, 64)]);
    let blocks = [Block {
        start: 0,
        stmts: vec![through, ret()],
    }];
    let reads = entry_reads(&image(), &blocks, Convention::Aapcs64);
    assert_eq!(reads.into_keys().collect::<Vec<_>>(), [2]);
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
    let store = |value: RegisterIndex| Stmt::store(Expr::reg(19, 64), Expr::reg(value, 64), 8);
    // mov x8, sp; bl make
    let sets = || vec![vec![assign(8, Expr::reg(SP, 64)), call(IMPORT), ret()]];
    // ldr x8, [x19, #8]; str x8, [x19]; bl make
    let scratch = || vec![vec![assign(8, load(19)), store(8), call(IMPORT), ret()]];
    // mov x8, x20; str x8, [x19]; bl make
    let copied = || {
        vec![vec![
            assign(8, Expr::reg(20, 64)),
            store(8),
            call(IMPORT),
            ret(),
        ]]
    };
    // b make
    let handed = || vec![vec![call_as(CallKind::Tail, IMPORT)]];
    // bl other; bl make
    let lost = || vec![vec![call(OTHER), call(IMPORT), ret()]];
    assert!(shown(vec![sets()]));
    assert!(shown(vec![sets(), handed()]));
    assert!(!shown(vec![handed()]));
    assert!(!shown(vec![sets(), scratch()]));
    assert!(shown(vec![sets(), copied()]));
    assert!(!shown(vec![copied()]));
    assert!(!shown(vec![sets(), lost()]));

    let open = |functions: Vec<Vec<Vec<Stmt>>>| {
        let sites: Vec<Site> = functions.into_iter().flat_map(sites).collect();
        !returns_in_memory(sites.iter()) && may_return_in_memory(sites.iter())
    };
    let slot = |value: RegisterIndex| Stmt::store(Expr::reg(SP, 64), Expr::reg(value, 64), 8);
    // add x8, sp, #16; str x8, [sp]; bl make
    let kept = || {
        let local = Expr::bin(BinOp::Add, Expr::reg(SP, 64), Expr::number(16));
        vec![vec![assign(8, local), slot(8), call(IMPORT), ret()]]
    };
    // mov x8, sp; str x8, [x19]; bl make
    let stored = || {
        vec![vec![
            assign(8, Expr::reg(SP, 64)),
            store(8),
            call(IMPORT),
            ret(),
        ]]
    };
    assert!(open(vec![kept()]));
    assert!(open(vec![sets(), scratch()]));
    assert!(!open(vec![kept(), lost()]));
    assert!(!open(vec![stored()]));
    assert!(!open(vec![handed()]));
    assert!(shown(vec![sets(), kept()]));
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
    let declared = Some(vec!["uint32_t".to_owned(), "float".to_owned()]);
    assert_eq!(types(FloatAbi::Single), declared);
    assert_eq!(types(FloatAbi::Double), declared);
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
    let read = |first: RegisterIndex| {
        let store = |register: RegisterIndex, at: i64| {
            let to = Expr::bin(BinOp::Add, Expr::reg(SP, 64), Expr::number(at as u64));
            Stmt::store(to, Expr::reg(register, 64), 8)
        };
        let mut stmts: Vec<Stmt> = (first..8)
            .map(|register| store(register, -0x40 + 8 * i64::from(register)))
            .collect();
        stmts.extend((32..48).map(|half| store(half, -0xc0 + 8 * i64::from(half - 32))));
        stmts.push(Stmt::ret(Expr::reg(0, 64)));
        let blocks = [Block { start: 0, stmts }];
        super::read_on_entry(&image(), &blocks, Convention::Aapcs64, None)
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
    use Register::{Entered, Held, Kept, Lost, Set};
    let open = |site: &Site, sites: &[Site], convention: Convention| {
        let floats = convention.float_arguments();
        let shown = arguments(sites, convention);
        let own = super::passed(site, &shown, convention, floats);
        super::untouched(site, sites, &own, convention).map(|call| (call.known, call.handed))
    };
    let call = site([Set, Entered, Entered, Entered], [Entered; 3]);
    let kept = site([Set, Kept, Entered, Entered], [Entered; 3]);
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
        let alone = std::slice::from_ref(&kept);
        let second = convention.arguments()[1];
        assert_eq!(open(&kept, alone, convention), Some((1, vec![second])));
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

#[test]
fn a_double_moved_to_two_registers_leaves_out_the_one_before() {
    use Register::{Entered, Handed, Lost, Set};
    use vlk_base::target::Isa;
    const D16: RegisterIndex = 80;
    let half = |high: bool| {
        let whole = Expr::reg(D16, 64);
        if high {
            Expr::bin(BinOp::Shr, whole, Expr::number(32))
        } else {
            Expr::bin(BinOp::And, whole, Expr::number(0xffff_ffff))
        }
    };
    let image = vlk_loader::loader::Image::from_code(Isa::Arm32, 0, Vec::new());
    let doubles = |stmts: &[Stmt]| {
        super::pairs::Doubles::of(&image, stmts, stmts.len(), Convention::Aapcs32, &|_| None)
    };
    let moved = doubles(&[assign(2, half(false)), assign(3, half(true))]);
    assert_eq!((moved.moved, moved.constant), (0b100, 0));
    // The words of two values, and those in the wrong order.
    let other = [
        assign(2, half(false)),
        assign(D16, load(SP)),
        assign(3, half(true)),
    ];
    assert_eq!(doubles(&other).moved, 0);
    assert_eq!(
        doubles(&[assign(2, half(true)), assign(3, half(false))]).moved,
        0
    );
    let number = doubles(&[
        assign(2, Expr::number(0)),
        assign(3, Expr::number(0x4004_0000)),
    ]);
    assert_eq!((number.moved, number.constant), (0, 0b100));
    // No double is as small as two small integers make one.
    let integers = doubles(&[assign(2, Expr::number(7)), assign(3, Expr::number(9))]);
    assert_eq!(integers.constant, 0);

    let paired = |second: Register, doubles| {
        let call = Site {
            doubles,
            ..site([Set, second, Set, Set], [Entered; 3])
        };
        let (paired, open) = super::pairs::paired(&call, Convention::Aapcs32, true);
        (paired.skipped, paired.doubles, open)
    };
    for doubles in [moved, number] {
        assert_eq!(paired(Lost, doubles), (0b10, 0b100, 0));
        // It may be a parameter no code reads.
        assert_eq!(paired(Entered, doubles), (0b10, 0b100, 0b10));
    }
    // It is one, which the function may have another use for.
    assert_eq!(paired(Handed, moved), (0, 0b100, 0b10));
    let handed = Site {
        doubles: moved,
        unused: 0b10,
        ..site([Set, Handed, Set, Set], [Entered; 3])
    };
    let (_, open) = super::pairs::paired(&handed, Convention::Aapcs32, true);
    assert_eq!(open, 0);
    // Two integers after an integer are as likely.
    assert_eq!(paired(Set, number), (0, 0, 0));
    assert_eq!(paired(Entered, integers), (0, 0, 0b10));
    // So are two copies of what the function was entered with, and another call that hands on
    // the registers as they are passes no more than that shows.
    assert_eq!(paired(Handed, Default::default()), (0, 0, 0b10));
    let as_entered = site([Set, Handed, Handed, Handed], [Entered; 3]);
    assert!(super::pairs::may_leave_out(&as_entered, 4, 0b10));
    assert!(!super::pairs::may_leave_out(&as_entered, 2, 0b10));
    assert!(!super::pairs::may_leave_out(&as_entered, 4, 0));
}

#[test]
fn a_double_stored_to_the_frame_is_loaded_to_two_registers() {
    use vlk_base::target::Isa;
    let image = vlk_loader::loader::Image::from_code(Isa::RiscV32, 0, Vec::new());
    let arguments = Convention::Ilp32.arguments();
    let float = Convention::Ilp32.float_arguments()[0];
    let sp = Expr::reg(vlk_arch::arch::stack_pointer(Isa::RiscV32), 64);
    let slot = |offset| Expr::bin(BinOp::Add, sp.clone(), Expr::number(offset));
    let word = |offset| Expr::load(slot(offset), 4);
    let call = |between: Option<Stmt>| {
        let mut stmts = vec![
            Stmt::store(slot(8), Expr::reg(float, 64), 8),
            assign(arguments[2], word(8)),
            assign(arguments[3], word(12)),
        ];
        if let Some(stmt) = between {
            stmts.insert(1, stmt);
        }
        super::pairs::Doubles::of(&image, &stmts, stmts.len(), Convention::Ilp32, &|_| None).moved
    };
    assert_eq!(call(None), 0b100);
    let beside = Stmt::store(slot(16), Expr::number(1), 4);
    assert_eq!(call(Some(beside)), 0b100);
    let over = Stmt::store(slot(12), Expr::number(1), 4);
    assert_eq!(call(Some(over)), 0);
    let anywhere = Stmt::store(Expr::reg(arguments[0], 64), Expr::number(1), 4);
    assert_eq!(call(Some(anywhere)), 0);
}

/// A run-time function returns a double in two integer registers where no float register passes
/// one.
#[test]
fn a_double_returned_in_two_registers_is_copied_to_two() {
    use vlk_base::target::{FloatAbi, Isa};
    for (isa, convention, big) in [
        (Isa::Arm32, Convention::Aapcs32, false),
        (Isa::Arm32, Convention::Aapcs32, true),
        (Isa::Mips32, Convention::O32, false),
        (Isa::Mips32, Convention::O32, true),
        (Isa::PowerPc, Convention::PowerPc, true),
        (Isa::RiscV32, Convention::Ilp32, false),
    ] {
        let mut image = vlk_loader::loader::Image::from_code(isa, 0, Vec::new());
        image.set_byte_order(if big {
            object::Endianness::Big
        } else {
            object::Endianness::Little
        });
        image.float_abi = FloatAbi::Soft;
        let mut name = |addr: u64, name: &str| {
            let function = vlk_loader::loader::Function {
                addr,
                size: None,
                size_estimated: false,
                name: Some(name.into()),
                aliases: Vec::new(),
                library: None,
                sources: Vec::new(),
            };
            image.functions.insert(addr, function);
        };
        name(0x100, "__adddf3");
        name(0x200, "__muldi3");
        let registers = convention.arguments();
        let (low, high) = crate::conventions::words::result_registers(&image);
        let [first, second] = if big { [high, low] } else { [low, high] };
        let copy = |to: RegisterIndex, from: RegisterIndex| assign(to, Expr::reg(from, 32));
        let sp = Expr::reg(vlk_arch::arch::stack_pointer(isa), 32);
        let slot = |offset| Expr::bin(BinOp::Add, sp.clone(), Expr::number(offset));
        let load = |offset| Expr::load(slot(offset), 4);
        let doubles = |helper: u64, after: &[Stmt]| {
            let call = Stmt::from(Call::to(helper, convention));
            let stmts = [&[call], after].concat();
            let doubles =
                super::pairs::Doubles::of(&image, &stmts, stmts.len(), convention, &|_| None);
            (doubles.moved, doubles.left)
        };
        let (third, fourth) = (registers[2], registers[3]);
        let zero = assign(registers[0], Expr::number(0));
        let copied = [copy(third, first), zero.clone(), copy(fourth, second)];
        let left = (4..registers.len()).fold(0b10, |left, word| left | 1 << word);
        assert_eq!(doubles(0x100, &copied), (0b100, left), "{isa:?} {big}");
        let spilled = [
            Stmt::store(slot(8), Expr::reg(second, 32), 4),
            Stmt::store(slot(16), Expr::reg(first, 32), 4),
            zero.clone(),
            assign(third, load(16)),
            assign(fourth, load(8)),
        ];
        assert_eq!(doubles(0x100, &spilled).0, 0b100, "{isa:?} {big}");
        // An integer of two words, the words in the wrong order, and one of them.
        assert_eq!(doubles(0x200, &copied).0 & 0b100, 0, "{isa:?} {big}");
        let turned = [copy(fourth, first), copy(third, second), zero.clone()];
        assert_eq!(doubles(0x100, &turned).0 & 0b100, 0, "{isa:?} {big}");
        let one = [copy(third, first), copy(fourth, first), zero];
        assert_eq!(doubles(0x100, &one).0 & 0b100, 0, "{isa:?} {big}");
    }
}

/// What a call leaves on every path in the register before an aligned value of two words
/// contradicts no other call.
#[test]
fn a_changed_register_before_two_words_is_no_contradiction() {
    use Register::{Entered, Given, Lost, Set};
    let count = |site: &Site| super::count([site.integers.as_slice()].into_iter());
    let mut call = site([Set, Lost, Set, Set], [Entered; 3]);
    // Another path sets it.
    call.doubles.pass_over(&mut call.integers, 0b10);
    assert_eq!((call.integers[1], count(&call)), (Lost, None));
    for (moved, integers, doubles) in [(0b100, 0, 0b100), (0, 0b100, 0)] {
        let mut call = site([Set, Lost, Set, Set], [Entered; 3]);
        call.doubles.moved = moved;
        call.doubles.pass_over(&mut call.integers, 0);
        assert_eq!((call.integers[1], count(&call)), (Given, Some(4)));
        let (paired, open) = super::pairs::paired(&call, Convention::Aapcs32, true);
        assert_eq!((paired.skipped, open), (0b10, 0));
        assert_eq!((paired.integers, paired.doubles), (integers, doubles));
    }
    let mut odd = site([Set, Set, Lost, Set], [Entered; 3]);
    odd.doubles.pass_over(&mut odd.integers, 0);
    assert_eq!((odd.integers[2], count(&odd)), (Lost, None));
}

#[test]
fn a_register_that_copies_the_float_of_its_position_passes_the_float() {
    use Register::{Entered, Held, Lost, Set};
    let passed = |convention: Convention, copied: RegisterIndex| {
        let integers = convention.arguments();
        let floats = convention.float_arguments();
        let stmts = [assign(integers[1], Expr::reg(copied, 64))];
        let mut words = [Set, Set, Lost, Lost];
        let mut held = [Held; 4];
        super::name_copied_floats(&stmts, 1, convention, &mut words, &mut held);
        let float = held.iter().position(|state| *state == Set);
        assert_eq!(words[1], if float.is_some() { Held } else { Set });
        float.map(|at| floats[at])
    };
    let win64 = Convention::Win64.float_arguments();
    assert_eq!(passed(Convention::Win64, win64[1]), Some(win64[1]));
    // The bits of another float are an integer.
    assert_eq!(passed(Convention::Win64, win64[0]), None);
    // This ABI takes the floating-point registers in order.
    let elfv2 = Convention::Elfv2.float_arguments();
    assert_eq!(passed(Convention::Elfv2, elfv2[0]), Some(elfv2[0]));
    assert_eq!(passed(Convention::Elfv2, elfv2[1]), None);
    // So the parameter left before the copy is an argument.
    let copy = [assign(
        Convention::Elfv2.arguments()[1],
        Expr::reg(elfv2[0], 64),
    )];
    let mut words = [Entered, Set, Entered, Lost];
    super::name_copied_floats(&copy, 1, Convention::Elfv2, &mut words, &mut [Held; 4]);
    assert_eq!(words, [Set, Held, Entered, Lost]);
}

/// A call that also stores an argument to the frame passes what every call does.
#[test]
fn an_argument_kept_in_the_frame_is_passed_where_the_calls_show_it() {
    use Register::{Entered, Kept, Set};
    let sites = [
        site([Set, Kept, Entered, Entered], [Entered; 3]),
        site([Set, Set, Entered, Entered], [Entered; 3]),
    ];
    let convention = Convention::O32;
    let shown = arguments(&sites, convention);
    assert_eq!(shown.values.len(), 2);
    let own = super::passed(&sites[0], &shown, convention, convention.float_arguments());
    assert_eq!(own.values, shown.values);
}

/// A call may have more arguments than there are bits for the registers.
#[test]
fn an_argument_past_the_registers_is_part_of_no_double() {
    let paired = vlk_program::program::Paired {
        doubles: 0b100,
        integers: 0,
        skipped: 0b10,
    };
    assert_eq!((paired.skips(1), paired.starts(2)), (true, true));
    assert!(
        ![17, 18, 33, 34]
            .iter()
            .any(|at| paired.skips(*at) || paired.starts(*at))
    );
}

/// A format tells which registers its conversions take, where those are the ones a call sets.
#[test]
fn a_format_tells_the_values_of_two_words() {
    use Register::{Handed, Set};
    use vlk_base::target::Isa;
    let told = |format: &str, states: [Register; 4]| {
        let bytes = [format.as_bytes(), &[0]].concat();
        let image = vlk_loader::loader::Image::from_code(Isa::Arm32, 0x1000, bytes);
        let stmts = [assign(0, Expr::number(0x1000))];
        let doubles = super::pairs::Doubles::of(&image, &stmts, 1, Convention::Aapcs32, &|_| None);
        let call = Site {
            doubles,
            ..site(states, [Register::Entered; 3])
        };
        let told = super::pairs::told(&call)?;
        assert_eq!(
            super::pairs::paired(&call, Convention::Aapcs32, true),
            (told, 0)
        );
        Some((told.skipped, told.doubles, told.integers))
    };
    let passed = [Set, Handed, Set, Set];
    assert_eq!(told("%f", passed), Some((0b10, 0b100, 0)));
    assert_eq!(told("%lld", passed), Some((0b10, 0, 0b100)));
    assert_eq!(told("%d %f", [Set; 4]), Some((0, 0b100, 0)));
    // The call sets the register the format leaves out, or fewer than it takes.
    assert_eq!(told("%f", [Set; 4]), None);
    assert_eq!(told("%f", [Set, Set, Handed, Handed]), None);
    assert_eq!(told("%d %d %d", [Set; 4]), None);
    assert_eq!(told("none", passed), None);
}

/// What the first of `functions`, each with one call, passes where all call one import.
fn passed(functions: Vec<Vec<Vec<Stmt>>>) -> (usize, bool) {
    let sites: Vec<Site> = functions.into_iter().flat_map(sites).collect();
    let count = super::counts::count(&sites[0], super::counts::shown(&sites), true);
    (count.known, count.open)
}

#[test]
fn an_argument_tested_before_the_call_is_passed() {
    let elsewhere = vec![vec![
        assign(0, load(19)),
        assign(1, load(20)),
        call(IMPORT),
        ret(),
    ]];
    // ldr x1, [x20]; cbz x1; mov x0, #1; bl f
    let tests = vec![
        vec![assign(1, load(20)), branch(1, 2)],
        vec![assign(0, Expr::number(1)), call(IMPORT), ret()],
        vec![ret()],
    ];
    assert_eq!(passed(vec![tests.clone(), elsewhere]), (2, false));
    // Nothing else shows the second, but the code wrote it.
    assert_eq!(passed(vec![tests]), (1, true));
    // The first is there where the code wrote it, and the next is as the function was entered.
    let first = vec![
        vec![assign(0, load(20)), branch(0, 2)],
        vec![call(IMPORT), ret()],
        vec![assign(0, Expr::number(1)), ret()],
    ];
    assert_eq!(passed(vec![first]), (1, false));
}

#[test]
fn what_the_code_uses_otherwise_shows_no_argument() {
    // ldr x0, [x20]; cbz x0, the call: it would pass zero.
    let zero = vec![
        vec![assign(0, load(20)), branch(0, 2)],
        vec![assign(0, Expr::number(1)), ret()],
        vec![call(IMPORT), ret()],
    ];
    assert_eq!(passed(vec![zero]), (0, false));
    // mov x0, #0; cbz x9; the call, and on the other path that zero is returned.
    let result = vec![
        vec![assign(0, Expr::number(0)), branch(9, 2)],
        vec![call(IMPORT), ret()],
        vec![ret()],
    ];
    assert_eq!(passed(vec![result]), (0, false));
    // The second is only where the first comes from.
    let through = vec![vec![
        assign(1, load(20)),
        assign(0, load(1)),
        call(IMPORT),
        ret(),
    ]];
    assert_eq!(passed(vec![through]), (1, false));
}

#[test]
fn a_path_that_never_reaches_the_call_hides_no_argument() {
    let sets = |value| {
        vec![vec![
            assign(0, load(value)),
            assign(1, load(20)),
            call(IMPORT),
            ret(),
        ]]
    };
    // Code after a call that never returns falls into the block of the call.
    let falls = vec![vec![call(OTHER), assign(0, load(19)), call(IMPORT), ret()]];
    assert_eq!(passed(vec![sets(19), falls.clone()]), (2, false));
    assert_eq!(passed(vec![falls, sets(19)]), (1, true));
}

#[test]
fn a_loop_goes_back_to_a_block_that_is_a_call() {
    // mov x0, #1; b: bl make; mov x0, #0; cbz x9, b; ret
    let blocks = vec![
        vec![assign(0, Expr::number(1))],
        vec![call(IMPORT), assign(0, Expr::number(0)), branch(9, 0x1100)],
        vec![ret()],
    ];
    assert!(!sites_to(blocks, &[IMPORT, 0x1100]).is_empty());
}
