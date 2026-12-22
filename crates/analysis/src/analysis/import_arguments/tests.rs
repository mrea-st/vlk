use super::{Register, Site, count, sites_of};
use vlk_ir::ir::{BinOp, Block, Cond, Expr, RegRef, Stmt};
use vlk_types::types::{CallKind, Convention};

const IMPORT: u64 = 0x9000;
const OTHER: u64 = 0x8000;
const SP: u16 = 31;

fn at(position: u64) -> Option<u64> {
    Some(0x1000 + 4 * position)
}

fn assign(index: u16, value: Expr) -> Stmt {
    Stmt::Assign {
        at: None,
        dest: RegRef { index, width: 64 },
        value,
    }
}

fn load(base: u16) -> Expr {
    Expr::Load {
        addr: Box::new(Expr::bin(BinOp::Add, Expr::reg(base, 64), Expr::Const(8))),
        width: 8,
        signed: false,
    }
}

fn call_as(kind: CallKind, target: u64) -> Stmt {
    Stmt::Call {
        at: None,
        kind,
        target: Some(target),
        through: None,
        convention: Convention::Aapcs64,
        args: None,
        floats_named: false,
        outputs: vlk_ir::ir::fallback_call_outputs(
            Convention::Aapcs64,
            vlk_base::target::Isa::AArch64,
            None,
        ),
        clobbers: None,
        via: None,
        pushed_args: 0,
        stack_depth: 0,
        argument_bytes: None,
    }
}

fn call(target: u64) -> Stmt {
    call_as(CallKind::Invoke, target)
}

fn ret() -> Stmt {
    Stmt::Ret {
        at: None,
        value: Expr::reg(0, 64),
    }
}

/// Branches to the block `target` where `register` is zero.
fn branch(register: u16, target: u64) -> Stmt {
    Stmt::Brif {
        at: None,
        cond: Cond::Eq,
        lhs: Expr::reg(register, 64),
        rhs: Expr::Const(0),
        target: 0x1000 + 0x100 * target,
    }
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
                    Stmt::Assign { at: origin, .. } | Stmt::Store { at: origin, .. }
                        if origin.is_none() =>
                    {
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
        &blocks,
        Convention::Aapcs64,
        &std::iter::once(IMPORT).collect(),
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
            vec![assign(0, Expr::Const(1)), ret()],
        ])[0],
        Register::Held
    );
    // mov w0, #0; cbz x9; bl __error, and on the other path that 0 is
    // returned.
    assert_eq!(
        integers(vec![
            vec![assign(0, Expr::Const(0)), branch(9, 2)],
            vec![call(IMPORT), assign(0, Expr::Const(1)), ret()],
            vec![ret()],
        ])[0],
        Register::Held
    );
    // Overwritten on the other path, it is there for the call.
    assert_eq!(
        integers(vec![
            vec![assign(0, Expr::Const(0)), branch(9, 2)],
            vec![call(IMPORT), ret()],
            vec![assign(0, Expr::Const(1)), ret()],
        ])[0],
        Register::Set
    );
}

#[test]
fn a_write_an_instruction_makes_beside_another_shows_no_argument() {
    // ldr x0, [x1], #8
    let beside = |index, value| Stmt::Assign {
        at: Some(0x4000),
        dest: RegRef { index, width: 64 },
        value,
    };
    let step = Expr::bin(BinOp::Add, Expr::reg(1, 64), Expr::Const(8));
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
        assign(0, Expr::Const(1)),
        assign(1, Expr::Const(2)),
        call(IMPORT),
        ret(),
    ]];
    let one = vec![vec![
        call(OTHER),
        assign(0, Expr::Const(1)),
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
        assign(2, Expr::Const(1)),
        call(IMPORT),
        ret(),
    ]];
    assert_eq!(counted(vec![gap.clone()]), None);
    let three = vec![vec![
        assign(0, Expr::Const(1)),
        assign(1, Expr::Const(1)),
        assign(2, Expr::Const(1)),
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
    assert_eq!(left(Expr::Const(0)), Register::Held);
    assert_eq!(left(Expr::Const(5)), Register::Set);
    assert_eq!(left(load(19)), Register::Set);
}

#[test]
fn code_nothing_reaches_shows_nothing() {
    let unreached = vec![
        vec![ret()],
        vec![assign(0, Expr::Const(5)), call(IMPORT), ret()],
    ];
    assert!(sites(unreached).is_empty());
    // Past an instruction not decoded, no register is known.
    let unknown = Stmt::Unsupported {
        at: at(100),
        text: String::new(),
        writes: None,
    };
    assert_eq!(
        integers(vec![vec![
            assign(0, Expr::Const(5)),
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
        assign(0, Expr::Const(1)),
        assign(floats[0], Expr::Const(1)),
        assign(floats[1], Expr::Const(1)),
        call(IMPORT),
        ret(),
    ]]);
    let integers = count(sites.iter().map(|site| site.integers.as_slice()));
    let floats = count(sites.iter().map(|site| site.floats.as_slice()));
    assert_eq!((integers, floats), (Some(1), Some(2)));
}
