use super::super::set_up_arguments;
use super::*;
use vlk_base::target::Isa;
use vlk_ir::ir::RegRef;
use vlk_types::types::CallKind;

const ISA: Isa = Isa::Arm32;

fn at(offset: i64) -> Expr {
    Expr::bin(
        BinOp::Add,
        Expr::reg(vlk_arch::arch::stack_pointer(ISA), 64),
        Expr::Const(offset as u64),
    )
}

fn store(offset: i64, value: Expr) -> Stmt {
    Stmt::Store {
        addr: at(offset),
        value,
        width: 4,
        at: None,
    }
}

fn set(index: u16, value: Expr) -> Stmt {
    Stmt::Assign {
        dest: RegRef { index, width: 64 },
        value,
        at: None,
    }
}

/// The arguments the first call gets after `before`, with `after` past it.
fn passed(before: Vec<Stmt>, after: Vec<Stmt>) -> Vec<Expr> {
    let image = vlk_loader::loader::Image::from_code(ISA, 0, Vec::new());
    let mut call = crate::lift::call(
        CallKind::Invoke,
        &image,
        &|_| Default::default(),
        Some(0x1000),
        0,
    );
    if let Stmt::Call { args, .. } = &mut call {
        *args = None;
    }
    let mut stmts = before;
    stmts.push(call);
    stmts.extend(after);
    let mut ir = FunctionIr::single_block(ISA, stmts);
    ir.convention = Convention::Aapcs32;
    let lifted = super::super::consumed_writes(&mut ir, None);
    set_up_arguments(&mut ir, None, None, &lifted);
    ir.blocks[0]
        .stmts
        .iter()
        .find_map(|stmt| match stmt {
            Stmt::Call { args, .. } => Some(args.clone().unwrap_or_default()),
            _ => None,
        })
        .expect("a call")
}

fn registers(count: usize) -> Vec<Stmt> {
    Convention::Aapcs32.arguments()[..count]
        .iter()
        .map(|register| set(*register, Expr::Const(1)))
        .collect()
}

fn with(mut stmts: Vec<Stmt>, more: Vec<Stmt>) -> Vec<Stmt> {
    stmts.extend(more);
    stmts
}

#[test]
fn stored_words_follow_the_registers() {
    let word = |offset| Expr::Load {
        addr: Box::new(at(offset)),
        width: 4,
        signed: false,
    };
    let stores = |offsets: &[i64]| {
        offsets
            .iter()
            .map(|offset| store(*offset, Expr::Const(5)))
            .collect::<Vec<_>>()
    };
    let read = set(4, word(4));
    let address = set(4, at(4));
    let link = store(0, Expr::reg(14, 32));
    for (what, before, after, expected) in [
        ("two words", with(registers(4), stores(&[0, 4])), vec![], 2),
        ("a gap", with(registers(4), stores(&[0, 8])), vec![], 1),
        ("no first word", with(registers(4), stores(&[4])), vec![], 0),
        (
            "a register left",
            with(registers(3), stores(&[0])),
            vec![],
            0,
        ),
        (
            "a word read again",
            with(registers(4), stores(&[0, 4])),
            vec![read],
            1,
        ),
        (
            "a word whose address is taken",
            with(registers(4), stores(&[0, 4])),
            vec![address],
            1,
        ),
        (
            "a saved register",
            with(vec![link], registers(4)),
            vec![],
            0,
        ),
    ] {
        let count = if what == "a register left" { 3 } else { 4 };
        let args = passed(before, after);
        assert_eq!(args.len(), count + expected, "{what}");
        for (position, arg) in args[count..].iter().enumerate() {
            assert_eq!(*arg, word(4 * position as i64), "{what}");
        }
    }
}

#[test]
fn a_variable_nothing_reads_leaves_the_count_open() {
    let register = Convention::Aapcs32.arguments()[0];
    let home = store(8, Expr::reg(register, 32));
    let reload = set(
        5,
        Expr::Load {
            addr: Box::new(at(8)),
            width: 4,
            signed: false,
        },
    );
    let word = store(0, Expr::reg(5, 32));
    let before = |rest: Vec<Stmt>| with(vec![home.clone(), reload.clone()], rest);
    // Stored before any argument register is set, it may be a variable.
    let early = before(with(vec![word.clone()], registers(4)));
    assert!(passed(early, vec![]).is_empty());
    let late = before(with(registers(4), vec![word.clone()]));
    assert_eq!(passed(late, vec![]).len(), 5); // So does one stored while a value of the call waits in a register.
    let among = |at_address: u64| {
        let mut word = word.clone();
        if let Stmt::Store { at, .. } = &mut word {
            *at = Some(at_address);
        }
        let waiting = set(6, Expr::bin(BinOp::Add, Expr::reg(5, 64), Expr::Const(1)));
        let mut rest = vec![waiting, word];
        rest.push(set(register, Expr::reg(6, 64)));
        rest.extend(registers(4).into_iter().skip(1));
        before(rest)
    };
    assert_eq!(passed(among(0x10), vec![]).len(), 5);
}

#[test]
fn a_word_stored_through_a_copy_of_the_stack_pointer_is_passed() {
    let through = |offset: u64| Stmt::Store {
        addr: Expr::bin(BinOp::Add, Expr::reg(5, 64), Expr::Const(offset)),
        value: Expr::Const(7),
        width: 4,
        at: None,
    };
    let copied = vec![
        set(5, at(0)),
        through(0),
        through(4),
        set(5, Expr::Const(0)),
    ];
    assert_eq!(passed(with(registers(4), copied), vec![]).len(), 6);
    // A callee may write through one that stays in a register.
    let kept = vec![set(5, at(0)), through(0)];
    assert_eq!(passed(with(registers(4), kept), vec![]).len(), 4);
}
