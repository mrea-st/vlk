use super::super::set_up_arguments;
use super::own::Access;
use super::*;
use vlk_arch::arch::RegisterIndex;
use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, Cond, RegRef};

const ISA: Isa = Isa::Arm32;

fn at(offset: i64) -> Expr {
    Expr::bin(
        BinOp::Add,
        Expr::reg(vlk_arch::arch::stack_pointer(ISA), 64),
        Expr::number(offset as u64),
    )
}

fn store(offset: i64, value: Expr) -> Stmt {
    Stmt::store(at(offset), value, 4)
}

fn set(index: RegisterIndex, value: Expr) -> Stmt {
    Stmt::assign(RegRef::new(index, 64), value)
}

/// The arguments the first call gets after `before`, with `after` past it.
fn passed(before: Vec<Stmt>, after: Vec<Stmt>) -> Vec<Expr> {
    decided(before, after).0
}

/// Those arguments, and whether the call passes no more or fewer.
fn decided(before: Vec<Stmt>, after: Vec<Stmt>) -> (Vec<Expr>, bool) {
    let program = vlk_program::program::Program::new(vlk_loader::loader::Image::from_code(
        ISA,
        0,
        Vec::new(),
    ));
    let mut call = crate::lift::call(
        CallKind::Invoke,
        &program,
        &|_| Default::default(),
        Some(0x1000),
        0,
    );
    call.at = Some(0x20);
    if let Some(call) = call.call_mut() {
        call.args = None;
    }
    let mut stmts = before;
    stmts.push(call);
    stmts.extend(after);
    let mut ir = FunctionIr::single_block(ISA, stmts);
    ir.declaration.convention = Convention::Aapcs32;
    let lifted = super::super::consumed_writes(&mut ir, None);
    set_up_arguments(&mut ir, None, None, &lifted);
    ir.code.blocks[0]
        .stmts
        .iter()
        .find_map(|stmt| match &stmt.kind {
            StmtKind::Call(call) => {
                let Call {
                    args, undecided, ..
                } = &**call;
                Some((args.clone().unwrap_or_default(), !undecided))
            }
            _ => None,
        })
        .expect("a call")
}

fn registers(count: usize) -> Vec<Stmt> {
    Convention::Aapcs32.arguments()[..count]
        .iter()
        .map(|register| set(*register, Expr::number(1)))
        .collect()
}

fn with(mut stmts: Vec<Stmt>, more: Vec<Stmt>) -> Vec<Stmt> {
    stmts.extend(more);
    stmts
}

#[test]
fn stored_words_follow_the_registers() {
    let load = |offset, width| Expr::load(at(offset), width);
    let word = |offset| load(offset, 4);
    let stores = |offsets: &[i64]| {
        offsets
            .iter()
            .map(|offset| store(*offset, Expr::number(5)))
            .collect::<Vec<_>>()
    };
    let read = set(4, word(4));
    let address = Stmt::store(Expr::number(0x3000), at(4), 4);
    let link = store(0, Expr::reg(14, 32));
    let low = |register| {
        Expr::bin(
            BinOp::And,
            Expr::reg(register, 64),
            Expr::number(0xffff_ffff),
        )
    };
    for (what, before, after, expected) in [
        (
            "two words",
            with(registers(4), stores(&[0, 4])),
            vec![],
            vec![word(0), word(4)],
        ),
        (
            "a gap",
            with(registers(4), stores(&[0, 8])),
            vec![],
            vec![word(0)],
        ),
        (
            "a gap before an aligned value in two words",
            with(registers(4), stores(&[0, 8, 12])),
            vec![],
            vec![word(0), load(8, 8)],
        ),
        (
            "a gap before two words that are not aligned",
            with(registers(4), stores(&[0, 4, 12, 16])),
            vec![],
            vec![word(0), word(4)],
        ),
        (
            "no first word",
            with(registers(4), stores(&[4])),
            vec![],
            vec![],
        ),
        (
            "a register left",
            with(registers(3), stores(&[0])),
            vec![],
            vec![],
        ),
        (
            "a word read again",
            with(registers(4), stores(&[0, 4])),
            vec![read],
            vec![word(0)],
        ),
        (
            "a word whose address is taken",
            with(registers(4), stores(&[0, 4])),
            vec![address],
            vec![word(0)],
        ),
        (
            "a saved register",
            with(vec![link], registers(4)),
            vec![],
            vec![],
        ),
        (
            "a register stored to make room",
            with(vec![store(0, low(12))], registers(4)),
            vec![],
            vec![],
        ),
    ] {
        let count = if what == "a register left" { 3 } else { 4 };
        let args = passed(before, after);
        assert_eq!(args[count..], expected, "{what}");
    }
}

#[test]
fn a_variable_nothing_reads_leaves_the_count_open() {
    let register = Convention::Aapcs32.arguments()[0];
    let home = store(8, Expr::reg(register, 32));
    let reload = set(5, Expr::load(at(8), 4));
    let word = store(0, Expr::reg(5, 32));
    let before = |rest: Vec<Stmt>| with(vec![home.clone(), reload.clone()], rest);
    // Stored before any argument register is set, it may be a variable: the
    // call passes it and says so.
    let early = before(with(vec![word.clone()], registers(4)));
    let (args, sure) = decided(early, vec![]);
    assert_eq!((args.len(), sure), (5, false));
    let late = before(with(registers(4), vec![word.clone()]));
    assert_eq!(passed(late, vec![]).len(), 5); // So does one stored while a value of the call waits in a register.
    let among = |at_address: u64| {
        let mut word = word.clone();
        if let Stmt {
            at,
            kind: StmtKind::Store { .. },
        } = &mut word
        {
            *at = Some(at_address);
        }
        let waiting = set(6, Expr::bin(BinOp::Add, Expr::reg(5, 64), Expr::number(1)));
        let mut rest = vec![waiting, word];
        rest.push(set(register, Expr::reg(6, 64)));
        rest.extend(registers(4).into_iter().skip(1));
        before(rest)
    };
    assert_eq!(passed(among(0x10), vec![]).len(), 5);
}

#[test]
fn a_word_stored_through_a_copy_of_the_stack_pointer_is_passed() {
    let through = |offset: u64| {
        Stmt::store(
            Expr::bin(BinOp::Add, Expr::reg(5, 64), Expr::number(offset)),
            Expr::number(7),
            4,
        )
    };
    let copied = vec![
        set(5, at(0)),
        through(0),
        through(4),
        set(5, Expr::number(0)),
    ];
    assert_eq!(passed(with(registers(4), copied), vec![]).len(), 6);
    // A later call may write through one it is passed.
    let copied = vec![set(5, at(0)), through(0)];
    let next = vec![Stmt::store(Expr::number(0x3000), Expr::reg(5, 32), 4)];
    assert_eq!(passed(with(registers(4), copied), next).len(), 4);
}

#[test]
fn a_wide_argument_of_a_later_call_is_no_load_of_the_functions_own() {
    let word = |offset| Expr::load(at(offset), 4);
    let mut later = crate::lift::call(
        CallKind::Invoke,
        &vlk_program::program::Program::new(vlk_loader::loader::Image::from_code(
            ISA,
            0,
            Vec::new(),
        )),
        &|_| Default::default(),
        Some(0x2000),
        0,
    );
    let Some(Call { args, .. }) = later.call_mut() else {
        unreachable!("a call");
    };
    *args = Some(vec![crate::conventions::words::join(word(0), word(4))]);
    let double = Stmt::store(at(0), Expr::number(5), 8);
    let next = vec![store(0, Expr::number(6)), store(4, Expr::number(7)), later];
    assert_eq!(passed(with(registers(4), vec![double]), next).len(), 5);
}

#[test]
fn a_store_is_the_functions_own_where_a_load_may_see_it() {
    let place = |position| Place { block: 0, position };
    let access = |(position, offset, width, stores): &(usize, i64, u8, bool)| Access {
        at: place(*position),
        place: Address::stack(*offset),
        width: *width,
        stores: *stores,
    };
    let cfg = Cfg::normal(&[Block {
        start: 0,
        stmts: vec![Stmt::ret(Expr::number(0))],
    }]);
    let loaded = |accesses: &[(usize, i64, u8, bool)]| {
        let accesses: Vec<Access> = accesses.iter().map(access).collect();
        let mut found: Vec<usize> = super::own::loaded(&accesses, &cfg)
            .into_iter()
            .map(|place| place.position)
            .collect();
        found.sort_unstable();
        found
    };
    // Another value takes the place before the load.
    let replaced = [(0, -8, 4, true), (1, -8, 4, true), (2, -8, 4, false)];
    assert_eq!(loaded(&replaced), [1]);
    // The load comes first.
    assert!(loaded(&[(0, -8, 4, false), (1, -8, 4, true)]).is_empty());
    // One byte of it is enough, and half of it stays under a narrower store.
    let part = [(0, -8, 8, true), (1, -8, 4, true), (2, -1, 1, false)];
    assert_eq!(loaded(&part), [0]);
}

#[test]
fn doubles_past_the_registers_are_read_whole() {
    let program = vlk_program::program::Program::new(vlk_loader::loader::Image::from_code(
        Isa::PowerPc,
        0,
        Vec::new(),
    ));
    let call = crate::lift::call(
        CallKind::Invoke,
        &program,
        &|_| Default::default(),
        Some(0x1000),
        0,
    );
    let call = call.call().expect("a call");
    let first = Convention::PowerPc.stack_arguments().expect("a stack area");
    let ir = FunctionIr::single_block(Isa::PowerPc, vec![Stmt::trap()]);
    let code = Code {
        isa: ir.isa,
        big_endian: true,
        convention: ir.declaration.convention,
        table: None,
        blocks: &ir.code.blocks,
        cfg: &Cfg::of(&ir),
        frame: &Frame::of(&ir),
        returns: &|_| true,
    };
    let entry = code.frame.entry(0).expect("the entry");
    let widths = |stored: &[(i64, u8)], doubles: bool| {
        let word = |(at, width): &(i64, u8)| {
            let word = Word {
                width: *width,
                certain: true,
                leftover: false,
            };
            (Address::stack(first + at), word)
        };
        let setup = Setup {
            stored: stored.iter().map(word).collect(),
            ..Setup::default()
        };
        let shown = Shown {
            registers: Vec::new(),
            listed: 0,
            words: 0,
            pairs: Vec::new(),
            doubles_follow: doubles,
            registers_left: false,
            undecided: false,
            may_go_on: false,
            formatted: false,
            last_left: false,
            aligns: false,
            undeclared: false,
            reached: None,
        };
        let passed = super::passed(&code, &setup, entry, call, Some(&shown), false);
        let widths = passed.places.iter().map(|(_, width)| *width);
        widths.collect::<Vec<_>>()
    };
    // A constant in two words, then one from a register.
    let stored = [(0, 4), (4, 4), (8, 8)];
    assert_eq!(widths(&stored, true), [8, 8]);
    assert_eq!(widths(&stored, false), [4, 4, 8]);

    // Where the stack pointer is unknown, or some way to the call stores a word, one may follow.
    let more =
        |setup: Setup, state: &State| super::passed(&code, &setup, state, call, None, false).more;
    assert!(!more(Setup::default(), entry));
    let on_some_way = [Address::stack(first)].into_iter().collect();
    let some = Setup {
        on_some_way,
        ..Setup::default()
    };
    assert!(more(some, entry));
    let sp = vlk_arch::arch::stack_pointer(Isa::PowerPc);
    let lower = Expr::bin(BinOp::Sub, Expr::reg(sp, 64), Expr::number(16));
    let start = |start: u64, stmts: Vec<Stmt>| Block { start, stmts };
    let blocks = vec![
        start(
            0,
            vec![Stmt::brif(Cond::Eq, Expr::reg(3, 64), Expr::number(0), 8)],
        ),
        start(4, vec![set(sp, lower)]),
        start(8, vec![Stmt::trap()]),
    ];
    let joined = FunctionIr::new(ir.isa, ir.declaration.convention, blocks);
    let frame = Frame::of(&joined);
    let unknown = frame.entry(2).expect("a block both ways lead to");
    assert!(more(Setup::default(), unknown));
}
