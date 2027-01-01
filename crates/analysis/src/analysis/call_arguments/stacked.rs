//! The arguments past the registers that the caller stores for a call whose
//! callee does not tell how many it takes, decided on the code as it was lifted.

mod own;

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;

use vlk_ir::ir::cfg::{Cfg, LandingPads, Place};
use vlk_ir::ir::frame::{Address, Base, Frame, Rules, State, Value};
use vlk_ir::ir::{BinOp, Block, Call, Expr, FunctionIr, Operation, Stmt, StmtKind, WordPair};
use vlk_types::types::{CallKind, Convention, Registers};

use own::Own;
pub(in crate::analysis) use own::drops;
use vlk_arch::arch::x86::EXTENDED_BYTES;

use crate::analysis::{Program, import_arguments, results, variadic};

/// A value stored since the last call.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Word {
    width: u8,
    /// Whether it can only be there for a call. Unoptimized code also stores
    /// variables it never reads.
    certain: bool,
    /// Whether it is only what the previous call left in an argument register, on every way:
    /// code pushes any register to align the stack.
    leftover: bool,
}

impl Word {
    /// What is known where another way stores `other` in its place.
    fn joined(self, other: Self) -> Option<Self> {
        let same = (self.width, self.certain) == (other.width, other.certain);
        same.then_some(Self {
            leftover: self.leftover && other.leftover,
            ..self
        })
    }
}

/// The values stored since the last call, by where they are.
type Stored = FxHashMap<Address, Word>;

/// The arguments known of a call that may pass more on the stack.
struct Shown {
    registers: Vec<Expr>,
    /// How many of `words` are among `registers`, as named ones before further ones in
    /// registers are.
    listed: usize,
    /// How many words of the stack it passes at least.
    words: usize,
    /// Where those of two words that the callee names start, from the first word.
    pairs: Vec<i64>,
    /// Whether what it passes on the stack are doubles: the registers for
    /// them are full, and those for integers are not.
    doubles_follow: bool,
    /// Whether registers are left, so that only what no register takes is on the stack.
    registers_left: bool,
    /// Whether registers may hold more than the call names.
    undecided: bool,
    /// Whether the callee is or may be variadic, so that a further argument may come after these.
    may_go_on: bool,
    /// Whether a format told the arguments.
    formatted: bool,
    /// Whether only the last register is not named: it is left out where a value of two words
    /// follows on the stack.
    last_left: bool,
    /// Whether the last register may be left out so, whether or not the call names it.
    aligns: bool,
    /// Whether so may one between them, as nothing declares the callee.
    undeclared: bool,
    /// The word on the stack from which on the callee may read more than it is known to.
    reached: Option<u8>,
}

/// The arguments a call passes on the stack past its registers.
#[derive(Clone)]
pub(super) struct Passed {
    /// Each by its offset from the first and its width.
    places: Vec<(i64, u8)>,
    /// Whether all of them are known to be arguments: the last may be a
    /// variable of the caller.
    pub(super) certain: bool,
    /// Whether another one may follow: some way to the call stores one, which the others do not,
    /// or nothing tells where the stack pointer is.
    pub(super) more: bool,
    /// Whether the last argument register holds only what the call before left there.
    last_unset: bool,
    /// Whether it is written for nothing but the call.
    last_set: bool,
    /// The registers written before the call for another use.
    used: Registers,
    /// How many registers unoptimized code wrote for the call.
    pub(super) in_registers: Option<usize>,
}

impl Passed {
    /// Whether the first two words may be one value.
    fn starts_with_pair(&self) -> bool {
        matches!(self.places[..], [(0, 8), ..] | [(0, 4), (4, 4), ..])
    }

    /// Makes one value of the first two words.
    fn pair_first(&mut self) {
        if let [(0, 4), (4, 4), ..] = self.places[..] {
            self.places.splice(..2, [(0, 8)]);
        }
    }
}

/// What calls pass on the stack, by their address and the start of their block: copies of a
/// call that several ways shared have one address.
#[derive(Default)]
pub(super) struct PassedAt(FxHashMap<u64, Vec<(u64, Passed)>>);

impl PassedAt {
    fn insert(&mut self, start: u64, at: u64, passed: Passed) {
        self.0.entry(at).or_default().push((start, passed));
    }

    /// What the call at `at` in the block at `start` passes. Where that block has become part
    /// of another one, it is what every copy of the call does.
    pub(super) fn get(&self, start: u64, at: u64) -> Option<Passed> {
        let copies = self.0.get(&at)?;
        let own = copies.iter().find(|(block, _)| *block == start);
        if let Some((_, passed)) = own {
            return Some(passed.clone());
        }
        let ((_, first), others) = copies.split_first()?;
        let mut shared = first.clone();
        for (_, other) in others {
            let same = shared.places.iter().zip(&other.places);
            let count = same.take_while(|(one, other)| one == other).count();
            shared.more |= other.more || count != shared.places.len().max(other.places.len());
            shared.certain &= other.certain;
            shared.in_registers = shared
                .in_registers
                .filter(|_| shared.in_registers == other.in_registers);
            shared.places.truncate(count);
        }
        Some(shared)
    }
}

/// Where the significand is that the instruction at `at` stored before the sign and
/// exponent it stores at `top`.
fn significand(code: &Code<'_>, at: Place, state: &State, top: Address) -> Option<Address> {
    let before = at.position.checked_sub(1)?;
    let addr = halves(&code.blocks[at.block].stmts[before..=at.position])?;
    let place = state.value(addr).in_frame()?;
    (place.base == top.base && place.offset + 8 == top.offset).then_some(place)
}

/// Whether the instruction at `at` stores both halves of a vector, under a convention of words
/// of 32 bits.
fn vector_stored(code: &Code<'_>, at: Place) -> bool {
    let stmts = &code.blocks[at.block].stmts;
    let half = |stmt: &Stmt| match &stmt.kind {
        StmtKind::Store {
            value: Expr::Reg { index, .. },
            width: 8,
            ..
        } => vlk_arch::arch::vector_half(code.isa, *index),
        _ => None,
    };
    let instruction = stmts[at.position].at;
    code.isa == vlk_base::target::Isa::I386
        && instruction.is_some()
        && stmts
            .iter()
            .any(|stmt| stmt.at == instruction && half(stmt) == Some(true))
}

/// The address of the significand where one instruction stores it and then the sign and
/// exponent.
fn halves(stmts: &[Stmt]) -> Option<&Expr> {
    match stmts {
        [
            Stmt {
                at: Some(first),
                kind: StmtKind::Store { addr, width: 8, .. },
            },
            Stmt {
                at: Some(second),
                kind: StmtKind::Store { width: 2, .. },
            },
        ] if first == second => Some(addr),
        _ => None,
    }
}

/// The long doubles `stacked` starts with: they go on the stack whatever registers are left.
pub(super) fn in_memory(stacked: &[Expr]) -> &[Expr] {
    let long_double = |value: &Expr| {
        matches!(
            value,
            Expr::Apply {
                op: Operation::LongDouble,
                ..
            }
        )
    };
    let count = stacked
        .iter()
        .take_while(|value| long_double(value))
        .count();
    &stacked[..count]
}

/// How far the first argument of `call` on the stack is from the stack pointer.
fn first(isa: vlk_base::target::Isa, call: &Call) -> Option<i64> {
    let first = call.convention.stack_arguments()?;
    call.kind
        .stack_offset(isa, call.convention, first)?
        .checked_sub_unsigned(call.stack_depth)
}

/// What a call takes from the stack, as its callee or a format tells.
#[derive(Clone, Copy)]
pub(crate) enum Taken {
    Bytes(i64),
    /// The bytes of its named arguments and further ones that nothing counts, the last of which
    /// may only keep the stack aligned.
    Further(i64),
}

/// The bytes on the stack up to the last argument that `call` lists there.
pub(crate) fn listed_on_stack(isa: vlk_base::target::Isa, call: &Call) -> Option<i64> {
    let first = first(isa, call)?;
    let sp = vlk_arch::arch::stack_pointer(isa);
    let mut end = 0;
    for (addr, width) in call
        .args
        .iter()
        .flatten()
        .flat_map(vlk_ir::ir::visit::loads)
    {
        if let (Expr::Reg { index, .. }, offset) = vlk_ir::ir::memory::split_offset(addr)
            && *index == sp
        {
            end = end.max(offset - first + i64::from(width));
        }
    }
    Some(end)
}

impl Passed {
    /// Where in the frame those are that are known to be arguments, `sp` being the stack
    /// pointer at `call`, which takes what `taken` tells.
    fn sure(
        &self,
        isa: vlk_base::target::Isa,
        call: &Call,
        sp: Address,
        taken: Option<Taken>,
    ) -> Vec<Address> {
        let open = self.places.last().is_some_and(|(last, _)| {
            !self.certain || matches!(taken, Some(Taken::Further(named)) if *last >= named)
        });
        let sure = self.places.len() - usize::from(open);
        let start = first(isa, call).unwrap_or(0);
        let address = |(at, _): &(i64, u8)| Address {
            base: sp.base,
            offset: sp.offset + start + at,
        };
        let places = self.places[..sure].iter();
        places
            .filter(|(at, _)| !matches!(taken, Some(Taken::Bytes(bytes)) if *at >= bytes))
            .map(address)
            .collect()
    }

    pub(super) fn loads(&self, isa: vlk_base::target::Isa, call: &Call) -> Vec<Expr> {
        let Some(first) = first(isa, call) else {
            return Vec::new();
        };
        let sp = Expr::reg(vlk_arch::arch::stack_pointer(isa), 64);
        let load = |at: i64, width: u8| Expr::Load {
            addr: Box::new(Expr::bin(
                BinOp::Add,
                sp.clone(),
                Expr::number((first + at) as u64),
            )),
            width,
            signed: false,
        };
        self.places
            .iter()
            .map(|(at, width)| match *width {
                EXTENDED_BYTES => {
                    Expr::apply(Operation::LongDouble, vec![load(*at, 8), load(at + 8, 2)])
                }
                width => load(*at, width),
            })
            .collect()
    }
}

/// Whether `args` name every one of `registers`.
fn full(args: &[Expr], registers: &[RegisterIndex]) -> bool {
    let mut named = FxHashSet::default();
    for arg in args {
        vlk_ir::ir::visit::collect_used(arg, &mut named);
    }
    registers.iter().all(|register| named.contains(register))
}

/// What is known of the arguments of `call`, where it may pass more on the
/// stack: one of an import nothing declares, of a variadic function of the program or
/// through a pointer, once the registers for a kind of argument are full, or where the
/// code `stores_extended` values, which no register takes.
fn shown(program: &Program, stmt: &Stmt, stores_extended: bool) -> Option<Shown> {
    let image = program.image();
    let callee = crate::lift::called(image, stmt);
    let Some(Call {
        convention,
        args: Some(args),
        through,
        floats_named,
        formatted,
        ..
    }) = stmt.call()
    else {
        return None;
    };
    let further = callee.is_some_and(|callee| variadic::of_program(program, callee))
        || convention.further_on_stack()
            && !convention.arguments().is_empty()
            && vlk_prototypes::prototypes::called(image, stmt)
                .is_some_and(|prototype| prototype.variadic && prototype.format.is_none());
    let pointer = callee.is_none() && through.is_some() && *floats_named;
    let (registers, floats) = (convention.arguments(), convention.float_arguments());
    let import = callee.filter(|callee| !further && import_arguments::undeclared(image, *callee));
    let undeclared = import.is_some();
    let paired = import_arguments::paired_of(program, stmt).unwrap_or_default();
    // Of a variadic function the last tells: one before it may be left out to align a value.
    let tells = |at: usize| !further || at + 1 == registers.len();
    let taken: Vec<RegisterIndex> = (registers.iter().enumerate())
        .filter(|(at, _)| !paired.skips(*at) && tells(*at))
        .map(|(_, register)| *register)
        .collect();
    let aligns = (further || undeclared)
        && convention.splits_wide_arguments()
        && pairs_aligned(*convention)
        && registers.len().is_multiple_of(2);
    let integers = full(args, &taken)
        || import_arguments::floats_fill_places(program, stmt, import)
        || pointer && convention.counts_floats_with_integers() && args.len() >= registers.len();
    let last_left = aligns
        && !integers
        && (registers.len().checked_sub(2)).is_some_and(|last| full(args, &registers[last..=last]));
    let doubles = convention.counts_floats_apart() && full(args, floats);
    let stacked = convention.further_on_stack();
    let reached = callee
        .filter(|callee| !further && variadic::defined(program, *callee))
        .and_then(|callee| crate::analysis::summary::summary(program, callee).stack_reached);
    // One nothing declares may be variadic.
    let may_take_further = !further
        && (stacked && !registers.is_empty() && (undeclared || pointer) || reached.is_some());
    let more = if further {
        integers || doubles || stacked || last_left
    } else {
        (integers || doubles || last_left || stores_extended)
            && !registers.is_empty()
            && (undeclared || pointer)
            || may_take_further
    };
    if !more {
        return None;
    }
    let word = vlk_arch::arch::pointer_bytes(image.isa);
    let (words, mut registers): (Vec<Expr>, Vec<Expr>) = args.iter().cloned().partition(on_stack);
    let address = |arg: &Expr| matches!(arg, Expr::Reg { index, .. } if convention.indirect_result() == Some(*index));
    let in_between =
        (args.iter().skip_while(|arg| !on_stack(arg))).any(|arg| !on_stack(arg) && !address(arg));
    if in_between {
        registers.clone_from(args);
    }
    let pairs_aligned = pairs_aligned(*convention);
    let mut pairs = Vec::new();
    let mut count = 0usize;
    for argument in &words {
        let loads = vlk_ir::ir::visit::loads(argument).into_iter();
        let words: usize = loads
            .map(|(_, width)| usize::from(width.div_ceil(word)))
            .sum();
        if word == 4 && words == 2 {
            if pairs_aligned {
                count = count.next_multiple_of(2);
            }
            pairs.push(count as i64 * 4);
        }
        count += words;
    }
    Some(Shown {
        registers,
        listed: if in_between { count } else { 0 },
        words: count,
        pairs,
        undecided: undeclared
            && doubles
            && !integers
            && import_arguments::may_pass_more(program, stmt).is_some(),
        doubles_follow: doubles && !integers && !(further && stacked),
        registers_left: !further && !may_take_further && !integers && !doubles && !last_left,
        may_go_on: further || may_take_further,
        formatted: *formatted,
        last_left,
        aligns,
        undeclared: aligns && undeclared,
        reached,
    })
}

/// Whether the argument `arg` is on the stack: a load, or two joined as the halves of a
/// wide value.
fn on_stack(arg: &Expr) -> bool {
    match arg {
        Expr::Load { .. } => true,
        Expr::Bin { op, lhs, rhs, .. } => match op {
            BinOp::Or => on_stack(lhs) && on_stack(rhs),
            _ => matches!(rhs.as_ref(), Expr::Const(..)) && on_stack(lhs),
        },
        _ => false,
    }
}

/// The positions of the doubles `call` passes in registers to a variadic
/// function of the program.
fn doubles_in_registers(program: &Program, stmt: &Stmt) -> Vec<usize> {
    let Some(Call {
        convention,
        args: Some(args),
        floats_named: true,
        ..
    }) = stmt.call()
    else {
        return Vec::new();
    };
    if !convention.counts_floats_apart()
        || !crate::lift::called(program.image(), stmt)
            .is_some_and(|callee| variadic::of_program(program, callee))
    {
        return Vec::new();
    }
    let floats = convention.float_arguments();
    args.iter()
        .enumerate()
        .filter(|(_, arg)| matches!(arg, Expr::Reg { index, .. } if floats.contains(index)))
        .map(|(position, _)| position)
        .collect()
}

/// Whether `register` holds what it did as the function was entered.
fn as_entered(state: &State, register: RegisterIndex) -> bool {
    state.register(register)
        == Value::At(Address {
            base: Base::Entry(register),
            offset: 0,
        })
}

/// The positions in `stmts`, the entry block when `entry` is set, where a
/// register holds a value computed since the last call, or since the
/// parameters were stored, that a statement up to the next call reads.
/// Unoptimized code keeps no value in a register from one statement of the
/// source to the next, so what is stored there belongs to the call.
fn within_calls(stmts: &[Stmt], convention: Convention, entry: bool) -> Vec<bool> {
    let mut read_later = vec![FxHashSet::default(); stmts.len()];
    let mut later: FxHashSet<RegisterIndex> = FxHashSet::default();
    for (position, stmt) in stmts.iter().enumerate().rev() {
        if matches!(&stmt.kind, StmtKind::Call(_)) {
            later.clear();
        }
        read_later[position].clone_from(&later);
        for register in vlk_ir::ir::visit::statement_writes(stmt) {
            later.remove(&register);
        }
        if !matches!(&stmt.kind, StmtKind::Call(_)) {
            later.extend(vlk_ir::ir::visit::statement_reads(stmt));
        }
    }
    let mut computed: FxHashSet<RegisterIndex> = FxHashSet::default();
    let mut written: FxHashSet<RegisterIndex> = FxHashSet::default();
    stmts
        .iter()
        .zip(read_later)
        .map(|(stmt, later)| {
            let parameter = matches!(&stmt.kind, StmtKind::Store { value: Expr::Reg { index, .. }, .. }
                if entry
                    && convention.arguments().contains(index)
                    && !written.contains(index));
            if parameter || matches!(&stmt.kind, StmtKind::Call(_)) {
                computed.clear();
            }
            let within = computed.iter().any(|register| later.contains(register));
            for register in vlk_ir::ir::visit::statement_writes(stmt) {
                written.insert(register);
                if matches!(&stmt.kind, StmtKind::Assign { .. }) {
                    computed.insert(register);
                }
            }
            within
        })
        .collect()
}

/// What is known at a point of the function of the call that comes next.
#[derive(Clone, Default)]
struct Setup {
    stored: Stored,
    /// Where only some of the ways here stored a value.
    on_some_way: FxHashSet<Address>,
    /// The argument registers written for it.
    set: Registers,
    /// Those written since the last call and read on some way.
    used: Registers,
    /// Those that hold only what the previous call left there. One that it is known to spare may
    /// still hold a value.
    leftover: Registers,
}

impl Setup {
    /// What is known behind `call`.
    fn after(call: &Stmt) -> Self {
        let mut leftover = Registers::default();
        if let Some(call) = call.call() {
            let results = call.convention.results();
            let arguments = call.convention.arguments().iter();
            leftover = arguments
                .copied()
                .filter(|register| {
                    let convention = call.convention;
                    !results.contains(register)
                        && convention.clobbers_register(call.clobbers, *register)
                })
                .collect();
        }
        Self {
            leftover,
            ..Self::default()
        }
    }

    /// What every way into a block that leaves one of `ways` agrees on. One that is not
    /// known, as from the end of a loop to its start, agrees on nothing.
    fn joined(ways: &[Option<&Self>]) -> Self {
        let mut joined = match ways {
            [Some(first), ..] if ways.iter().all(Option::is_some) => (*first).clone(),
            _ => Self::default(),
        };
        for way in ways.iter().flatten() {
            joined.stored.retain(|place, word| {
                let both = way.stored.get(place).and_then(|other| word.joined(*other));
                both.is_some_and(|both| {
                    *word = both;
                    true
                })
            });
            joined.set = joined.set.intersection(way.set);
            joined.leftover = joined.leftover.intersection(way.leftover);
            joined.used = joined.used.union(way.used);
        }
        for way in ways.iter().flatten() {
            let stored = way.stored.iter().filter(|(_, word)| !word.leftover);
            let places = stored.map(|(place, _)| place).chain(&way.on_some_way);
            joined
                .on_some_way
                .extend(places.filter(|place| !joined.stored.contains_key(place)));
        }
        joined
    }

    /// Adds what `stmt` stores or sets. A register the function saves is no
    /// argument, and neither is the pointer to the table of addresses, which
    /// MIPS code saves too. A store after an argument register was set
    /// belongs to that call too.
    fn step(
        &mut self,
        code: &Code<'_>,
        own: &Own,
        at: Place,
        state: &State,
        stmt: &Stmt,
        certain: bool,
    ) {
        let Code {
            convention, table, ..
        } = *code;
        if let StmtKind::Store {
            addr, value, width, ..
        } = &stmt.kind
            && let Some(place) = state.value(addr).in_frame()
        {
            self.stored
                .retain(|other, word| other.apart(word.width, place, *width));
            self.on_some_way.remove(&place);
            let argument = |register| {
                convention.arguments().contains(&register)
                    || convention.float_arguments().contains(&register)
            };
            // What an instruction stores with registers it saves only keeps the stack aligned.
            let beside = || {
                let others = code.blocks[at.block].stmts.iter();
                others.filter(|other| other.at == stmt.at).any(|other| {
                    matches!(&other.kind, StmtKind::Store { value: Expr::Reg { index, .. }, .. }
                        if !argument(*index) && as_entered(state, *index))
                })
            };
            let saved = match state.value(value) {
                Value::At(Address {
                    base: Base::Entry(register),
                    offset: 0,
                }) => !argument(register) || stmt.at.is_some() && beside(),
                held => {
                    table.is_some() && held.number() == table
                        || held.number() == Some(0) && stmt.at.is_some() && beside()
                }
            };
            if !saved && !own.holds(at, place) {
                let word = Word {
                    width: *width,
                    certain: certain || !self.set.is_empty(),
                    leftover: matches!(value, Expr::Reg { index, .. }
                        if self.leftover.contains(*index)),
                };
                match significand(code, at, state, place)
                    .and_then(|start| self.stored.get_mut(&start))
                {
                    Some(value) => value.width = EXTENDED_BYTES,
                    // What a vector holds may be any values: only the words are known.
                    None if *width == 8 && vector_stored(code, at) => {
                        for offset in [place.offset, place.offset + 4] {
                            let word = Word { width: 4, ..word };
                            self.stored.insert(Address { offset, ..place }, word);
                        }
                    }
                    None => {
                        self.stored.insert(place, word);
                    }
                }
            }
        }
        if !self.set.is_empty() {
            let mut reads = FxHashSet::default();
            for operand in stmt.operands() {
                vlk_ir::ir::visit::collect_used(operand, &mut reads);
            }
            for register in reads {
                if self.set.contains(register) {
                    self.set.remove(register);
                    self.used.insert(register);
                }
            }
        }
        vlk_ir::ir::visit::for_each_write(stmt, |register| {
            if convention.arguments().contains(&register) {
                self.set.insert(register);
                self.used.remove(register);
                self.leftover.remove(register);
            }
        });
    }
}

/// The code of a function as it was lifted, with what is known of its frame.
struct Code<'a> {
    isa: vlk_base::target::Isa,
    big_endian: bool,
    convention: Convention,
    /// The pointer to the table of addresses that MIPS code saves.
    table: Option<u64>,
    blocks: &'a [Block],
    cfg: &'a Cfg,
    frame: &'a Frame,
    /// Whether the function may return a value in a register.
    returns: &'a dyn Fn(RegisterIndex) -> bool,
}

/// What the code as it was lifted passes on the stack to each call that does
/// not tell, by the call's address. A call that shows its other arguments gets
/// these too, where nothing speaks against them.
pub(super) fn decide(ir: &mut FunctionIr, program: Option<&Program>) -> PassedAt {
    let mut shown_calls = FxHashMap::default();
    let mut open = false;
    let stores_extended = ir
        .code
        .blocks
        .iter()
        .any(|block| block.stmts.windows(2).any(|pair| halves(pair).is_some()));
    for (block, body) in ir.code.blocks.iter().enumerate() {
        for (position, stmt) in body.stmts.iter().enumerate() {
            let (StmtKind::Call(call), Some(at)) = (&stmt.kind, stmt.at) else {
                continue;
            };
            open |= call.args.is_none();
            let Some(program) = program else {
                continue;
            };
            let doubles = doubles_in_registers(program, stmt);
            if !doubles.is_empty() {
                ir.calls.double_arguments.insert(at, doubles);
            }
            if let Some(shown) = shown(program, stmt, stores_extended) {
                shown_calls.insert(Place { block, position }, shown);
            }
        }
    }
    if !open && shown_calls.is_empty() {
        pair_words(ir, program);
        return PassedAt::default();
    }
    let code = Code {
        isa: ir.isa,
        big_endian: ir.big_endian,
        convention: ir.declaration.convention,
        table: program
            .map(Program::image)
            .filter(|image| image.isa.mips())
            .and_then(|image| image.global_pointer),
        blocks: &ir.code.blocks,
        frame: &Frame::of(ir),
        cfg: &Cfg::of(ir),
        returns: &|register| {
            program.is_none_or(|program| results::read_by_callers(program, ir.addr, register))
        },
    };
    let found = stored(&code, program, &shown_calls);
    let mut left = PassedAt::default();
    for (place, mut passed) in found {
        let start = ir.code.blocks[place.block].start;
        let stmt = &mut ir.code.blocks[place.block].stmts[place.position];
        let (Some(at), StmtKind::Call(call)) = (stmt.at, &mut stmt.kind) else {
            continue;
        };
        let Some(mut shown) = shown_calls.remove(&place) else {
            left.insert(start, at, passed);
            continue;
        };
        // A word too many is never read where the caller removes the
        // arguments, and one too few gives a wrong value. Where the callee
        // removes them, it would move the stack too far.
        if !passed.certain && call.convention.callee_removes_arguments() {
            call.args = None;
            call.floats_named = false;
            continue;
        }
        // One word more than a format asks for keeps the stack aligned.
        if shown.formatted && passed.places.len() <= shown.words + 1 {
            continue;
        }
        let word = i64::from(vlk_arch::arch::pointer_bytes(ir.isa));
        let listed = |(at, _): &&(i64, u8)| *at < shown.listed as i64 * word;
        let pair = shown.aligns && passed.starts_with_pair();
        if shown.last_left {
            if !pair {
                continue;
            }
            passed.pair_first();
        }
        let certain = if shown.last_left {
            passed.last_unset
        } else {
            passed.last_set
        };
        let end = (passed.places.last()).map_or(0, |(at, width)| at + i64::from(*width));
        let mut stacked = passed.loads(ir.isa, call);
        stacked.drain(..passed.places.iter().take_while(listed).count());
        if shown.registers_left {
            stacked.truncate(in_memory(&stacked).len());
            if stacked.is_empty() {
                continue;
            }
        }
        let registers = call.convention.arguments();
        // The others hold parameters of the function that it has stored since.
        if shown.may_go_on
            && passed.certain
            && !stacked.is_empty()
            && call.convention.further_on_stack()
            && let Some(count) = passed.in_registers
        {
            shown.registers.retain(
                |arg| !matches!(arg, Expr::Reg { index, .. } if registers[count..].contains(index)),
            );
        }
        let aligns_pair = shown.undeclared
            && !stacked.is_empty()
            && registers.windows(3).skip(1).step_by(2).any(|words| {
                let listed = |register: &RegisterIndex| {
                    shown
                        .registers
                        .iter()
                        .any(|arg| matches!(arg, Expr::Reg { index, .. } if index == register))
                };
                passed.used.contains(words[0]) && words.iter().all(listed)
            });
        let address = crate::lift::take_result_address(call.convention, &mut shown.registers);
        if shown.doubles_follow {
            let first = shown.registers.len();
            ir.calls
                .double_arguments
                .entry(at)
                .or_default()
                .extend(first..first + stacked.len());
        }
        call.args = Some(
            shown
                .registers
                .into_iter()
                .chain(stacked)
                .chain(address)
                .collect(),
        );
        call.undecided |= !passed.certain
            || shown.undecided
            || shown.may_go_on && passed.more
            || pair && !certain
            || aligns_pair
            || shown
                .reached
                .is_some_and(|reached| end <= i64::from(reached) * word);
    }
    // No path is known to lead to the rest.
    for (place, shown) in shown_calls {
        let stmt = &mut ir.code.blocks[place.block].stmts[place.position];
        if let Some(call) = stmt.call_mut() {
            call.undecided |= shown.may_go_on && !shown.formatted;
        }
    }
    pair_words(ir, program);
    left
}

/// Notes the words that calls list next to each other where a value of 64 bits may be.
fn pair_words(ir: &mut FunctionIr, program: Option<&Program>) {
    let Some(program) = program.filter(|_| vlk_arch::arch::register_pairs(ir.isa)) else {
        return;
    };
    let mut pairs = std::collections::BTreeMap::new();
    for (index, block) in ir.code.blocks.iter().enumerate() {
        for (position, stmt) in block.stmts.iter().enumerate() {
            let Some(at) = stmt.at.filter(|_| stmt.call().is_some()) else {
                continue;
            };
            let found = pairs_of(program, stmt, &block.stmts[..position], index == 0);
            // Copies of a call that several ways shared have one address.
            match pairs.entry(at) {
                std::collections::btree_map::Entry::Vacant(entry) => {
                    entry.insert(found);
                }
                std::collections::btree_map::Entry::Occupied(mut entry) => {
                    if *entry.get() != found {
                        entry.get_mut().clear();
                    }
                }
            }
        }
    }
    pairs.retain(|_, pairs| !pairs.is_empty());
    ir.calls.word_pairs = pairs;
}

/// Whether `register` is known to hold something else than an argument at a call: `before`,
/// the code before it in its block, reads what it writes there or calls another function, or
/// it is as the function was `entered` with it.
fn not_set_for_call(before: &[Stmt], register: RegisterIndex, entered: bool) -> bool {
    for stmt in before.iter().rev() {
        if vlk_ir::ir::visit::statement_writes_register(stmt, register) {
            return stmt.call().is_some();
        }
        if vlk_ir::ir::visit::statement_reads(stmt).contains(&register) {
            return true;
        }
    }
    entered
}

/// The words `stmt` lists that may be one value, `before` being the code before it in its
/// block, which is the first of the function where `entry` is set.
fn pairs_of(program: &Program, stmt: &Stmt, before: &[Stmt], entry: bool) -> Vec<WordPair> {
    let image = program.image();
    let Some(
        call @ Call {
            convention,
            args: Some(args),
            formatted: false,
            ..
        },
    ) = stmt.call()
    else {
        return Vec::new();
    };
    let callee = crate::lift::called(image, stmt);
    let undeclared = callee.is_some_and(|callee| import_arguments::undeclared(image, callee));
    let prototype = || {
        let prototype = vlk_prototypes::prototypes::called(image, stmt)?;
        (prototype.variadic && prototype.format.is_none()).then_some(prototype.params.len())
    };
    // The words of the named arguments come first.
    let named = match callee {
        Some(callee) if variadic::of_program(program, callee) => {
            crate::analysis::summary::counted(program, callee)
        }
        _ if undeclared => 0,
        _ => match prototype() {
            Some(named) => named,
            None => return Vec::new(),
        },
    };
    let registers = convention.arguments();
    let sp = vlk_arch::arch::stack_pointer(image.isa);
    let first = first(image.isa, call);
    let word = |arg: &Expr| match arg {
        Expr::Reg { index, .. } => registers.iter().position(|register| register == index),
        Expr::Load { addr, width: 4, .. } => {
            let past = vlk_ir::ir::memory::sp_offset(addr, sp)?.checked_sub(first?)?;
            (past >= 0 && past % 4 == 0).then_some(registers.len() + past as usize / 4)
        }
        _ => None,
    };
    let words: Vec<Option<usize>> = args.iter().map(word).collect();
    // RISC-V aligns only a further argument.
    let aligned = image.isa != vlk_base::target::Isa::I386
        && pairs_aligned(*convention)
        && !convention.apcs(image.float_abi)
        && !(undeclared && *convention == Convention::Ilp32);
    let mut pairs = Vec::new();
    for (first, two) in words.windows(2).enumerate() {
        let [Some(low), Some(high)] = *two else {
            continue;
        };
        if low < named || high != low + 1 || aligned && low % 2 != 0 {
            continue;
        }
        let left_out = aligned
            && low > named
            && first > 0
            && words[first - 1] == Some(low - 1)
            && registers
                .get(low - 1)
                .is_some_and(|register| not_set_for_call(before, *register, entry));
        pairs.push(WordPair { first, left_out });
    }
    pairs
}

/// Gives each call that names no arguments and whose convention passes all of
/// them on the stack those the code stores for it, and no fewer than `named`
/// tells of its callee. A call it tells nothing of is left as it is. One the function
/// ends in passes its `own` words on where it does not store others in their place.
pub(crate) fn place_stacked(
    isa: vlk_base::target::Isa,
    convention: Convention,
    landing_pads: &LandingPads,
    named: impl Fn(Option<u64>) -> Option<usize>,
    own: Option<usize>,
    blocks: &mut [Block],
) {
    let mut least = FxHashMap::default();
    for (block, body) in blocks.iter().enumerate() {
        for (position, stmt) in body.stmts.iter().enumerate() {
            if let Some(Call {
                kind: kind @ (CallKind::Invoke | CallKind::Tail),
                target,
                convention,
                args: None,
                ..
            }) = stmt.call()
                && convention.arguments().is_empty()
                && convention.stack_arguments().is_some()
                && let Some(words) = named(*target)
            {
                let words = match kind {
                    CallKind::Tail => words.max(own.unwrap_or(0)),
                    _ => words,
                };
                let shown = Shown {
                    registers: Vec::new(),
                    listed: 0,
                    words,
                    pairs: Vec::new(),
                    undecided: false,
                    doubles_follow: false,
                    registers_left: false,
                    may_go_on: false,
                    formatted: false,
                    last_left: false,
                    aligns: false,
                    undeclared: false,
                    reached: None,
                };
                least.insert(Place { block, position }, shown);
            }
        }
    }
    if least.is_empty() {
        return;
    }
    let cfg = Cfg::new(blocks, landing_pads);
    let rules = Rules::new(isa, convention, None);
    let code = Code {
        isa,
        big_endian: false,
        convention,
        table: None,
        blocks,
        frame: &Frame::new(blocks, &cfg, rules),
        cfg: &cfg,
        returns: &|_| true,
    };
    let found = stored(&code, None, &least);
    for place in least.into_keys() {
        let StmtKind::Call(call) = &mut blocks[place.block].stmts[place.position].kind else {
            continue;
        };
        let Some(passed) = found.get(&place) else {
            continue;
        };
        if passed.places.is_empty() && !(call.kind == CallKind::Tail && own == Some(0)) {
            continue;
        }
        if call.kind == CallKind::Tail {
            // Whatever follows is in place as well, and the callee may take it.
            let sure = passed.certain && own.is_some();
            if !sure && call.convention.callee_removes_arguments() {
                continue;
            }
            call.undecided |= !sure;
        }
        call.args = Some(passed.loads(isa, call));
    }
}

/// The calls in `blocks` known to pass an argument on the stack, by their block and
/// position.
pub(crate) fn pass_on_stack(
    isa: vlk_base::target::Isa,
    big_endian: bool,
    convention: Convention,
    landing_pads: &LandingPads,
    blocks: &[Block],
) -> FxHashSet<(usize, usize)> {
    let cfg = Cfg::new(blocks, landing_pads);
    let code = Code {
        isa,
        big_endian,
        convention,
        table: None,
        blocks,
        frame: &Frame::new(blocks, &cfg, Rules::new(isa, convention, None)),
        cfg: &cfg,
        returns: &|_| true,
    };
    stored(&code, None, &FxHashMap::default())
        .into_iter()
        .filter(|(_, passed)| passed.certain && !passed.places.is_empty())
        .map(|(place, _)| (place.block, place.position))
        .collect()
}

/// The stores in `blocks`, by their block and position, that push an argument register only for
/// the room it takes, as code does to keep the stack aligned: nothing reads what they store,
/// and no call is passed it. `taken` gives what a call takes from the stack, where that is
/// known.
pub(crate) fn padding(
    isa: vlk_base::target::Isa,
    convention: Convention,
    landing_pads: &LandingPads,
    blocks: &[Block],
    taken: &dyn Fn(&Stmt) -> Option<Taken>,
) -> FxHashSet<(usize, usize)> {
    let pushes = |stmts: &[Stmt]| {
        (0..stmts.len()).any(|position| own::pushed(isa, convention, stmts, position).is_some())
    };
    if !blocks.iter().any(|block| pushes(&block.stmts)) {
        return FxHashSet::default();
    }
    let cfg = Cfg::new(blocks, landing_pads);
    let code = Code {
        isa,
        big_endian: false,
        convention,
        table: None,
        blocks,
        frame: &Frame::new(blocks, &cfg, Rules::new(isa, convention, None)),
        cfg: &cfg,
        returns: &|_| true,
    };
    let passed = stored(&code, None, &FxHashMap::default());
    let places = own::padding(&code, &passed, taken).into_iter();
    places.map(|place| (place.block, place.position)).collect()
}

/// What each call of `code` passes on the stack, those of `shown` no less than
/// is known of them.
fn stored(
    code: &Code<'_>,
    program: Option<&Program>,
    shown: &FxHashMap<Place, Shown>,
) -> FxHashMap<Place, Passed> {
    let own = Own::of(code, program);
    let mut found = FxHashMap::default();
    let mut left: Vec<Option<Setup>> = vec![None; code.blocks.len()];
    for &index in code.cfg.order() {
        let block = &code.blocks[index];
        let entering = &code.cfg.predecessors[index];
        let ways: Vec<Option<&Setup>> = entering
            .iter()
            .map(|before| left[*before].as_ref())
            .collect();
        let mut setup = Setup::joined(&ways);
        if let Some(mut state) = code.frame.entry(index).cloned() {
            let within = own
                .unoptimized
                .then(|| within_calls(&block.stmts, code.convention, index == 0));
            for (position, stmt) in block.stmts.iter().enumerate() {
                let at = Place {
                    block: index,
                    position,
                };
                if let StmtKind::Call(call) = &stmt.kind {
                    let passed =
                        passed(code, &setup, &state, call, shown.get(&at), own.unoptimized);
                    found.insert(at, passed);
                    setup = Setup::after(stmt);
                } else {
                    let certain = within.as_ref().is_none_or(|within| within[position]);
                    setup.step(code, &own, at, &state, stmt, certain);
                }
                state.step(at, stmt);
            }
        }
        left[index] = Some(setup);
    }
    found
}

/// Whether a call of `convention` passes a value of two words at an even one.
fn pairs_aligned(convention: Convention) -> bool {
    convention
        .variadic()
        .is_none_or(|variadic| variadic.stack.pairs_aligned)
}

/// The arguments `call` passes on the stack past its registers: those from
/// the first on that the caller has `stored`, and the words of `shown` whether
/// it was seen to or not. A value of two words is one argument, which most
/// conventions align, so a word left out before one is none; all of them are
/// where only doubles follow.
fn passed(
    code: &Code<'_>,
    Setup {
        stored,
        on_some_way,
        leftover,
        set,
        used,
    }: &Setup,
    state: &State,
    call: &Call,
    shown: Option<&Shown>,
    unoptimized: bool,
) -> Passed {
    let isa = code.isa;
    let last = call.convention.arguments().last();
    let none = Passed {
        places: Vec::new(),
        certain: true,
        more: false,
        last_unset: last.is_some_and(|last| leftover.contains(*last)),
        last_set: last.is_some_and(|last| set.contains(*last)),
        used: *used,
        in_registers: (call.convention.arguments().iter())
            .rposition(|register| set.contains(*register))
            .filter(|_| unoptimized)
            .map(|last| last + 1),
    };
    let (least, doubles) = shown.map_or((0, false), |shown| (shown.words, shown.doubles_follow));
    let sp = state
        .register(vlk_arch::arch::stack_pointer(isa))
        .in_frame();
    let Some(first) = first(isa, call) else {
        return none;
    };
    let word = vlk_arch::arch::pointer_bytes(isa);
    let step = i64::from(word);
    let place = |at: i64| {
        let sp = sp?;
        Some(Address {
            base: sp.base,
            offset: sp.offset + first + at,
        })
    };
    // Where the next value in the word at `at` starts, under a convention that packs them.
    let beside = |at: i64| {
        let start = place(at).filter(|_| call.convention == Convention::AppleArm64)?;
        let end = start.offset + (step - at % step);
        let inside = stored.keys().filter(|other| other.base == start.base);
        let next = inside
            .map(|other| other.offset)
            .filter(|other| (start.offset + 1..end).contains(other))
            .min()?;
        Some(at + next - start.offset)
    };
    // A value narrower than its place leaves the rest of it undefined.
    let whole = |at: i64| {
        let start = place(at)?;
        let word_there = stored.get(&start).copied().filter(|word| !word.leftover);
        word_there.filter(|Word { width, .. }| {
            *width == word
                || word == 4 && *width == 8
                || *width == EXTENDED_BYTES
                || beside(at).is_some()
                || !code.big_endian
                    && *width < word
                    && !stored.keys().any(|other| {
                        other.base == start.base
                            && other.offset > start.offset
                            && other.offset < start.offset + (step - at % step)
                    })
        })
    };
    let pairs_aligned = pairs_aligned(call.convention);
    let aligned =
        |at: i64| pairs_aligned && (first + at).wrapping_add_unsigned(call.stack_depth) % 8 == 0;
    let halves = |at: i64| {
        let half = |at| whole(at).filter(|value| value.width == word);
        (word == 4 && aligned(at))
            .then(|| Some(half(at)?.certain && half(at + step)?.certain))
            .flatten()
    };
    // The words before one stored for the call the function ends in are arguments of its
    // own that it leaves in place.
    let replaced = if call.kind == CallKind::Tail && call.convention.arguments().is_empty() {
        let end = |(address, word): (&Address, &Word)| {
            let start = place(0).filter(|start| start.base == address.base)?;
            let offset = address.offset - start.offset;
            (offset >= 0).then(|| offset + i64::from(word.width))
        };
        let ends = stored.iter().filter_map(end);
        Some((ends.max().unwrap_or(0) + step - 1) / step * step)
    } else {
        None
    };
    let known = (step * least as i64).max(replaced.unwrap_or(0));
    let mut found = none;
    let mut pair = doubles;
    // Whether one store is seen to hold several values.
    let mut merged = false;
    let mut at = 0;
    loop {
        let next = at + step;
        if shown.is_some_and(|shown| shown.pairs.contains(&at)) {
            found.places.push((at, 8));
            found.certain = true;
            at += 8;
        } else if let Some(certain) = halves(at).filter(|_| pair) {
            found.places.push((at, 8));
            found.certain = certain;
            at += 8;
        } else if let Some(value) = whole(at) {
            found.places.push((at, value.width));
            found.certain = value.certain;
            merged |= at % step + i64::from(value.width) > step && at % step != 0;
            let end = at + i64::from(value.width);
            at = beside(at).unwrap_or((end + step - 1) / step * step);
        } else if word == 4
            && aligned(next)
            && (whole(next).is_some_and(|value| value.width == 8) || halves(next).is_some())
        {
            pair = true;
            at = next;
            continue;
        } else if at < known {
            found.places.push((at, word));
            found.certain = true;
            at = next;
        } else {
            found.certain &= replaced.is_none_or(|replaced| at <= replaced);
            found.more = merged || place(at).is_none_or(|place| on_some_way.contains(&place));
            return found;
        }
        pair = doubles;
    }
}

#[cfg(test)]
mod tests;
