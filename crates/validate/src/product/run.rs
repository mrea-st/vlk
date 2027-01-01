use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet};
use std::convert::Infallible;
use std::ops::Range;
use std::rc::Rc;
use vlk_arch::arch::RegisterIndex;

use rustc_hash::FxHashMap;

use super::dead_stores::Reread;
use super::side::{Place, Side, undefined_count};
use super::walk::{Graph, Walk, Way, walk};
use super::{Application, Assumption, Candidate, Shared};
use super::{entry, poison};
use crate::{BITS, MEMORY, Script, registers_read, shape};
use vlk_ir::ir::visit::statement_reads;
use vlk_ir::ir::{Block, Call, Cond, Expr, MachineInstruction, RegRef, Stmt, StmtKind};
use vlk_smt::smt::term::{Term, Terms};
use vlk_smt::smt::{Meaning, holds};

mod calls;
mod statements;

pub(super) struct Edge {
    pub(super) target: usize,
    /// When the original side takes it.
    pub(super) path: Term,
    pub(super) holds: Vec<Option<Term>>,
    /// Each register of the original side, then of the rewritten side, and
    /// the memory, in these states.
    pub(super) exit: Vec<Term>,
}

pub(super) struct Run {
    pub(super) script: Script,
    pub(super) assumed: Vec<Option<Term>>,
    /// What the entry states meet on every path from the function's start.
    pub(super) facts: Term,
    pub(super) edges: Vec<Edge>,
    /// What each obligation compares, and the assertion that it differs.
    pub(super) obligations: Vec<(String, Term)>,
    pub(super) meetings: Vec<Meeting>,
}

/// Ends what an obligation compares of bytes of the frame, which nothing may read again.
pub(super) const FRAME_LEFT: &str = "leaves the frame otherwise, which may not be read again";

/// Ends what an obligation compares where the state found gives an operation the solver does
/// not model a value it does not have.
pub(super) const FREE_VALUE: &str = "with a value an unmodeled operation may not give";

/// Ends what an obligation compares of a register that the function may well give back.
pub(super) const MAY_BE_READ: &str = "which a caller may read";
pub(super) const UNFOLLOWED_RETURN: &str = "which the function may give back";
/// How the claim about a call ends where the walk relates the two sides' stack pointers in no
/// way.
pub(super) const UNRELATED_STACK: &str = "from stack pointers not known to be related";

/// Two assignments of one place, one on each side, whose values are other terms.
pub(super) struct Meeting {
    /// Its place among the pairs of assignments the block makes.
    pub(super) number: usize,
    /// The assertion that the values differ.
    pub(super) mismatch: Term,
}

/// The pairs of assignments of a block so far, and those of them shown to assign one value,
/// after which the rewritten side goes on with the original's term.
struct Meetings<'a> {
    met: &'a BTreeSet<usize>,
    count: usize,
    open: Vec<Meeting>,
}

/// What both sides' entry symbols in `script` meet when the function starts:
/// the two sides agree, and the entry facts of the application hold.
pub(super) fn starting(
    application: &Application,
    registers: &[RegisterIndex],
    shared: &Shared,
    script: &mut Script,
) -> Term {
    let t = Rc::clone(&script.terms);
    let mut name = |side: usize, register: RegisterIndex| match shared[side].get(&register) {
        Some(name) => script.declare(name, BITS),
        None => script.declare(&format!("{}{register}", ["b", "a"][side]), BITS),
    };
    let mut held = Vec::new();
    let mut own = BTreeSet::new();
    for &register in registers {
        if poison::is(register) {
            held.push(t.equal(name(0, register), t.constant(0)));
            continue;
        }
        own.insert(register);
        let (before, after) = (name(0, register), name(1, register));
        if before != after {
            held.push(t.equal(before, after));
        }
    }
    let facts = entry::facts(application, &own);
    held.extend(
        facts
            .iter()
            .map(|fact| fact.term(&t, |register| name(0, register))),
    );
    trust_all(script, application, &facts);
    t.every(&held)
}

fn trust_all(script: &mut Script, application: &Application, facts: &[entry::Fact]) {
    if application.stack_guard {
        script.trust(Assumption::StackGuard);
    }
    for assumption in facts.iter().filter_map(|fact| fact.assumption(application)) {
        script.trust(assumption);
    }
}

/// The way into the function: what holds there, and each candidate, both in terms of the
/// entry symbols `r{index}`, which the two sides share.
pub(super) struct Start {
    pub(super) script: Script,
    pub(super) assumed: Term,
    pub(super) holds: Vec<Option<Term>>,
}

pub(super) fn start(application: &Application, candidates: &[Candidate]) -> Start {
    let mut script = Script::default();
    let memory = script.declare("m", MEMORY);
    let t = Rc::clone(&script.terms);
    let unshared = Rc::default();
    let layers = Rc::default();
    let target = (application.pointer_bits(), application.big_endian);
    let mut before = Side::new(&t, "r", &unshared, memory, target, &layers);
    let mut after = Side::new(&t, "r", &unshared, memory, target, &layers);
    let mut entered = BTreeSet::new();
    for (old, new) in candidates {
        registers_read(old, &mut entered);
        registers_read(new, &mut entered);
    }
    let facts = entry::facts(application, &entered);
    let held: Vec<Term> = facts
        .iter()
        .map(|fact| fact.term(&t, |register| before.term(&mut script, register)))
        .collect();
    trust_all(&mut script, application, &facts);
    let holds = candidates
        .iter()
        .map(|candidate| Some(instantiate(&mut script, &mut before, &mut after, candidate)))
        .collect();
    Start {
        script,
        assumed: t.every(&held),
        holds,
    }
}

pub(super) fn instantiate(
    script: &mut Script,
    before: &mut Side,
    after: &mut Side,
    (old, new): &Candidate,
) -> Term {
    let old = before.read(script, old);
    let new = after.read(script, new);
    if old.term == new.term {
        return script.terms.boolean(true);
    }
    script.define(script.terms.equal(old.term, new.term))
}

/// Whether two statements at one place are of one kind: a call may name the
/// destinations of its outputs differently on the two sides, leave outputs out on the
/// rewritten side, name its arguments on one side only, and push them on one side only,
/// the unwinding into a landing pad following each side's stack pointer. On the rewritten
/// side it may be marked as passing more than it names, which gives up a fact and claims
/// none; the mark may not be taken away. A switch may leave out on the rewritten side where
/// it goes for no case.
pub(super) fn same_kind(old: &Stmt, new: &Stmt) -> bool {
    fn kind(stmt: &Stmt) -> Stmt {
        let mut kind = stmt.clone();
        if let Some(Call {
            args,
            closure,
            outputs,
            pushed_args,
            stack_depth,
            undecided,
            result_address_known,
            ..
        }) = kind.call_mut()
        {
            *args = None;
            *closure = None;
            *pushed_args = 0;
            *stack_depth = 0;
            *undecided = false;
            *result_address_known = false;
            outputs.clear();
        }
        kind
    }
    let mut original = kind(old);
    if let (
        Stmt {
            kind: StmtKind::Switch { default, .. },
            ..
        },
        Stmt {
            kind: StmtKind::Switch { default: None, .. },
            ..
        },
    ) = (&mut original, new)
    {
        *default = None;
    }
    let marked = |stmt: &Stmt| stmt.call().is_some_and(|call| call.undecided);
    shape(&original) == shape(&kind(new))
        && keeps_outputs(old, new)
        && (marked(new) || !marked(old))
        && (tells_address(old) || !tells_address(new) || lists_address(new))
}

fn tells_address(stmt: &Stmt) -> bool {
    stmt.call().is_some_and(|call| call.result_address_known)
}

/// Whether a call passes the address of a result in memory from the register for it.
fn lists_address(stmt: &Stmt) -> bool {
    let Some(Call {
        args: Some(args),
        convention,
        ..
    }) = stmt.call()
    else {
        return false;
    };
    let register = convention.indirect_result();
    register.is_some_and(|register| args.last() == Some(&Expr::reg(register, 64)))
}

/// Whether the outputs of `new` are some of those of `old`, in their order.
pub(super) fn keeps_outputs(old: &Stmt, new: &Stmt) -> bool {
    let mut old = old.call_outputs().iter();
    new.call_outputs()
        .iter()
        .all(|output| old.any(|other| other.register == output.register))
}

/// A value a call hands its callee on each side, and the low bits the callee reads.
/// Whether the two sides are compared at `stmt`: what only sets registers is not.
pub(super) fn observable(stmt: &Stmt) -> bool {
    !matches!(&stmt.kind, StmtKind::Assign { .. }) && !reads_state(stmt)
}

/// Whether `stmt` only reads processor state: a machine statement that takes nothing and
/// gives something.
fn reads_state(stmt: &Stmt) -> bool {
    matches!(&stmt.kind, StmtKind::Machine { inputs, outputs, .. } if inputs.is_empty() && !outputs.is_empty())
}

/// The first statement from `from` that the two sides pair, one other than a store, or the
/// end; and the widths of the stores before it.
fn stretch(stmts: &[Stmt], from: usize) -> (usize, Vec<u8>) {
    let mut widths = Vec::new();
    for (at, stmt) in stmts.iter().enumerate().skip(from) {
        match &stmt.kind {
            StmtKind::Store { width, .. } => widths.push(*width),
            _ if observable(stmt) => return (at, widths),
            _ => {}
        }
    }
    (stmts.len(), widths)
}

/// Whether the two values are the same terms with the same definedness, so
/// that they cannot differ.
pub(super) fn same(before: &Side, after: &Side, old: Meaning, new: Meaning) -> bool {
    old == new && before.defined == after.defined
}

pub(super) fn differs(
    t: &Terms,
    path: Term,
    (before, after): (&Side, &Side),
    old: Meaning,
    new: Meaning,
) -> Term {
    let wrong = [
        t.not(after.defined),
        t.not(new.defined),
        t.not(t.equal(old.term, new.term)),
    ];
    t.test(
        "and",
        &[path, before.defined, old.defined, t.test("or", &wrong)],
    )
}

/// That the rewritten side, defined wherever the original is, is defined
/// where `path` leaves the block; none when nothing can make it undefined
/// that the original's definedness does not.
fn undefined_after(t: &Terms, path: Term, before: &Side, after: &Side) -> Option<Term> {
    (after.defined != t.boolean(true) && after.defined != before.defined)
        .then(|| t.test("and", &[path, before.defined, t.not(after.defined)]))
}

/// Compares what the stores each side made alone, at `stored`, leave in memory, which both
/// sides had alike before them: they leave the same where every byte either side wrote is
/// the same, but for those of the frame that the rewritten side does not read again. Both
/// sides go on with one memory, and the rewritten one defined where the original is.
fn compare_memory(
    script: &mut Script,
    path: Term,
    before: &mut Side,
    after: &mut Side,
    stored: &[Place],
    left: impl Fn(usize) -> Option<String>,
) -> Vec<(String, Term)> {
    let t = Rc::clone(&script.terms);
    let mut obligations = Vec::new();
    if before.memory != after.memory {
        script.trust(Assumption::UnseenStores);
        let mut seen = BTreeSet::new();
        for (number, place) in stored.iter().enumerate() {
            if !seen.insert(place.span()) {
                continue;
            }
            let (old, new) = (before.loaded(script, place), after.loaded(script, place));
            if old != new
                && let Some(what) = left(number)
            {
                let differ = t.not(t.equal(old, new));
                obligations.push((what, t.test("and", &[path, before.defined, differ])));
            }
        }
        after.memory = before.memory;
    }
    if let Some(undefined) = undefined_after(&t, path, before, after) {
        obligations.push((
            "the rewritten side is defined where its stores are compared".to_owned(),
            undefined,
        ));
    }
    after.defined = before.defined;
    obligations
}

/// That each of `stores`, at the places `stored`, that `reaches` tells is outside the frame
/// shares no byte with one it tells is to the function's own frame: that memory is new when the
/// function starts, so that no address it takes from elsewhere points there.
fn frame_apart(
    script: &mut Script,
    stores: &[(usize, usize, &Stmt)],
    stored: &[Place],
    pointer_bits: u32,
    reaches: impl Fn(&(usize, usize, &Stmt)) -> Option<bool>,
) -> Term {
    let places = |own: bool| -> BTreeMap<(Term, u8), &Place> {
        let stores = stores.iter().zip(stored);
        stores
            .filter(|(store, _)| reaches(store) == Some(own))
            .map(|(_, place)| (place.span(), place))
            .collect()
    };
    let frame = places(true);
    let mut apart = Vec::new();
    for place in places(false).into_values() {
        for slot in frame.values() {
            apart.push(place.disjoint(script, slot, pointer_bits));
            apart.push(slot.disjoint(script, place, pointer_bits));
        }
    }
    script.terms.every(&apart)
}

/// That a store at `place`, the address `addr` of `side`, reaches no loaded section, where
/// it is to the frame.
fn frame_outside(
    script: &mut Script,
    side: &Side,
    addr: &Expr,
    place: &Place,
    loaded: &[(u64, u64)],
) -> Option<Term> {
    if loaded.is_empty() || side.frame.as_ref()?.offset(addr).is_none() {
        return None;
    }
    script.trust(Assumption::StackOutsideSections);
    let (address, width) = place.span();
    Some(outside_loaded(
        &script.terms,
        (address, width),
        loaded,
        side.pointer_bits,
    ))
}

/// That a store of the original at `place`, the address `addr` of `side`, reaches none of
/// the bytes `own` past the stack pointer on entry, where the address is not of the frame.
fn arguments_apart(
    script: &mut Script,
    side: &Side,
    addr: &Expr,
    place: &Place,
    (start, end): (i64, i64),
) -> Option<Term> {
    if !side.frame.as_ref()?.outside(addr) {
        return None;
    }
    let (_, [entered, _]) = side.stacks?;
    let (address, width) = place.span();
    script.trust(Assumption::OwnArguments);
    let t = &script.terms;
    Some(outside_loaded(
        t,
        (t.apply("bvsub", &[address, entered]), width),
        &[(start as u64, end as u64)],
        side.pointer_bits,
    ))
}

/// That none of the `width` bytes from `address` lies in a range of `loaded`: the first
/// byte is not among the addresses, which wrap at `pointer_bits`, from `width - 1` before a range's
/// start up to its end.
fn outside_loaded(
    t: &Terms,
    (address, width): (Term, u8),
    loaded: &[(u64, u64)],
    pointer_bits: u32,
) -> Term {
    let reach = u64::from(width) - 1;
    let outside: Vec<Term> = loaded
        .iter()
        .map(|&(start, end)| {
            let first = t.constant(start.wrapping_sub(reach));
            let past = t.low(t.apply("bvsub", &[address, first]), pointer_bits);
            t.test("bvuge", &[past, t.constant(end - start + reach)])
        })
        .collect();
    t.every(&outside)
}

/// Both sides of a block as far as they are run.
struct Execution<'a> {
    application: &'a Application,
    index: usize,
    blocks: &'a FxHashMap<u64, usize>,
    /// The registers whose undefined bits are followed.
    masked: &'a BTreeSet<RegisterIndex>,
    sp: RegisterIndex,
    pointer_bits: u8,
    /// Whether the stack pointers the two sides enter with are known to be related.
    related: bool,
    script: Script,
    before: Side,
    after: Side,
    /// When the original side comes this far.
    path: Term,
    edges: Vec<(usize, Term, Side, Side)>,
    obligations: Vec<(String, Term)>,
    /// What calls leave in registers they change and no output takes, on
    /// the original side: any value. Those the block enters with are left so
    /// on every path to it.
    left_by_calls: BTreeSet<Term>,
    /// The two statements at hand, as an obligation names them.
    what: String,
}

/// Runs both sides of block `index`, stating on entry the candidates it keeps and on each
/// way out those the block it leads to keeps.
pub(super) fn run(
    application: &Application,
    index: usize,
    (blocks, reread): (&FxHashMap<u64, usize>, &OnceCell<Option<Reread>>),
    (candidates, kept): (&[Candidate], &[BTreeSet<usize>]),
    registers: &[RegisterIndex],
    shared: &Shared,
    (left, constants, met): (&BTreeSet<RegisterIndex>, &Constants, &BTreeSet<usize>),
) -> Result<Run, &'static str> {
    let masked = &poison::masked(registers);
    let old = &application.before[index].stmts;
    let new = &application.after[index].stmts;
    let pointer_bits = application.pointer_bits() as u8;
    let mut script = Script::default();
    let memory = script.declare("m", MEMORY);
    let t = Rc::clone(&script.terms);
    for &register in registers {
        script.declare(&format!("b{register}"), BITS);
        script.declare(&format!("a{register}"), BITS);
    }
    let layers = Rc::default();
    let target = (application.pointer_bits(), application.big_endian);
    let [before, after] = shared.clone().map(Rc::new);
    let mut before = Side::new(&t, "b", &before, memory, target, &layers);
    let mut after = Side::new(&t, "a", &after, memory, target, &layers);
    after.arguments = Rc::new(application.variable_arguments.clone());
    for (side, entries) in [&mut before, &mut after]
        .into_iter()
        .zip(&application.frame_addresses)
    {
        side.frame = entries.as_ref().and_then(|entries| entries[index].clone());
    }
    let mut facts = vec![t.boolean(true)];
    // The value stands in the terms, where they are written in one form by it.
    for ((side, stmts), entries) in [(&mut before, old), (&mut after, new)]
        .into_iter()
        .zip(constants)
    {
        let read: BTreeSet<RegisterIndex> = stmts.iter().flat_map(statement_reads).collect();
        for (&register, &value) in &entries[index] {
            if read.contains(&register) {
                let (held, value) = (side.term(&mut script, register), t.constant(value));
                facts.push(t.equal(held, value));
                side.registers.insert(register, value);
            }
        }
    }
    let assumed = {
        let (mut before, mut after) = (before.clone(), after.clone());
        stated(
            &mut script,
            &mut before,
            &mut after,
            candidates,
            &kept[index],
        )
    };
    // Both sides enter with one stack pointer; one that only constants move
    // starts each block that far from it, which on a 32-bit architecture
    // lies clear of the ends of the address space, and is aligned as the
    // convention aligns it on entry.
    let (sp, entries) = &application.stack_entries;
    let entered: Vec<Option<Term>> = [&mut before, &mut after]
        .into_iter()
        .zip(entries)
        .map(|(side, entries)| {
            let offset = (*entries.get(index)?)?;
            let stack = side.term(&mut script, *sp);
            Some(t.apply("bvsub", &[stack, t.constant(offset as u64)]))
        })
        .collect();
    let related = if let [Some(old), Some(new)] = entered[..] {
        facts.push(t.equal(old, new));
        true
    } else {
        false
    };
    let stack = entry::stack_facts(application, *sp);
    trust_all(&mut script, application, &stack);
    for &entered in entered.iter().flatten() {
        facts.extend(stack.iter().map(|fact| fact.term(&t, |_| entered)));
    }
    let facts = t.test("and", &facts);
    if let [Some(old), Some(new)] = entered[..] {
        for side in [&mut before, &mut after] {
            side.stacks = Some(((*sp, pointer_bits), [old, new]));
            side.spills = application.spills;
        }
    }
    let left_by_calls = left
        .iter()
        .map(|&register| before.term(&mut script, register))
        .collect();
    let mut execution = Execution {
        application,
        index,
        blocks,
        masked,
        sp: *sp,
        pointer_bits,
        related,
        script,
        before,
        after,
        path: t.boolean(true),
        edges: Vec::new(),
        obligations: Vec::new(),
        left_by_calls,
        what: String::new(),
    };
    let mut meetings = Meetings {
        met,
        count: 0,
        open: Vec::new(),
    };
    let (mut next_old, mut next_new) = (0, 0);
    let mut ended = false;
    // Whether the stores up to the next other statement are known not to pair in order.
    let mut unpaired = false;
    loop {
        let ((end_old, stores), (end_new, new_stores)) =
            (stretch(old, next_old), stretch(new, next_new));
        // Where the sides store as often and as wide, their stores pair in order. Other
        // stores each side makes alone, and the memories they leave are compared.
        let alone = unpaired || stores != new_stores;
        unpaired = false;
        let next_store = |stmts: &[Stmt], from: usize, end: usize| {
            let store = |stmt: &Stmt| matches!(&stmt.kind, StmtKind::Store { .. });
            stmts[from..end]
                .iter()
                .position(store)
                .map_or(end, |at| from + at)
        };
        let (at_old, at_new) = if alone {
            (end_old, end_new)
        } else {
            (
                next_store(old, next_old, end_old),
                next_store(new, next_new, end_new),
            )
        };
        let stored = run_stretch(
            &mut execution.script,
            &mut execution.before,
            &mut execution.after,
            &old[next_old..at_old],
            &new[next_new..at_new],
            (&mut execution.left_by_calls, execution.path, &mut meetings),
            (masked, *sp, &application.loaded, application.own_arguments),
        )?;
        if alone {
            let ranges = (next_old..at_old, next_new..at_new);
            execution.compare_stores(ranges, &stored, reread);
        }
        match (old.get(at_old), new.get(at_new)) {
            (Some(_), Some(_)) => {}
            (None, None) => break,
            _ => return Err("statements other than assignments and stores were added or removed"),
        }
        let (old_stmt, new_stmt) = (&old[at_old], &new[at_new]);
        if !same_kind(old_stmt, new_stmt) {
            return Err("a statement other than an assignment changed kind");
        }
        // An operation the solver does not model is one function of its arguments on
        // both sides; an undefined value, any value on each, is not one.
        if old_stmt
            .operands()
            .into_iter()
            .chain(new_stmt.operands())
            .any(|expr| undefined_count(expr) > 0)
        {
            return Err(super::undefined::HANDED_ON);
        }
        execution.what = format!("{old_stmt:?} became {new_stmt:?}");
        match (&old_stmt.kind, &new_stmt.kind) {
            (
                StmtKind::Store {
                    addr, value, width, ..
                },
                StmtKind::Store {
                    addr: new_addr,
                    value: new_value,
                    ..
                },
            ) => {
                if !execution.store((addr, value), (new_addr, new_value), *width) {
                    unpaired = true;
                    (next_old, next_new) = (at_old, at_new);
                    continue;
                }
            }
            (
                StmtKind::Brif {
                    cond,
                    width,
                    lhs,
                    rhs,
                    target,
                    ..
                },
                StmtKind::Brif {
                    cond: new_cond,
                    width: new_width,
                    lhs: new_lhs,
                    rhs: new_rhs,
                    ..
                },
            ) => execution.branch(
                (*cond, *width, lhs, rhs),
                (*new_cond, *new_width, new_lhs, new_rhs),
                *target,
            )?,
            (StmtKind::Br { target, .. }, StmtKind::Br { .. }) => {
                execution.jump(*target)?;
                ended = true;
            }
            (
                StmtKind::Switch {
                    width,
                    index,
                    cases,
                    default,
                    ..
                },
                StmtKind::Switch {
                    index: new_index,
                    default: new_default,
                    ..
                },
            ) => {
                execution.switch((index, new_index), *width, cases, (*default, *new_default))?;
                ended = true;
            }
            (
                StmtKind::Ret { value, .. },
                StmtKind::Ret {
                    value: new_value, ..
                },
            ) => {
                execution.ret(value, new_value);
                ended = true;
            }
            (StmtKind::ExceptionReturn, StmtKind::ExceptionReturn) => {
                execution.exception_return();
                ended = true;
            }
            (StmtKind::Trap(_), StmtKind::Trap(_)) => {
                execution.trap();
                ended = true;
            }
            (StmtKind::Call(_), StmtKind::Call(_)) => {
                execution.call(old_stmt, new_stmt, (at_old, at_new))?;
            }
            (
                StmtKind::Machine {
                    inputs, outputs, ..
                },
                StmtKind::Machine {
                    inputs: new_inputs, ..
                },
            ) => execution.machine(old_stmt, (inputs, new_inputs), outputs, (at_old, at_new)),
            (StmtKind::BrifFlags { .. }, _) => return Err("a branch on flags"),
            (StmtKind::BrIndirect { .. }, _) => return Err("an indirect branch"),
            (StmtKind::Unsupported { .. }, _) => return Err("an unsupported statement"),
            _ => unreachable!("statements of one shape are of one kind"),
        }
        let named = super::frame::named(old_stmt, new_stmt);
        let followed = named.as_ref().unwrap_or(old_stmt);
        execution.before.follow_frame(followed, *sp);
        execution.after.follow_frame(new_stmt, *sp);
        (next_old, next_new) = (at_old + 1, at_new + 1);
        if ended {
            break;
        }
    }
    let Execution {
        mut script,
        before,
        after,
        path,
        mut edges,
        mut obligations,
        ..
    } = execution;
    if !ended {
        if index + 1 < application.before.len() {
            edges.push((index + 1, path, before, after));
        } else if let Some(undefined) = undefined_after(&t, path, &before, &after) {
            obligations.push((
                "the rewritten side is defined at the end of the blocks".to_owned(),
                undefined,
            ));
        }
    }
    // A register the declaration passes nothing in is matched with an undefined value.
    if left
        .iter()
        .any(|register| application.unset_on_entry.contains(register))
        && new
            .iter()
            .flat_map(Stmt::operands)
            .any(|expr| undefined_count(expr) > 0)
    {
        script.trust(Assumption::DeclaredArguments);
    }
    // A way to a block the rewritten side does not go to has to be one never taken.
    edges.retain(|(target, path, before, _)| {
        let start = application.before[*target].start;
        let goes_on = !application.unreached.contains(&start);
        if !goes_on {
            obligations.push((
                format!("the way to block {start:#x}, where only the original goes"),
                t.test("and", &[*path, before.defined]),
            ));
        }
        goes_on
    });
    for (target, path, before, after) in &edges {
        if let Some(undefined) = undefined_after(&t, *path, before, after) {
            obligations.push((
                format!(
                    "the rewritten side is defined on the way to block {:#x}",
                    application.before[*target].start
                ),
                undefined,
            ));
        }
    }
    let edges = edges
        .into_iter()
        .map(|(target, path, mut before, mut after)| {
            let holds = stated(
                &mut script,
                &mut before,
                &mut after,
                candidates,
                &kept[target],
            );
            let mut exit: Vec<Term> = Vec::with_capacity(2 * registers.len() + 1);
            for side in [&mut before, &mut after] {
                for &register in registers {
                    exit.push(side.term(&mut script, register));
                }
            }
            exit.push(before.memory);
            let path = t.test("and", &[path, before.defined]);
            Edge {
                target,
                path,
                holds,
                exit,
            }
        })
        .collect();
    // The check stops at the first that fails: one that refutes comes before one that does not.
    obligations.sort_by_key(|(what, _)| what.ends_with(FRAME_LEFT));
    Ok(Run {
        script,
        assumed,
        facts,
        edges,
        obligations,
        meetings: meetings.open,
    })
}

impl Execution<'_> {
    fn target(&self, address: u64) -> Result<usize, &'static str> {
        self.blocks
            .get(&address)
            .copied()
            .ok_or("a branch leaves the blocks")
    }

    /// The two values, and the obligation that their low `bits` do not differ; where they are
    /// `handed_on`, only in the bits the original's defines.
    fn compare(
        &mut self,
        old: &Expr,
        new: &Expr,
        bits: u32,
        handed_on: bool,
    ) -> (Meaning, Meaning) {
        let undefined = handed_on
            .then(|| {
                poison::mask(
                    &mut self.script,
                    &mut self.before,
                    (old, bits),
                    self.masked,
                    &[],
                )
            })
            .flatten();
        if undefined.is_some() {
            self.script.trust(Assumption::UndefinedApart);
        }
        let old = self.before.evaluate(&mut self.script, old, &[]);
        let new = self.after.evaluate(&mut self.script, new, &[]);
        let sides = (&self.before, &self.after);
        if !same(sides.0, sides.1, old, new) {
            let t = &self.script.terms;
            let [compared, other] = [old, new].map(|value| {
                let term = t.low(value.term, bits);
                let term = match undefined {
                    Some(undefined) => t.apply("bvand", &[term, t.apply("bvnot", &[undefined])]),
                    None => term,
                };
                Meaning { term, ..value }
            });
            let differs = differs(t, self.path, sides, compared, other);
            self.obligations.push((self.what.clone(), differs));
        }
        (old, new)
    }

    /// Compares what the stores of these two ranges of statements, at the places `stored`,
    /// leave in memory.
    fn compare_stores(
        &mut self,
        (old_range, new_range): (Range<usize>, Range<usize>),
        stored: &[Place],
        reread: &OnceCell<Option<Reread>>,
    ) {
        let (application, index) = (self.application, self.index);
        let old = &application.before[index].stmts;
        let new = &application.after[index].stmts;
        let at_new = new_range.end;
        let stores: Vec<(usize, usize, &Stmt)> = [(0, old, old_range), (1, new, new_range)]
            .into_iter()
            .flat_map(|(side, stmts, range)| range.map(move |at| (side, at, &stmts[at])))
            .filter(|(.., stmt)| matches!(stmt.kind, StmtKind::Store { .. }))
            .collect();
        if self.before.memory != self.after.memory
            && let Some(reread) = reread.get_or_init(|| Reread::of(application))
        {
            let apart = frame_apart(
                &mut self.script,
                &stores,
                stored,
                self.before.pointer_bits,
                |store| reread.reaches(application, store, index),
            );
            self.before.assume(&mut self.script, apart);
            self.after.assume(&mut self.script, apart);
        }
        let trusted = std::cell::RefCell::new(BTreeSet::new());
        let left = |number: usize| {
            let (side, at, stmt) = stores[number];
            let StmtKind::Store { addr, width, .. } = &stmt.kind else {
                unreachable!("a store");
            };
            let Some(reread) = reread.get_or_init(|| Reread::of(application)) else {
                return Some(format!("{stmt:?} {FRAME_LEFT}"));
            };
            let Some(slot) = reread.slot(application, side, (addr, *width), (index, at)) else {
                let left = if reread.may_point(side, addr, (index, at)) {
                    FRAME_LEFT
                } else {
                    "leaves the memory otherwise"
                };
                return Some(format!("{stmt:?} {left}"));
            };
            if let Some(assumed) =
                reread.forgets(application, (slot, *width), true, (index, at_new))
            {
                trusted.borrow_mut().extend(assumed);
                return None;
            }
            let alone = stores.iter().enumerate().all(|(other, (side, at, stmt))| {
                let StmtKind::Store {
                    addr,
                    width: written,
                    ..
                } = &stmt.kind
                else {
                    unreachable!("a store");
                };
                let place = (addr, *written);
                other == number || reread.apart(*side, place, (index, *at), (slot, *width))
            });
            if side == 0
                && alone
                && let Some(assumed) =
                    reread.idle(application, (index, at), (slot, *width), (index, at_new))
            {
                trusted.borrow_mut().insert(assumed);
                return None;
            }
            Some(format!("{stmt:?} {FRAME_LEFT}"))
        };
        self.obligations.extend(compare_memory(
            &mut self.script,
            self.path,
            &mut self.before,
            &mut self.after,
            stored,
            left,
        ));
        for assumption in trusted.into_inner() {
            self.script.trust(assumption);
        }
    }
}

/// Each candidate in these states, by its number: none for one not in `kept`, which a
/// block it does not start does not state.
fn stated(
    script: &mut Script,
    before: &mut Side,
    after: &mut Side,
    candidates: &[Candidate],
    kept: &BTreeSet<usize>,
) -> Vec<Option<Term>> {
    candidates
        .iter()
        .enumerate()
        .map(|(number, candidate)| {
            kept.contains(&number)
                .then(|| instantiate(script, before, after, candidate))
        })
        .collect()
}

/// The registers left out of the comparison, the stack pointer, the memory the program loads,
/// and where the function's own arguments lie.
type Known<'a> = (
    &'a BTreeSet<RegisterIndex>,
    RegisterIndex,
    &'a [(u64, u64)],
    Option<(i64, i64)>,
);

/// Runs each side's stretch alone: assignments, reads of processor state and stores, whose
/// places it returns. An undefined value both stretches make alike gets one value on both
/// sides: the original may hold any value there, so the rewritten one is among them. The
/// n-th read of the same state at one address gives both sides the same.
fn run_stretch<'a>(
    script: &mut Script,
    before: &mut Side,
    after: &mut Side,
    old: &'a [Stmt],
    new: &'a [Stmt],
    (left_by_calls, path, meetings): (&mut BTreeSet<Term>, Term, &mut Meetings),
    (masked, sp, loaded, own): Known<'_>,
) -> Result<Vec<Place>, &'static str> {
    let t = Rc::clone(&script.terms);
    let mut stored = Vec::new();
    let mut read: FxHashMap<(Option<u64>, MachineInstruction), Vec<Vec<Term>>> =
        FxHashMap::default();
    type Key<'a> = (Option<u64>, RegRef, &'a Expr);
    fn key(stmt: &Stmt) -> Option<Key<'_>> {
        match stmt {
            Stmt {
                at,
                kind: StmtKind::Assign { dest, value, .. },
            } => Some((*at, *dest, value)),
            _ => None,
        }
    }
    let once = |stmts: &[Stmt], wanted: Key| {
        stmts
            .iter()
            .filter(|stmt| key(stmt) == Some(wanted))
            .count()
            == 1
    };
    let mut given: Vec<(Key, Vec<Term>)> = Vec::new();
    for wanted in old.iter().filter_map(key) {
        let count = undefined_count(wanted.2);
        if count > 0 && once(old, wanted) && once(new, wanted) {
            given.push((wanted, (0..count).map(|_| script.havoc(BITS)).collect()));
        }
    }
    let names = |stmt: &Stmt| -> Vec<Term> {
        let wanted = key(stmt);
        given
            .iter()
            .find(|(paired, _)| Some(*paired) == wanted)
            .map_or_else(Vec::new, |(_, names)| names.clone())
    };
    // An undefined value the rewritten side puts where the original has an undefined value
    // or a call's leftover is taken as that one: the original may choose it as the rewritten
    // side does. An expression computed from one need not reach every value.
    // The n-th assignment of a place on one side pairs with the n-th on the other, when
    // both sides assign it as often: temporaries are assigned more than once.
    let paired = |stmt: &Stmt| -> Option<&Expr> {
        let Stmt {
            at,
            kind: StmtKind::Assign { dest, value },
        } = stmt
        else {
            return None;
        };
        let place = |stmts: &'a [Stmt]| {
            stmts.iter().filter(
                move |stmt| matches!(stmt, Stmt { at: a, kind: StmtKind::Assign { dest: d, .. } } if a == at && d == dest),
            )
        };
        if place(old).count() != place(new).count() {
            return None;
        }
        let nth = place(old).position(|other| std::ptr::eq(other, stmt))?;
        match place(new).nth(nth) {
            Some(Stmt {
                kind: StmtKind::Assign { value: other, .. },
                ..
            }) if other != value => Some(other),
            _ => None,
        }
    };
    // When the two sides have as many unchosen undefined values, the rewritten
    // side's may be chosen as the original's in order, as for an inlined copy.
    let free = |stmt: &Stmt, original: bool| -> usize {
        let StmtKind::Assign { value, .. } = &stmt.kind else {
            return 0;
        };
        if !names(stmt).is_empty() {
            return 0;
        }
        if original {
            if paired(stmt).is_some() {
                return 0;
            }
        } else if let Some(position) = old
            .iter()
            .position(|candidate| paired(candidate).is_some_and(|other| std::ptr::eq(other, value)))
        {
            let StmtKind::Assign { value: kept, .. } = &old[position].kind else {
                unreachable!("a paired statement is an assignment");
            };
            let mut holes = Vec::new();
            if filled(kept, value, &mut holes) && !holes.is_empty() {
                return 0;
            }
            if through_copies(old, position, value).is_some()
                || undefined_count(kept) == undefined_count(value)
            {
                return 0;
            }
        }
        undefined_count(value)
    };
    let old_free: Vec<usize> = old.iter().map(|stmt| free(stmt, true)).collect();
    let new_free: Vec<usize> = new.iter().map(|stmt| free(stmt, false)).collect();
    let mut shared_old: Vec<Vec<Term>> = vec![Vec::new(); old.len()];
    let mut shared_new: Vec<Vec<Term>> = vec![Vec::new(); new.len()];
    let total: usize = old_free.iter().sum();
    if total > 0 && total == new_free.iter().sum::<usize>() {
        let values: Vec<Term> = (0..total).map(|_| script.havoc(BITS)).collect();
        for (free, shared) in [(&old_free, &mut shared_old), (&new_free, &mut shared_new)] {
            let mut next = values.iter();
            for (count, names) in free.iter().zip(shared.iter_mut()) {
                names.extend(next.by_ref().take(*count).copied());
            }
        }
    }
    // What each place is assigned on the original side, in order.
    let mut assigned: BTreeMap<(Option<u64>, RegisterIndex, u8), Vec<Term>> = BTreeMap::new();
    let mut chosen: Vec<(&Expr, Vec<Term>)> = Vec::new();
    // What the original's undefined values took, which the rewritten side may take too.
    let mut undefined_terms: BTreeSet<Term> = BTreeSet::new();
    for (position, stmt) in old.iter().enumerate() {
        if let StmtKind::Machine {
            instruction,
            outputs,
            ..
        } = &stmt.kind
        {
            let terms: Vec<Term> = outputs.iter().map(|_| script.havoc(BITS)).collect();
            for (output, &term) in outputs.iter().zip(&terms) {
                before.set(&t, *output, term);
                if masked.contains(&output.index) {
                    poison::set(before, after, output.index, t.constant(0));
                }
            }
            before.follow_frame(stmt, sp);
            let place = (stmt.at, *instruction);
            read.entry(place).or_default().push(terms);
            continue;
        }
        if matches!(&stmt.kind, StmtKind::Store { .. }) {
            let (place, outside) = store_alone(script, before, stmt, loaded, own)?;
            if let Some(outside) = outside {
                after.assume(script, outside);
            }
            before.follow_frame(stmt, sp);
            stored.push(place);
            continue;
        }
        let mut own = Vec::new();
        if let Some(other) = paired(stmt)
            && let StmtKind::Assign { value, .. } = &stmt.kind
        {
            own = (0..undefined_count(value))
                .map(|_| script.havoc(BITS))
                .collect();
            let mut holes = Vec::new();
            if filled(value, other, &mut holes) && !holes.is_empty() {
                let terms: Vec<Term> = holes
                    .into_iter()
                    .map(|hole| match hole {
                        Expr::Reg { index, width: 64 } => {
                            let term = before.term(script, *index);
                            take(script, term, [&mut *left_by_calls, &mut undefined_terms])
                        }
                        Expr::Apply {
                            op: vlk_ir::ir::Operation::Undefined,
                            ..
                        } => {
                            let first = undefined_before(value, hole)
                                .expect("a hole is part of the original's value");
                            own[first]
                        }
                        _ => script.havoc(BITS),
                    })
                    .collect();
                chosen.push((other, terms));
            } else if let Some(holes) = through_copies(old, position, other) {
                let terms = holes
                    .into_iter()
                    .map(|index| {
                        let term = before.term(script, index);
                        take(script, term, [&mut *left_by_calls, &mut undefined_terms])
                    })
                    .collect();
                chosen.push((other, terms));
            } else if own.len() == undefined_count(other) {
                chosen.push((other, own.clone()));
            }
        }
        if let StmtKind::Assign { dest, value, .. } = &stmt.kind {
            let mut names = if !own.is_empty() {
                own
            } else if !shared_old[position].is_empty() {
                shared_old[position].clone()
            } else {
                names(stmt)
            };
            let undefined = masked.contains(&dest.index).then(|| {
                for _ in names.len()..undefined_count(value) {
                    names.push(script.havoc(BITS));
                }
                let width = u32::from(dest.width);
                poison::mask(script, before, (value, width), masked, &names)
            });
            before.assign(script, *dest, value, &names);
            if dest.width == 64
                && matches!(
                    value,
                    Expr::Apply {
                        op: vlk_ir::ir::Operation::Undefined,
                        ..
                    }
                )
            {
                undefined_terms.insert(before.term(script, dest.index));
            }
            if let Some(undefined) = undefined {
                let term = undefined.unwrap_or_else(|| t.constant(0));
                poison::set(before, after, dest.index, term);
            }
            if !masked.contains(&dest.index) {
                let term = before.term(script, dest.index);
                let place = (stmt.at, dest.index, dest.width);
                assigned.entry(place).or_default().push(term);
            }
        }
    }
    let mut seen: BTreeMap<(Option<u64>, RegisterIndex, u8), usize> = BTreeMap::new();
    let mut read = read
        .into_iter()
        .map(|(place, terms)| (place, terms.into_iter()))
        .collect::<FxHashMap<_, _>>();
    for (position, stmt) in new.iter().enumerate() {
        if let StmtKind::Machine {
            instruction,
            outputs,
            ..
        } = &stmt.kind
        {
            let terms = read
                .get_mut(&(stmt.at, *instruction))
                .and_then(Iterator::next)
                .unwrap_or_else(|| outputs.iter().map(|_| script.havoc(BITS)).collect());
            for (output, &term) in outputs.iter().zip(&terms) {
                after.set(&t, *output, term);
            }
            after.follow_frame(stmt, sp);
            continue;
        }
        if matches!(&stmt.kind, StmtKind::Store { .. }) {
            let (place, outside) = store_alone(script, after, stmt, loaded, None)?;
            if let Some(outside) = outside {
                before.assume(script, outside);
            }
            after.follow_frame(stmt, sp);
            stored.push(place);
            continue;
        }
        if let StmtKind::Assign { dest, value, .. } = &stmt.kind {
            let terms = chosen
                .iter()
                .find(|(paired, _)| std::ptr::eq(*paired, value))
                .map(|(_, terms)| terms.clone())
                .filter(|_| shared_new[position].is_empty())
                .unwrap_or_else(|| {
                    if shared_new[position].is_empty() {
                        names(stmt)
                    } else {
                        shared_new[position].clone()
                    }
                });
            // Of the states both sides may reach the block in, not of the rewritten side alone,
            // whose operations have to be defined wherever the original's are.
            for apart in after.apart(script, *dest, value) {
                script.trust(Assumption::ApartArguments);
                before.assume(script, apart);
                after.assume(script, apart);
            }
            after.assign(script, *dest, value, &terms);
            let place = (stmt.at, dest.index, dest.width);
            let nth = seen.entry(place).or_default();
            if let Some(&old) = assigned.get(&place).and_then(|terms| terms.get(*nth)) {
                let number = meetings.count;
                meetings.count += 1;
                let new = after.term(script, dest.index);
                if meetings.met.contains(&number) {
                    after.registers.insert(dest.index, old);
                } else if new != old {
                    let differ = t.not(t.equal(old, new));
                    let mismatch = t.test("and", &[path, before.defined, after.defined, differ]);
                    meetings.open.push(Meeting { number, mismatch });
                }
            }
            *nth += 1;
        }
    }
    Ok(stored)
}

/// What an undefined value of the rewritten side is where the original has `term`: that one,
/// where nothing says what it is. A second undefined value in its place need not be the same.
fn take(script: &mut Script, term: Term, unknown: [&mut BTreeSet<Term>; 2]) -> Term {
    if unknown.into_iter().any(|terms| terms.remove(&term)) {
        script.trust(Assumption::UndefinedApart);
        term
    } else {
        script.havoc(BITS)
    }
}

/// Makes the store `stmt` on `side` alone: its place, and that it reaches no loaded section
/// where it is to the frame. It misses the function's own stack arguments, `own`, as
/// [`arguments_apart`] has it.
fn store_alone(
    script: &mut Script,
    side: &mut Side,
    stmt: &Stmt,
    loaded: &[(u64, u64)],
    own: Option<(i64, i64)>,
) -> Result<(Place, Option<Term>), &'static str> {
    let StmtKind::Store {
        addr, value, width, ..
    } = &stmt.kind
    else {
        unreachable!("a store");
    };
    if undefined_count(addr) + undefined_count(value) > 0 {
        return Err(super::undefined::HANDED_ON);
    }
    let [address, value] = [addr, value].map(|expr| {
        let value = side.evaluate(script, expr, &[]);
        side.assume(script, value.defined);
        value.term
    });
    let place = side.place(script, addr, address, *width);
    let outside = frame_outside(script, side, addr, &place, loaded);
    if let Some(outside) = outside {
        side.assume(script, outside);
    }
    if let Some(apart) = own.and_then(|own| arguments_apart(script, side, addr, &place, own)) {
        side.assume(script, apart);
    }
    side.store(script, &place, value);
    Ok((place, outside))
}

/// The registers the `position`-th statement of `old` has in places where `new` has
/// undefined values, when it is `new` otherwise once the registers earlier statements
/// set to defined values are replaced by those values: copies a pass propagated. A
/// register `new` reads stays, and so does one holding an undefined value.
///
/// A register is followed to its value only where `new` has something other than a
/// register in its place, so the cost follows `new` and never the full expansion,
/// which grows exponentially along a chain of reused registers.
pub(super) fn through_copies(
    old: &[Stmt],
    position: usize,
    new: &Expr,
) -> Option<Vec<RegisterIndex>> {
    /// A register's value, read in the registers' values when it was set, with the
    /// registers it reads once those are replaced in turn.
    struct Binding<'a> {
        value: &'a Expr,
        values: Rc<Values<'a>>,
        reads: Rc<BTreeSet<RegisterIndex>>,
    }
    type Values<'a> = BTreeMap<RegisterIndex, Rc<Binding<'a>>>;
    fn reads(expr: &Expr, values: &Values, out: &mut BTreeSet<RegisterIndex>) {
        if let Expr::Reg { index, width } = expr {
            match values.get(index) {
                Some(binding) if *width == 64 => out.extend(binding.reads.iter()),
                _ => {
                    out.insert(*index);
                }
            }
        }
        for child in vlk_ir::ir::visit::children(expr) {
            reads(child, values, out);
        }
    }
    fn matched<'a>(
        mut old: &'a Expr,
        mut values: &Values<'a>,
        new: &Expr,
        holes: &mut Vec<RegisterIndex>,
    ) -> bool {
        while let Expr::Reg { index, width: 64 } = old
            && let Some(binding) = values.get(index)
        {
            old = binding.value;
            values = &binding.values;
        }
        if matches!(
            new,
            Expr::Apply {
                op: vlk_ir::ir::Operation::Undefined,
                ..
            }
        ) {
            let Expr::Reg { index, width: 64 } = old else {
                return false;
            };
            holes.push(*index);
            return true;
        }
        let old_children: Vec<_> = vlk_ir::ir::visit::children(old).into_iter().collect();
        let new_children: Vec<_> = vlk_ir::ir::visit::children(new).into_iter().collect();
        same_node(old, new)
            && old_children.len() == new_children.len()
            && old_children
                .into_iter()
                .zip(new_children)
                .all(|(old, new)| matched(old, values, new, holes))
    }
    let StmtKind::Assign { value: last, .. } = &old.get(position)?.kind else {
        return None;
    };
    let mut kept = BTreeSet::new();
    registers_read(new, &mut kept);
    let mut values: Rc<Values> = Rc::default();
    for stmt in &old[..position] {
        let StmtKind::Assign { dest, value, .. } = &stmt.kind else {
            continue;
        };
        let mut read = BTreeSet::new();
        reads(value, &values, &mut read);
        let mut next = (*values).clone();
        next.remove(&dest.index);
        next.retain(|_, binding| !binding.reads.contains(&dest.index));
        if dest.width == 64 && !kept.contains(&dest.index) && undefined_count(value) == 0 {
            next.insert(
                dest.index,
                Rc::new(Binding {
                    value,
                    values: Rc::clone(&values),
                    reads: Rc::new(read),
                }),
            );
        }
        values = Rc::new(next);
    }
    let mut holes = Vec::new();
    (matched(last, &values, new, &mut holes) && !holes.is_empty()).then_some(holes)
}

/// Whether `a` and `b` are the same apart from their children.
fn same_node(a: &Expr, b: &Expr) -> bool {
    match (a, b) {
        (Expr::Reg { .. }, Expr::Reg { .. }) | (Expr::Const(..), Expr::Const(..)) => a == b,
        (
            Expr::Bin {
                op: a, width: at, ..
            },
            Expr::Bin {
                op: b, width: bt, ..
            },
        ) => (a, at) == (b, bt),
        (
            Expr::Load {
                width: a,
                signed: a_signed,
                ..
            },
            Expr::Load {
                width: b,
                signed: b_signed,
                ..
            },
        ) => a == b && a_signed == b_signed,
        (Expr::SignExtend { width: a, .. }, Expr::SignExtend { width: b, .. }) => a == b,
        (Expr::Select(a), Expr::Select(b)) => (a.cond, a.width) == (b.cond, b.width),
        (
            Expr::Apply {
                op: a,
                args: a_args,
            },
            Expr::Apply {
                op: b,
                args: b_args,
            },
        ) => a == b && a_args.len() == b_args.len(),
        _ => false,
    }
}

/// How many undefined values `expr` applies before `part`, one of its
/// subexpressions, in the order `opaque` meets them: children first, so
/// those `part` applies come next, one after another.
pub(super) fn undefined_before(expr: &Expr, part: &Expr) -> Option<usize> {
    fn walk(expr: &Expr, part: &Expr, count: &mut usize) -> Option<usize> {
        if std::ptr::eq(expr, part) {
            return Some(*count);
        }
        for child in vlk_ir::ir::visit::children(expr) {
            if let Some(found) = walk(child, part, count) {
                return Some(found);
            }
        }
        if matches!(
            expr,
            Expr::Apply {
                op: vlk_ir::ir::Operation::Undefined,
                ..
            }
        ) {
            *count += 1;
        }
        None
    }
    walk(expr, part, &mut 0)
}

/// Whether `new` is `old` with some subexpressions replaced by undefined
/// values, collecting those subexpressions of `old` in the order the
/// undefined values are met as unmodeled operations.
fn filled<'a>(old: &'a Expr, new: &Expr, holes: &mut Vec<&'a Expr>) -> bool {
    if matches!(
        new,
        Expr::Apply {
            op: vlk_ir::ir::Operation::Undefined,
            ..
        }
    ) {
        holes.push(old);
        return true;
    }
    if old == new {
        return undefined_count(new) == 0;
    }
    let old_children: Vec<_> = vlk_ir::ir::visit::children(old).into_iter().collect();
    let new_children: Vec<_> = vlk_ir::ir::visit::children(new).into_iter().collect();
    same_node(old, new)
        && old_children.len() == new_children.len()
        && old_children
            .into_iter()
            .zip(new_children)
            .all(|(old, new)| filled(old, new, holes))
}

pub(super) fn truth(
    script: &mut Script,
    side: &mut Side,
    cond: Cond,
    width: u8,
    lhs: &Expr,
    rhs: &Expr,
) -> Meaning {
    let a = side.evaluate(script, lhs, &[]);
    let b = side.evaluate(script, rhs, &[]);
    let t = &script.terms;
    Meaning {
        term: holds(t, cond, a.term, b.term, u32::from(width)),
        defined: t.test("and", &[a.defined, b.defined]),
    }
}

/// The registers `left` holding nothing to rely on after `stmt`, of those before it.
fn leave(stmt: &Stmt, left: &mut BTreeSet<RegisterIndex>) {
    for register in vlk_ir::ir::visit::statement_writes(stmt) {
        left.remove(&register);
    }
    if matches!(&stmt.kind, StmtKind::Call(_)) {
        let routed: BTreeSet<RegisterIndex> = stmt
            .call_outputs()
            .iter()
            .map(|output| output.register)
            .collect();
        for register in stmt.call_clobbers() {
            if !routed.contains(&register) {
                left.insert(register);
            }
        }
        for output in stmt.call_outputs() {
            left.remove(&output.dest.index);
        }
    }
}

/// Whether each return of the original returns a register that holds nothing to rely on: what
/// a call left in it, or what a scratch register that carries no argument had on entry.
pub(super) fn returns_leftover(application: &Application) -> bool {
    let convention = application.convention;
    let mut unset = application.unset_on_entry.clone();
    unset.extend(
        convention
            .clobbered()
            .iter()
            .filter(|register| super::dead_stores::enters_meaningless(convention, *register)),
    );
    let blocks = &application.before;
    let left = left_on_entry(blocks, &application.landing_pads, &unset);
    blocks.iter().zip(left).all(|(block, mut left)| {
        block.stmts.iter().all(|stmt| {
            let kept = !matches!(&stmt.kind, StmtKind::Ret { value, .. }
                if !matches!(value, Expr::Reg { index, .. } if left.contains(index)));
            leave(stmt, &mut left);
            kept
        })
    })
}

/// The constants the registers of each side hold wherever a block is entered, by block.
pub(super) type Constants = [Vec<BTreeMap<RegisterIndex, u64>>; 2];

struct Held;

impl Walk for Held {
    type State = BTreeMap<RegisterIndex, u64>;
    type Stop = Infallible;

    fn step(
        &mut self,
        state: &mut Self::State,
        _: (usize, usize),
        stmt: &Stmt,
    ) -> Result<Way, Infallible> {
        vlk_ir::ir::visit::for_each_write(stmt, |register| {
            state.remove(&register);
        });
        if let StmtKind::Assign {
            dest,
            value: Expr::Const(value, _),
            ..
        } = &stmt.kind
            && dest.width == 64
        {
            state.insert(dest.index, *value);
        }
        Ok(Way::On)
    }

    fn join(&self, known: &Self::State, other: &Self::State) -> Result<Self::State, Infallible> {
        let mut known = known.clone();
        known.retain(|register, value| other.get(register) == Some(value));
        Ok(known)
    }

    fn unwind(&self, _: &Self::State, after: &Self::State, call: &Stmt) -> Self::State {
        let mut state = after.clone();
        if let Some(Call { convention, .. }) = call.call() {
            for register in convention.clobbered() {
                state.remove(&register);
            }
        }
        state
    }
}

/// The constants the registers of `blocks` hold wherever a block is entered.
pub(super) fn constants_on_entry(
    blocks: &[Block],
    landing_pads: &[(u64, Vec<(u64, u64)>)],
) -> Vec<BTreeMap<RegisterIndex, u64>> {
    let index = vlk_ir::ir::cfg::index(blocks);
    let graph = Graph {
        blocks,
        landing_pads,
        index: &index,
    };
    let Ok(entries) = walk(&mut Held, graph, (0, 0), BTreeMap::new());
    entries.into_iter().map(Option::unwrap_or_default).collect()
}

/// The registers each block of `blocks` enters holding nothing to rely on,
/// on every path from the first block: what a call left in them, a register
/// it changes and no output takes, or, from the function's entry, `unset`;
/// none for a block no path reaches. A call that throws leaves no outputs, and the
/// landing pad finds the exception and its selector.
pub(super) fn left_on_entry(
    blocks: &[vlk_ir::ir::Block],
    landing_pads: &[(u64, Vec<(u64, u64)>)],
    unset: &BTreeSet<RegisterIndex>,
) -> Vec<BTreeSet<RegisterIndex>> {
    let index = vlk_ir::ir::cfg::index(blocks);
    let graph = Graph {
        blocks,
        landing_pads,
        index: &index,
    };
    let Ok(entries) = walk(&mut Left, graph, (0, 0), unset.clone());
    entries.into_iter().map(Option::unwrap_or_default).collect()
}

/// The state is the registers holding nothing to rely on.
struct Left;

impl Walk for Left {
    type State = BTreeSet<RegisterIndex>;
    type Stop = std::convert::Infallible;

    fn step(
        &mut self,
        left: &mut BTreeSet<RegisterIndex>,
        _: (usize, usize),
        stmt: &Stmt,
    ) -> Result<Way, Self::Stop> {
        leave(stmt, left);
        Ok(Way::On)
    }

    fn join(
        &self,
        known: &BTreeSet<RegisterIndex>,
        other: &BTreeSet<RegisterIndex>,
    ) -> Result<BTreeSet<RegisterIndex>, Self::Stop> {
        Ok(known & other)
    }

    fn unwind(
        &self,
        before: &BTreeSet<RegisterIndex>,
        _: &BTreeSet<RegisterIndex>,
        call: &Stmt,
    ) -> BTreeSet<RegisterIndex> {
        let mut thrown = before.clone();
        thrown.extend(call.call_clobbers());
        if let Some(call) = call.call() {
            thrown.extend(call.convention.clobbered());
        }
        thrown.remove(&vlk_ir::ir::EXCEPTION);
        thrown.remove(&vlk_ir::ir::SELECTOR);
        thrown
    }
}

/// How far past where the stack pointer was on entry a side places the stack pointer less
/// `offset`, where the side follows its frame addresses.
fn stack_origin(side: &Side, sp: RegisterIndex, offset: i64) -> Option<i64> {
    let frame = side.frame.as_ref()?;
    Some(frame.bases.get(&sp)? - offset)
}
