use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use rustc_hash::FxHashMap;

use super::dead_stores::Reread;
use super::side::{Kept, Layer, Place, Side, Writes, undefined_count};
use super::walk::{Graph, Walk, Way, walk};
use super::{Application, Assumption, Candidate, Compared, Shared};
use super::{entry, poison};
use crate::{BITS, MEMORY, Script, registers_read, shape};
use vlk_ir::ir::memory::{CallReach, MayWrite, call_reach, may_write, sp_offset};
use vlk_ir::ir::semantics::{case, case_taken};
use vlk_ir::ir::{Call, Cond, Expr, MachineInstruction, RegRef, Stmt, StmtKind};
use vlk_smt::smt::{Value, condition, constant, low};

pub(super) struct Edge {
    pub(super) target: usize,
    /// When the original side takes it.
    pub(super) path: String,
    pub(super) holds: Vec<String>,
    /// Each register of the original side, then of the rewritten side, and
    /// the memory, in these states.
    pub(super) exit: Vec<String>,
}

pub(super) struct Run {
    pub(super) script: Script,
    pub(super) assumed: Vec<String>,
    /// What the entry states meet on every path from the function's start.
    pub(super) facts: String,
    pub(super) edges: Vec<Edge>,
    /// What each obligation compares, and the assertion that it differs.
    pub(super) obligations: Vec<(String, String)>,
    pub(super) meetings: Vec<Meeting>,
}

/// Ends what an obligation compares of bytes of the frame, which nothing may read again.
pub(super) const FRAME_LEFT: &str = "leaves the frame otherwise, which may not be read again";

/// Ends what an obligation compares where the state found gives an operation the solver does
/// not model a value it does not have.
pub(super) const FREE_VALUE: &str = "with a value an unmodeled operation may not give";

/// Ends what an obligation compares of a register that the function may well give back.
pub(super) const UNFOLLOWED_RETURN: &str = "which the function may give back";
/// How the claim about a call ends where the walk relates the two sides' stack pointers in no
/// way.
pub(super) const UNRELATED_STACK: &str = "from stack pointers not known to be related";

/// Two assignments of one place, one on each side, whose values are other terms.
pub(super) struct Meeting {
    /// Its place among the pairs of assignments the block makes.
    pub(super) number: usize,
    /// The assertion that the values differ.
    pub(super) mismatch: String,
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
    registers: &[u16],
    shared: &Shared,
    script: &mut Script,
) -> String {
    let mut name = |side: usize, register: u16| {
        let name = shared[side]
            .get(&register)
            .cloned()
            .unwrap_or_else(|| format!("{}{register}", ["b", "a"][side]));
        script.declare(&name, BITS);
        name
    };
    let mut held = Vec::new();
    let mut own = BTreeSet::new();
    for &register in registers {
        if poison::is(register) {
            held.push(format!("(= {} {})", name(0, register), constant(0)));
            continue;
        }
        own.insert(register);
        let (before, after) = (name(0, register), name(1, register));
        if before != after {
            held.push(format!("(= {before} {after})"));
        }
    }
    let facts = entry::facts(application, &own);
    held.extend(
        facts
            .iter()
            .map(|fact| fact.term(|register| name(0, register))),
    );
    trust_all(script, application, &facts);
    format!("(and true {})", held.join(" "))
}

fn trust_all(script: &mut Script, application: &Application, facts: &[entry::Fact]) {
    for assumption in facts.iter().filter_map(|fact| fact.assumption(application)) {
        script.trust(assumption);
    }
}

/// The way into the function: what holds there, and each candidate, both in terms of the
/// entry symbols `r{index}`, which the two sides share.
pub(super) struct Start {
    pub(super) script: Script,
    pub(super) assumed: String,
    pub(super) holds: Vec<String>,
}

pub(super) fn start(application: &Application, candidates: &[Candidate]) -> Start {
    let mut script = Script::default();
    script.declare("m", MEMORY);
    let unshared = Rc::default();
    let layers = Rc::default();
    let target = (application.pointer_bits(), application.big_endian);
    let mut before = Side::new("r", &unshared, "m", target, &layers);
    let mut after = Side::new("r", &unshared, "m", target, &layers);
    let mut entered = BTreeSet::new();
    for (old, new) in candidates {
        registers_read(old, &mut entered);
        registers_read(new, &mut entered);
    }
    let facts = entry::facts(application, &entered);
    let held: Vec<String> = facts
        .iter()
        .map(|fact| fact.term(|register| before.term(&mut script, register)))
        .collect();
    trust_all(&mut script, application, &facts);
    let holds = candidates
        .iter()
        .map(|candidate| instantiate(&mut script, &mut before, &mut after, candidate))
        .collect();
    Start {
        script,
        assumed: format!("(and true {})", held.join(" ")),
        holds,
    }
}

pub(super) fn instantiate(
    script: &mut Script,
    before: &mut Side,
    after: &mut Side,
    (old, new): &Candidate,
) -> String {
    let old = before.read(script, old);
    let new = after.read(script, new);
    if old.term == new.term {
        return "true".to_owned();
    }
    script.define("Bool", format!("(= {} {})", old.term, new.term))
}

/// Whether two statements at one place are of one kind: a call may name the
/// destinations of its outputs differently on the two sides, leave outputs out on the
/// rewritten side, name its arguments on one side only, and push them on one side only,
/// the unwinding into a landing pad following each side's stack pointer. A switch may
/// leave out on the rewritten side where it goes for no case.
pub(super) fn same_kind(old: &Stmt, new: &Stmt) -> bool {
    fn kind(stmt: &Stmt) -> Stmt {
        let mut kind = stmt.clone();
        if let StmtKind::Call(Call {
            args,
            outputs,
            pushed_args,
            stack_depth,
            ..
        }) = &mut kind.kind
        {
            *args = None;
            *pushed_args = 0;
            *stack_depth = 0;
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
    shape(&original) == shape(&kind(new)) && keeps_outputs(old, new)
}

/// Whether the outputs of `new` are some of those of `old`, in their order.
pub(super) fn keeps_outputs(old: &Stmt, new: &Stmt) -> bool {
    let mut old = old.call_outputs().iter();
    new.call_outputs()
        .iter()
        .all(|output| old.any(|other| other.register == output.register))
}

/// A value a call hands its callee on each side, and the low bits the callee reads.
type Input = (Expr, Expr, u32);

/// The values two calls of one kind hand their callees, original side first, each with
/// the low bits the callee reads; and the registers whose values are compared so, as
/// an argument one side names and the other reads where the convention passes it.
/// An error for arguments that do not pair so: a different number named on each side,
/// or more named than travel in registers one each, unless those are the registers
/// themselves and what follows is loaded from the stack.
fn call_inputs(
    old: &Stmt,
    new: &Stmt,
    (sp, pointer_bits, big_endian): (u16, u32, bool),
    singles: &BTreeMap<u64, BTreeSet<(usize, u16)>>,
) -> Result<(Vec<Input>, Vec<u16>), &'static str> {
    let (
        Stmt {
            kind:
                StmtKind::Call(Call {
                    target,
                    through: old_through,
                    args: old_args,
                    convention,
                    ..
                }),
            ..
        },
        Stmt {
            kind:
                StmtKind::Call(Call {
                    through: new_through,
                    args: new_args,
                    ..
                }),
            ..
        },
    ) = (old, new)
    else {
        return Ok((Vec::new(), Vec::new()));
    };
    let mut inputs: Vec<Input> = old_through
        .iter()
        .zip(new_through)
        .map(|(old, new)| (old.clone(), new.clone(), 64))
        .collect();
    let named = match (old_args, new_args) {
        (Some(old), Some(new)) if old.len() == new.len() => {
            let singles = target.and_then(|target| singles.get(&target));
            inputs.extend(
                old.iter()
                    .zip(new)
                    .enumerate()
                    .map(|(position, (old, new))| {
                        let single = matches!(old, Expr::Reg { index, width: 64 }
                    if singles.is_some_and(|singles| singles.contains(&(position, *index))));
                        (old.clone(), new.clone(), if single { 32 } else { 64 })
                    }),
            );
            return Ok((inputs, Vec::new()));
        }
        (None, None) => return Ok((inputs, Vec::new())),
        (Some(_), Some(_)) => return Err("a call names another number of arguments"),
        (Some(named), None) | (None, Some(named)) => named,
    };
    let registers = convention.arguments();
    if named.len() > convention.register_arguments() {
        let unnaming = if old_args.is_some() { new } else { old };
        let Some(words) = stack_words(named, unnaming, (sp, pointer_bits, big_endian)) else {
            return Err("a call names arguments on one side only, past those in registers");
        };
        inputs.extend(words.into_iter().map(|(arg, read, bits)| {
            if old_args.is_some() {
                (arg, read, bits)
            } else {
                (read, arg, bits)
            }
        }));
        let paired = named.len().min(registers.len());
        return Ok((inputs, registers[..paired].to_vec()));
    }
    let mut paired = Vec::new();
    for (arg, &register) in named.iter().zip(registers) {
        let bits = match vlk_ir::ir::semantics::width(arg) {
            0 => pointer_bits,
            bits if bits <= pointer_bits => bits,
            _ => return Err("a call names arguments on one side only, wider than a register"),
        };
        let read = Expr::reg(register, 64);
        inputs.push(if old_args.is_some() {
            (arg.clone(), read, bits)
        } else {
            (read, arg.clone(), bits)
        });
        paired.push(register);
    }
    Ok((inputs, paired))
}

/// What a callee reads for each argument `named` of a call that `unnaming` makes without
/// naming any: every argument register, named as itself, and then the words the convention
/// places on the stack, named as loads. None where they are named otherwise, as a value of
/// two words or a floating-point one takes other places.
fn stack_words(
    named: &[Expr],
    unnaming: &Stmt,
    (sp, pointer_bits, big_endian): (u16, u32, bool),
) -> Option<Vec<Input>> {
    let StmtKind::Call(Call {
        kind, convention, ..
    }) = &unnaming.kind
    else {
        return None;
    };
    let pushed = match kind {
        vlk_types::types::CallKind::Invoke => convention.pushed_by_call(),
        vlk_types::types::CallKind::Tail => 0,
        vlk_types::types::CallKind::Syscall => return None,
    };
    let first = convention.stack_arguments()? - pushed - stack_depth(unnaming);
    let word = u8::try_from(pointer_bits / 8).ok()?;
    let registers = convention.arguments();
    let mut inputs = Vec::new();
    for (position, arg) in named.iter().enumerate() {
        inputs.push(match (registers.get(position), arg) {
            (Some(register), Expr::Reg { index, width })
                if index == register && u32::from(*width) <= pointer_bits =>
            {
                (arg.clone(), Expr::reg(*register, 64), u32::from(*width))
            }
            (None, Expr::Load { width, .. }) if *width == word || *width < word && !big_endian => {
                let past = i64::try_from(position - registers.len()).ok()? * i64::from(word);
                let read = Expr::Load {
                    addr: Box::new(Expr::bin(
                        vlk_ir::ir::BinOp::Add,
                        Expr::reg(sp, 64),
                        Expr::number((first + past) as u64),
                    )),
                    width: *width,
                    signed: false,
                };
                (arg.clone(), read, u32::from(*width) * 8)
            }
            _ => return None,
        });
    }
    Some(inputs)
}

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
pub(super) fn same(before: &Side, after: &Side, old: &Value, new: &Value) -> bool {
    old.term == new.term && old.defined == new.defined && before.defined == after.defined
}

pub(super) fn differs(
    path: &str,
    before: &Side,
    after: &Side,
    old: &Value,
    new: &Value,
    bits: u32,
    undefined: Option<&str>,
) -> String {
    let compared = |term: &str| match undefined {
        Some(undefined) => format!("(bvand {} (bvnot {undefined}))", low(term, bits)),
        None => low(term, bits),
    };
    format!(
        "(and {path} {} {} (or (not {}) (not {}) (not (= {} {}))))",
        before.defined,
        old.defined,
        after.defined,
        new.defined,
        compared(&old.term),
        compared(&new.term)
    )
}

/// That the rewritten side, defined wherever the original is, is defined
/// where `path` leaves the block; none when nothing can make it undefined
/// that the original's definedness does not.
fn undefined_after(path: &str, before: &Side, after: &Side) -> Option<String> {
    (after.defined != "true" && after.defined != before.defined)
        .then(|| format!("(and {path} {} (not {}))", before.defined, after.defined))
}

/// Compares what the stores each side made alone, at `stored`, leave in memory, which both
/// sides had alike before them: they leave the same where every byte either side wrote is
/// the same, but for those of the frame that the rewritten side does not read again. Both
/// sides go on with one memory, and the rewritten one defined where the original is.
fn compare_memory(
    script: &mut Script,
    path: &str,
    before: &mut Side,
    after: &mut Side,
    stored: &[Place],
    left: impl Fn(usize) -> Option<String>,
) -> Vec<(String, String)> {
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
                obligations.push((
                    what,
                    format!("(and {path} {} (not (= {old} {new})))", before.defined),
                ));
            }
        }
        after.memory.clone_from(&before.memory);
    }
    if let Some(undefined) = undefined_after(path, before, after) {
        obligations.push((
            "the rewritten side is defined where its stores are compared".to_owned(),
            undefined,
        ));
    }
    after.defined.clone_from(&before.defined);
    obligations
}

/// That each of `stores`, at the places `stored`, that `reaches` tells is outside the frame
/// shares no byte with one it tells is to the function's own frame: that memory is new when the
/// function starts, so that no address it takes from elsewhere points there.
fn frame_apart(
    stores: &[(usize, usize, &Stmt)],
    stored: &[Place],
    pointer_bits: u32,
    reaches: impl Fn(&(usize, usize, &Stmt)) -> Option<bool>,
) -> String {
    let places = |own: bool| -> BTreeSet<(&str, u8)> {
        let stores = stores.iter().zip(stored);
        stores
            .filter(|(store, _)| reaches(store) == Some(own))
            .map(|(_, place)| place.span())
            .collect()
    };
    let frame = places(true);
    let mut apart = Vec::new();
    for (address, width) in places(false) {
        for (slot, bytes) in &frame {
            for (from, to, past) in [(address, *slot, *bytes), (*slot, address, width)] {
                let distance = format!("(bvsub {from} {to})");
                apart.push(format!(
                    "(bvuge {} {})",
                    vlk_smt::smt::wrapped(&distance, pointer_bits),
                    constant(u64::from(past))
                ));
            }
        }
    }
    format!("(and true {})", apart.join(" "))
}

/// That a store at `place`, the address `addr` of `side`, reaches no loaded section, where
/// it is to the frame.
fn frame_outside(
    script: &mut Script,
    side: &Side,
    addr: &Expr,
    place: &Place,
    loaded: &[(u64, u64)],
) -> Option<String> {
    if loaded.is_empty() || side.frame.as_ref()?.offset(addr).is_none() {
        return None;
    }
    script.trust(Assumption::StackOutsideSections);
    let (address, width) = place.span();
    Some(outside_loaded(address, width, loaded, side.pointer_bits))
}

/// That a store of the original at `place`, the address `addr` of `side`, reaches none of
/// the bytes `own` past the stack pointer on entry, where the address is not of the frame.
fn arguments_apart(
    script: &mut Script,
    side: &Side,
    addr: &Expr,
    place: &Place,
    (start, end): (i64, i64),
) -> Option<String> {
    if !side.frame.as_ref()?.outside(addr) {
        return None;
    }
    let (_, (entered, _)) = side.stacks.as_ref()?;
    let (address, width) = place.span();
    script.trust(Assumption::OwnArguments);
    let distance = format!("(bvsub {address} {entered})");
    Some(outside_loaded(
        &distance,
        width,
        &[(start as u64, end as u64)],
        side.pointer_bits,
    ))
}

/// That none of the `width` bytes from `address` lies in a range of `loaded`: the first
/// byte is not among the addresses, which wrap at `pointer_bits`, from `width - 1` before a range's
/// start up to its end.
fn outside_loaded(address: &str, width: u8, loaded: &[(u64, u64)], pointer_bits: u32) -> String {
    let reach = u64::from(width) - 1;
    let outside: Vec<String> = loaded
        .iter()
        .map(|&(start, end)| {
            let past = format!("(bvsub {address} {})", constant(start.wrapping_sub(reach)));
            format!(
                "(bvuge {} {})",
                vlk_smt::smt::wrapped(&past, pointer_bits),
                constant(end - start + reach)
            )
        })
        .collect();
    format!("(and true {})", outside.join(" "))
}

/// Runs both sides of block `index`, stating on entry the candidates it keeps and on each
/// way out those the block it leads to keeps.
pub(super) fn run(
    application: &Application,
    index: usize,
    (blocks, reread): (&FxHashMap<u64, usize>, &OnceCell<Option<Reread>>),
    (candidates, kept): (&[Candidate], &[BTreeSet<usize>]),
    registers: &[u16],
    shared: &Shared,
    (left, met): (&BTreeSet<u16>, &BTreeSet<usize>),
) -> Result<Run, &'static str> {
    let masked = &poison::masked(registers);
    let old = &application.before[index].stmts;
    let new = &application.after[index].stmts;
    let pointer_bits = application.pointer_bits() as u8;
    let mut script = Script::default();
    script.declare("m", MEMORY);
    for &register in registers {
        script.declare(&format!("b{register}"), BITS);
        script.declare(&format!("a{register}"), BITS);
    }
    let layers = Rc::default();
    let target = (application.pointer_bits(), application.big_endian);
    let [before, after] = shared.clone().map(Rc::new);
    let mut before = Side::new("b", &before, "m", target, &layers);
    let mut after = Side::new("a", &after, "m", target, &layers);
    after.arguments = Rc::new(application.variable_arguments.clone());
    for (side, entries) in [&mut before, &mut after]
        .into_iter()
        .zip(&application.frame_addresses)
    {
        side.frame = entries.as_ref().map(|entries| entries[index].clone());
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
    let mut facts = vec!["true".to_owned()];
    let (sp, entries) = &application.stack_entries;
    let entered: Vec<Option<String>> = [&mut before, &mut after]
        .into_iter()
        .zip(entries)
        .map(|(side, entries)| {
            let offset = (*entries.get(index)?)?;
            Some(format!(
                "(bvsub {} {})",
                side.term(&mut script, *sp),
                constant(offset as u64)
            ))
        })
        .collect();
    let related = if let [Some(old), Some(new)] = &entered[..] {
        facts.push(format!("(= {old} {new})"));
        true
    } else {
        false
    };
    let stack = entry::stack_facts(application, *sp);
    trust_all(&mut script, application, &stack);
    for entered in entered.iter().flatten() {
        facts.extend(stack.iter().map(|fact| fact.term(|_| entered.clone())));
    }
    let facts = format!("(and {})", facts.join(" "));
    if let [Some(old), Some(new)] = &entered[..] {
        for side in [&mut before, &mut after] {
            side.stacks = Some(((*sp, pointer_bits), (old.clone(), new.clone())));
        }
    }
    let target = |address: u64| {
        blocks
            .get(&address)
            .copied()
            .ok_or("a branch leaves the blocks")
    };
    let mut edges: Vec<(usize, String, Side, Side)> = Vec::new();
    let mut obligations = Vec::new();
    let mut meetings = Meetings {
        met,
        count: 0,
        open: Vec::new(),
    };
    let mut path = "true".to_owned();
    let (mut next_old, mut next_new) = (0, 0);
    let mut ended = false;
    // What calls leave in registers they change and no output takes, on
    // the original side: any value. Those the block enters with are left so
    // on every path to it.
    let mut left_by_calls: BTreeSet<String> = left
        .iter()
        .map(|&register| before.term(&mut script, register))
        .collect();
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
            &mut script,
            &mut before,
            &mut after,
            &old[next_old..at_old],
            &new[next_new..at_new],
            (&mut left_by_calls, &path, &mut meetings),
            (masked, *sp, &application.loaded, application.own_arguments),
        )?;
        if alone {
            let stores: Vec<(usize, usize, &Stmt)> =
                [(0, old, next_old..at_old), (1, new, next_new..at_new)]
                    .into_iter()
                    .flat_map(|(side, stmts, range)| range.map(move |at| (side, at, &stmts[at])))
                    .filter(|(.., stmt)| matches!(stmt.kind, StmtKind::Store { .. }))
                    .collect();
            if before.memory != after.memory
                && let Some(reread) = reread.get_or_init(|| Reread::of(application))
            {
                let apart = frame_apart(&stores, &stored, before.pointer_bits, |store| {
                    reread.reaches(application, store, index)
                });
                before.assume(&mut script, &apart);
                after.assume(&mut script, &apart);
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
            obligations.extend(compare_memory(
                &mut script,
                &path,
                &mut before,
                &mut after,
                &stored,
                left,
            ));
            for assumption in trusted.into_inner() {
                script.trust(assumption);
            }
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
        let what = format!("{old_stmt:?} became {new_stmt:?}");
        let compare = |script: &mut Script,
                       before: &mut Side,
                       after: &mut Side,
                       old: &Expr,
                       new: &Expr,
                       bits: u32,
                       handed_on: bool,
                       obligations: &mut Vec<(String, String)>|
         -> (Value, Value) {
            let undefined = handed_on
                .then(|| poison::mask(script, before, (old, bits), masked, &[]))
                .flatten();
            if undefined.is_some() {
                script.trust(Assumption::UndefinedApart);
            }
            let old = before.evaluate(script, old, &[]);
            let new = after.evaluate(script, new, &[]);
            if !same(before, after, &old, &new) {
                obligations.push((
                    what.clone(),
                    differs(&path, before, after, &old, &new, bits, undefined.as_deref()),
                ));
            }
            (old, new)
        };
        match (old_stmt, new_stmt) {
            (
                Stmt {
                    kind:
                        StmtKind::Store {
                            addr, value, width, ..
                        },
                    ..
                },
                Stmt {
                    kind:
                        StmtKind::Store {
                            addr: new_addr,
                            value: new_value,
                            ..
                        },
                    ..
                },
            ) => {
                let places = {
                    let [a, b] = [(&mut before, addr), (&mut after, new_addr)]
                        .map(|(side, addr)| side.evaluate(&mut script, addr, &[]).term);
                    [
                        before.place(&mut script, addr, &a, *width),
                        after.place(&mut script, new_addr, &b, *width),
                    ]
                };
                if places[0].apart(&places[1]) {
                    unpaired = true;
                    (next_old, next_new) = (at_old, at_new);
                    continue;
                }
                let (a, b) = compare(
                    &mut script,
                    &mut before,
                    &mut after,
                    addr,
                    new_addr,
                    application.pointer_bits(),
                    false,
                    &mut obligations,
                );
                let (v, w) = compare(
                    &mut script,
                    &mut before,
                    &mut after,
                    value,
                    new_value,
                    u32::from(*width) * 8,
                    false,
                    &mut obligations,
                );
                before.assume(&mut script, &a.defined);
                before.assume(&mut script, &v.defined);
                after.assume(&mut script, &b.defined);
                after.assume(&mut script, &w.defined);
                if let Some(outside) =
                    frame_outside(&mut script, &before, addr, &places[0], &application.loaded)
                {
                    before.assume(&mut script, &outside);
                    after.assume(&mut script, &outside);
                }
                if let Some(apart) = application
                    .own_arguments
                    .and_then(|own| arguments_apart(&mut script, &before, addr, &places[0], own))
                {
                    before.assume(&mut script, &apart);
                    after.assume(&mut script, &apart);
                }
                // The obligations above make the rewritten store write the original's bytes,
                // so both sides go on with one memory, as they enter each block with one.
                before.store(&mut script, &places[0], &v.term);
                after.memory.clone_from(&before.memory);
            }
            (
                Stmt {
                    kind:
                        StmtKind::Brif {
                            cond,
                            width,
                            lhs,
                            rhs,
                            target: address,
                            ..
                        },
                    ..
                },
                Stmt {
                    kind:
                        StmtKind::Brif {
                            cond: new_cond,
                            width: new_width,
                            lhs: new_lhs,
                            rhs: new_rhs,
                            ..
                        },
                    ..
                },
            ) => {
                let old = truth(&mut script, &mut before, *cond, *width, lhs, rhs);
                let new = truth(
                    &mut script,
                    &mut after,
                    *new_cond,
                    *new_width,
                    new_lhs,
                    new_rhs,
                );
                if !same(&before, &after, &old, &new) {
                    obligations.push((
                        what.clone(),
                        format!(
                            "(and {path} {} {} (or (not {}) (not {}) (not (= {} {}))))",
                            before.defined,
                            old.defined,
                            after.defined,
                            new.defined,
                            old.term,
                            new.term
                        ),
                    ));
                }
                before.assume(&mut script, &old.defined);
                after.assume(&mut script, &new.defined);
                let taken = script.define("Bool", format!("(and {path} {})", old.term));
                edges.push((target(*address)?, taken, before.clone(), after.clone()));
                path = script.define("Bool", format!("(and {path} (not {}))", old.term));
            }
            (
                Stmt {
                    kind:
                        StmtKind::Br {
                            target: address, ..
                        },
                    ..
                },
                Stmt {
                    kind: StmtKind::Br { .. },
                    ..
                },
            ) => {
                edges.push((
                    target(*address)?,
                    path.clone(),
                    before.clone(),
                    after.clone(),
                ));
                ended = true;
            }
            (
                Stmt {
                    kind:
                        StmtKind::Switch {
                            width,
                            index,
                            cases,
                            default,
                            ..
                        },
                    ..
                },
                Stmt {
                    kind:
                        StmtKind::Switch {
                            index: new_index,
                            default: new_default,
                            ..
                        },
                    ..
                },
            ) => {
                let tests = |script: &mut Script, before: &mut Side, chosen: &Expr| {
                    let Expr::Const(number, _) = chosen else {
                        return None;
                    };
                    let way = case_taken(*number, *width, cases, *default)?;
                    let old = before.evaluate(script, &index.clone().low(*width), &[]);
                    let is =
                        |number| format!("(= {} {})", old.term, constant(case(number, *width)));
                    let mut goes = vec!["false".to_owned()];
                    goes.extend(
                        cases
                            .iter()
                            .filter(|(_, target)| *target == way)
                            .map(|(number, _)| is(*number)),
                    );
                    if *default == Some(way) {
                        let others = cases.iter().map(|(number, _)| is(*number));
                        let others: Vec<String> = others.collect();
                        goes.push(format!("(not (or false {}))", others.join(" ")));
                    }
                    Some((old, goes))
                };
                let [old_index, new_index] = [index, new_index].map(|it| it.clone().low(*width));
                let old = if let Some((old, goes)) = tests(&mut script, &mut before, &new_index) {
                    // A rewritten side that goes one way needs no more than that the original
                    // goes there.
                    obligations.push((
                        what.clone(),
                        format!(
                            "(and {path} {} {} (not (or {})))",
                            before.defined,
                            old.defined,
                            goes.join(" ")
                        ),
                    ));
                    old
                } else {
                    let (old, new) = compare(
                        &mut script,
                        &mut before,
                        &mut after,
                        &old_index,
                        &new_index,
                        64,
                        false,
                        &mut obligations,
                    );
                    after.assume(&mut script, &new.defined);
                    old
                };
                before.assume(&mut script, &old.defined);
                let mut others = Vec::new();
                for (number, address) in cases {
                    let test = format!("(= {} {})", old.term, constant(case(*number, *width)));
                    let taken = script.define("Bool", format!("(and {path} {test})"));
                    edges.push((target(*address)?, taken, before.clone(), after.clone()));
                    others.push(format!("(not {test})"));
                }
                if let Some(address) = default {
                    let taken = script.define("Bool", format!("(and {path} {})", others.join(" ")));
                    if new_default.is_some() {
                        edges.push((target(*address)?, taken, before.clone(), after.clone()));
                    } else {
                        obligations.push((
                            format!("{what}: the index is one of its cases"),
                            format!("(and {taken} {})", before.defined),
                        ));
                    }
                }
                ended = true;
            }
            (
                Stmt {
                    kind: StmtKind::Ret { value, .. },
                    ..
                },
                Stmt {
                    kind:
                        StmtKind::Ret {
                            value: new_value, ..
                        },
                    ..
                },
            ) => {
                if let Some(bits) = application.returned {
                    compare(
                        &mut script,
                        &mut before,
                        &mut after,
                        value,
                        new_value,
                        bits,
                        true,
                        &mut obligations,
                    );
                } else if let Some(undefined) = undefined_after(&path, &before, &after) {
                    obligations.push((what.clone(), undefined));
                }
                if application.addressed_saves {
                    script.trust(Assumption::UnaddressedSaves);
                }
                if !application.own_return.is_empty() {
                    script.trust(Assumption::OwnReturn);
                }
                for (&register, &(bits, compared)) in &application.compared {
                    let held = Expr::reg(register, 64);
                    let first = obligations.len();
                    compare(
                        &mut script,
                        &mut before,
                        &mut after,
                        &held,
                        &held,
                        bits,
                        true,
                        &mut obligations,
                    );
                    let why = match compared {
                        Compared::Changed => "which the function changes",
                        Compared::Read => "which a caller reads",
                        Compared::Unfollowed => UNFOLLOWED_RETURN,
                    };
                    for (compared, _) in &mut obligations[first..] {
                        *compared = format!("{what}: register {register}, {why}");
                    }
                }
                ended = true;
            }
            (
                Stmt {
                    kind: StmtKind::ExceptionReturn,
                    ..
                },
                Stmt {
                    kind: StmtKind::ExceptionReturn,
                    ..
                },
            ) => {
                if let Some(undefined) = undefined_after(&path, &before, &after) {
                    obligations.push((what.clone(), undefined));
                }
                script.trust(Assumption::ResumedRegisters);
                ended = true;
            }
            (
                Stmt {
                    kind: StmtKind::Trap(_),
                    ..
                },
                Stmt {
                    kind: StmtKind::Trap(_),
                    ..
                },
            ) => {
                obligations.push((
                    what.clone(),
                    format!("(and {path} {} (not {}))", before.defined, after.defined),
                ));
                ended = true;
            }
            (
                Stmt {
                    kind: StmtKind::Call(_),
                    ..
                },
                Stmt {
                    kind: StmtKind::Call(_),
                    ..
                },
            ) => {
                let (inputs, paired) = call_inputs(
                    old_stmt,
                    new_stmt,
                    (
                        application.stack_entries.0,
                        u32::from(pointer_bits),
                        application.big_endian,
                    ),
                    &application.single_arguments,
                )?;
                if paired.is_empty()
                    && inputs
                        .iter()
                        .any(|(old, new, bits)| *bits < 64 && old != new)
                {
                    script.trust(Assumption::SingleArgument);
                }
                // Where one side names the arguments, the other hands on whole registers.
                if !paired.is_empty() && inputs.iter().any(|(.., bits)| *bits < pointer_bits.into())
                {
                    script.trust(Assumption::NarrowArgument);
                }
                for (old, new, bits) in &inputs {
                    let (a, b) = compare(
                        &mut script,
                        &mut before,
                        &mut after,
                        old,
                        new,
                        *bits,
                        true,
                        &mut obligations,
                    );
                    before.assume(&mut script, &a.defined);
                    after.assume(&mut script, &b.defined);
                }
                // Both sides enter the callee with one stack pointer: where it stands,
                // less how much lower the call records it was made, as settling the
                // frame records it.
                let depth = (stack_depth(old_stmt), stack_depth(new_stmt));
                let stack = application.stack_entries.0;
                let entering = |side: &mut Side, script: &mut Script, depth: i64| {
                    format!(
                        "(bvsub {} {})",
                        side.term(script, stack),
                        constant(depth as u64)
                    )
                };
                let old = entering(&mut before, &mut script, depth.0);
                let new = entering(&mut after, &mut script, depth.1);
                if old != new {
                    let mut entered =
                        format!("{what}: the stack pointer the callee is entered with");
                    if !related && depth.0 == depth.1 {
                        entered = format!("{entered}, {UNRELATED_STACK}");
                    }
                    obligations.push((
                        entered,
                        format!("(and {path} {} (not (= {old} {new})))", before.defined),
                    ));
                }
                // Both sides make one call, and the callee reads what the original says
                // it reads: a pass may name a register anew, as one the call goes through,
                // without changing what the callee takes.
                let mut read: BTreeSet<u16> = old_stmt.unnamed_call_reads().into_iter().collect();
                // An argument one side names is compared with the register the other
                // side's call reads it from, above.
                read.retain(|register| !paired.contains(register));
                let more = [old_stmt, new_stmt]
                    .into_iter()
                    .filter_map(Stmt::call)
                    .any(|call| call.args.is_some() && call.may_pass_more());
                if more {
                    script.trust(Assumption::PassedByScratch);
                }
                // A callee whose summary takes no result address does not
                // read the register that would carry one.
                if let StmtKind::Call(Call {
                    target: Some(target),
                    args: Some(_),
                    convention,
                    ..
                }) = &old_stmt.kind
                    && application.without_result_address.contains(target)
                    && let Some(address) = convention.indirect_result()
                    && read.remove(&address)
                {
                    script.trust(Assumption::NoResultAddress);
                }
                // Scratch a call passes by in a register it reads unnamed is
                // not what it reads, as `split_variables` takes it.
                if let Some(scratch) = application
                    .scratch_reads
                    .get(&(application.before[index].start, at_old))
                {
                    let vectors = match &old_stmt.kind {
                        StmtKind::Call(Call { convention, .. }) => convention.float_arguments(),
                        _ => &[],
                    };
                    read.retain(|register| {
                        let passed_by = scratch.contains(register);
                        if passed_by {
                            script.trust(if vectors.contains(register) {
                                Assumption::VectorScratch
                            } else {
                                Assumption::PassedByScratch
                            });
                        }
                        !passed_by
                    });
                }
                for register in read {
                    let undefined = poison::mask(
                        &mut script,
                        &mut before,
                        (&Expr::reg(register, 64), 64),
                        masked,
                        &[],
                    );
                    let old = before.term(&mut script, register);
                    let new = after.term(&mut script, register);
                    if old != new {
                        let (old, new) = match undefined {
                            Some(undefined) => {
                                script.trust(Assumption::UndefinedApart);
                                (
                                    format!("(bvand {old} (bvnot {undefined}))"),
                                    format!("(bvand {new} (bvnot {undefined}))"),
                                )
                            }
                            None => (old, new),
                        };
                        let bits = old_stmt
                            .call()
                            .map_or(u64::MAX, |call| call.convention.unnamed_bits(register));
                        let (old, new) = if bits == u64::MAX {
                            (old, new)
                        } else {
                            let bits = constant(bits);
                            (
                                format!("(bvand {old} {bits})"),
                                format!("(bvand {new} {bits})"),
                            )
                        };
                        obligations.push((
                            format!("{what}: register {register} read by the callee"),
                            format!("(and {path} {} (not (= {old} {new})))", before.defined),
                        ));
                    }
                }
                let changed = old_stmt.call_clobbers();
                let mut fresh: BTreeMap<u16, String> = changed
                    .iter()
                    .map(|&register| (register, script.havoc(BITS)))
                    .collect();
                if let StmtKind::Call(Call {
                    target: Some(target),
                    ..
                }) = &old_stmt.kind
                    && application.narrow_results.contains(target)
                    && let Some(primary) = old_stmt.primary_call_output()
                    && let Some(value) = fresh.get_mut(&primary.register)
                {
                    let low = script.havoc("(_ BitVec 32)");
                    script.trust(Assumption::NarrowCallee);
                    *value = script.define(BITS, format!("((_ zero_extend 32) {low})"));
                }
                if let Some(extension) = application.result_extensions.of(old_stmt)
                    && let Some(primary) = old_stmt.primary_call_output()
                    && let Some(value) = fresh.get_mut(&primary.register)
                {
                    *value = script.define(BITS, entry::extended(value, extension));
                    script.trust(Assumption::ExtendedResult);
                }
                // A changed register an output takes leaves its value in the
                // output's destination alone, as the passes read a call: the
                // register itself keeps what it held. One whose output only the rewritten
                // side leaves out holds nothing to rely on there, unless the callee
                // preserves it.
                let [routed, kept] = [old_stmt, new_stmt].map(|stmt| -> BTreeSet<u16> {
                    stmt.call_outputs()
                        .iter()
                        .map(|output| output.register)
                        .collect()
                });
                let dropped: BTreeMap<u16, String> = routed
                    .difference(&kept)
                    .filter(|register| fresh.contains_key(register))
                    .map(|&register| (register, script.havoc(BITS)))
                    .collect();
                // A call that throws leaves no outputs: the landing pads it unwinds to
                // start with what it changed, the exception and its selector, and the
                // stack pointer as it was at the call, less the arguments pushed for it.
                let Stmt {
                    kind: StmtKind::Call(Call { convention, .. }),
                    ..
                } = old_stmt
                else {
                    unreachable!("a call");
                };
                let pads: Vec<u64> = super::walk::unwinds(
                    &application.before,
                    &application.landing_pads,
                    index,
                    old_stmt,
                )
                .collect();
                let unwound =
                    (!pads.is_empty()).then(|| [before.registers.clone(), after.registers.clone()]);
                for (side, stmt) in [(&mut before, old_stmt), (&mut after, new_stmt)] {
                    let outputs: Vec<(RegRef, String)> = stmt
                        .call_outputs()
                        .iter()
                        .map(|output| {
                            let value = fresh
                                .get(&output.register)
                                .cloned()
                                .unwrap_or_else(|| side.term(&mut script, output.register));
                            (output.dest, value)
                        })
                        .collect();
                    for (&register, term) in &fresh {
                        if !routed.contains(&register) {
                            side.registers.insert(register, term.clone());
                            left_by_calls.insert(term.clone());
                        }
                    }
                    for (dest, value) in outputs {
                        side.set(dest, &value);
                    }
                }
                after.registers.extend(dropped);
                let written = fresh.keys().copied().chain(
                    old_stmt
                        .call_outputs()
                        .iter()
                        .chain(new_stmt.call_outputs())
                        .map(|output| output.dest.index),
                );
                for register in written.filter(|register| masked.contains(register)) {
                    poison::set(&mut before, &mut after, register, &constant(0));
                }
                // A callee reaches a slot only from its own stack pointer: it reads every
                // slot where it may read all the frame, and writes those below its stack
                // pointer plus what the convention lets it.
                if let Some(separated) = &application.separated {
                    let reach = |side: usize, at: usize| {
                        separated.reaches[side]
                            .get(&(index, at))
                            .copied()
                            .ok_or("a callee may write any memory")
                    };
                    let reaches = [reach(0, at_old)?, reach(1, at_new)?];
                    let entire = reaches.contains(&CallReach::Entry);
                    // Both sides make one call, from where the original has its stack
                    // pointer: a pass describes the frame anew, as settling it does, but
                    // does not move where the callee runs. The callee writes the same
                    // slots alike on both sides.
                    let at = separated.calls_at.get(&(index, at_old)).copied();
                    let written = super::slots::written(&separated.slots, reaches[0], at);
                    if entire || more {
                        // Up to where its listed arguments end, the callee reads those alone.
                        let listed = |slot| !entire && at.is_some() && written.contains(&slot);
                        for slot in separated.slots.iter().filter(|slot| !listed(*slot)) {
                            let old = before.term(&mut script, slot.register);
                            let new = after.term(&mut script, slot.register);
                            if old != new {
                                obligations.push((
                                    format!("{what}: {}", super::slots::UNSEEN_STACK_READ),
                                    format!(
                                        "(and {path} {} (not (= {} {})))",
                                        before.defined,
                                        low(&old, u32::from(slot.width) * 8),
                                        low(&new, u32::from(slot.width) * 8)
                                    ),
                                ));
                            }
                        }
                    }
                    for slot in written {
                        let term = script.havoc(BITS);
                        let dest = RegRef {
                            index: slot.register,
                            width: slot.width * 8,
                        };
                        before.set(dest, &term);
                        after.set(dest, &term);
                    }
                    for slot in &separated.slots {
                        if masked.contains(&slot.register) {
                            poison::set(&mut before, &mut after, slot.register, &constant(0));
                        }
                    }
                }
                let memory = script.havoc(MEMORY);
                // The stack pointer, what each side takes from it for the place the
                // callee may write below: where the call was made, which a settled
                // frame records, or where the function entered; and how far past that
                // the frame is kept.
                let first = || {
                    let frame = before.frame.as_ref().filter(|_| application.calls_first)?;
                    frame.kept_past(old_stmt, *sp).then_some(*sp)
                };
                let owned = application
                    .private_frame
                    .or(application.unseen_frame)
                    .or_else(first)
                    .and_then(|sp| {
                        match call_reach(old_stmt, application.convention, |addr| {
                            sp_offset(addr, sp)
                        })? {
                            CallReach::Stack { past, kept } => {
                                let depth = (stack_depth(old_stmt), stack_depth(new_stmt));
                                let kept = Kept::Past {
                                    bound: past + depth.0,
                                    gap: (kept.0 + depth.0, kept.1 + depth.0),
                                };
                                Some((sp, depth, kept))
                            }
                            CallReach::Entry => {
                                let frames = application.frames.as_ref()?;
                                match (frames.before[index][at_old], frames.after[index][at_new]) {
                                    (Some(old), Some(new)) => Some((
                                        sp,
                                        (old, new),
                                        Kept::Past {
                                            bound: 0,
                                            gap: (0, 0),
                                        },
                                    )),
                                    _ => None,
                                }
                            }
                        }
                    });
                // The callee may write from the stack pointer to past its stack arguments, but
                // what its convention keeps. A pass may move one side's stack pointer, so a
                // byte is kept only where both sides place it so.
                if let Some((sp, (old_offset, new_offset), owned)) = owned {
                    script.trust(Assumption::KeptFrame);
                    let entry = |term: String, offset: i64| {
                        if offset == 0 {
                            term
                        } else {
                            format!("(bvsub {term} {})", constant(offset as u64))
                        }
                    };
                    let stack = (
                        entry(before.term(&mut script, sp), old_offset),
                        entry(after.term(&mut script, sp), new_offset),
                    );
                    before.layers.borrow_mut().push(Layer {
                        memory: memory.clone(),
                        inner: before.memory.clone(),
                        writes: Some(Writes::Keeps {
                            sp: (sp, pointer_bits),
                            stack,
                            origin: [
                                stack_origin(&before, sp, old_offset),
                                stack_origin(&after, sp, new_offset),
                            ],
                            kept: owned,
                        }),
                        stored: None,
                    });
                }
                before.memory.clone_from(&memory);
                after.memory = memory;
                if let Some([old_registers, new_registers]) = unwound {
                    // A summary says what a callee changes until it returns. The unwinder
                    // restores only what the convention has callees preserve.
                    for &register in convention.clobbered() {
                        fresh.entry(register).or_insert_with(|| script.havoc(BITS));
                    }
                    let thrown = [vlk_ir::ir::EXCEPTION, vlk_ir::ir::SELECTOR]
                        .map(|register| (register, script.havoc(BITS)));
                    let mut unwinding = [before.clone(), after.clone()];
                    for ((side, registers), stmt) in unwinding
                        .iter_mut()
                        .zip([old_registers, new_registers])
                        .zip([old_stmt, new_stmt])
                    {
                        side.registers = registers;
                        for (&register, term) in
                            fresh.iter().chain(thrown.iter().map(|(r, t)| (r, t)))
                        {
                            if register != *sp {
                                side.registers.insert(register, term.clone());
                            }
                        }
                        side.follow_frame(stmt, *sp);
                        if let Some(frame) = &mut side.frame {
                            frame.unwind(*convention, *sp);
                        }
                        // The unwinder takes the arguments pushed for the call off the
                        // stack before it enters the landing pad.
                        if let StmtKind::Call(Call { pushed_args, .. }) = &stmt.kind
                            && *pushed_args != 0
                        {
                            let stack = Expr::reg(*sp, pointer_bits);
                            side.assign(
                                &mut script,
                                RegRef {
                                    index: *sp,
                                    width: pointer_bits,
                                },
                                &Expr::bin(
                                    vlk_ir::ir::BinOp::Add,
                                    stack,
                                    Expr::number(*pushed_args),
                                ),
                                &[],
                            );
                        }
                    }
                    let [mut old_side, mut new_side] = unwinding;
                    // The original finds nothing it relies on in what the unwinder loses.
                    let lost = fresh.keys().map(|&register| (register, u64::MAX));
                    let given = thrown.iter().map(|&(register, _)| (register, 0));
                    for (register, undefined) in lost.chain(given) {
                        if masked.contains(&register) {
                            let undefined = constant(undefined);
                            poison::set(&mut old_side, &mut new_side, register, &undefined);
                        }
                    }
                    let throws = script.havoc("Bool");
                    for pad in pads {
                        let taken = script.define("Bool", format!("(and {path} {throws})"));
                        edges.push((
                            target(pad).map_err(|_| "exceptions unwind outside the blocks")?,
                            taken,
                            old_side.clone(),
                            new_side.clone(),
                        ));
                    }
                    path = script.define("Bool", format!("(and {path} (not {throws}))"));
                }
            }
            (
                Stmt {
                    kind:
                        StmtKind::Machine {
                            inputs, outputs, ..
                        },
                    ..
                },
                Stmt {
                    kind:
                        StmtKind::Machine {
                            inputs: new_inputs, ..
                        },
                    ..
                },
            ) => {
                let mut given = Vec::new();
                for (old, new) in inputs.iter().zip(new_inputs) {
                    let (a, b) = compare(
                        &mut script,
                        &mut before,
                        &mut after,
                        old,
                        new,
                        64,
                        false,
                        &mut obligations,
                    );
                    before.assume(&mut script, &a.defined);
                    after.assume(&mut script, &b.defined);
                    given.push(a.term);
                }
                for output in outputs {
                    let term = script.havoc(BITS);
                    before.set(*output, &term);
                    after.set(*output, &term);
                    if masked.contains(&output.index) {
                        poison::set(&mut before, &mut after, output.index, &constant(0));
                    }
                }
                // The inputs are the same on both sides, so both go on with one memory.
                match may_write(old_stmt) {
                    MayWrite::Nothing => {}
                    MayWrite::Bytes(addr, bytes) => {
                        let place = before.place(&mut script, addr, &given[0], bytes);
                        let memory = script.havoc(MEMORY);
                        before.change(&place, memory);
                        after.memory.clone_from(&before.memory);
                    }
                    MayWrite::Anything => {
                        let memory = script.havoc(MEMORY);
                        // The frame is kept below where each side's stack pointer
                        // was on entry.
                        if let Some(sp) = application.private_frame
                            && let Some(frames) = &application.frames
                            && let (Some(old_offset), Some(new_offset)) =
                                (frames.before[index][at_old], frames.after[index][at_new])
                            && vlk_ir::ir::memory::memory_ordering_barrier(old_stmt)
                        {
                            let stack = (
                                format!(
                                    "(bvsub {} {})",
                                    before.term(&mut script, sp),
                                    constant(old_offset as u64)
                                ),
                                format!(
                                    "(bvsub {} {})",
                                    after.term(&mut script, sp),
                                    constant(new_offset as u64)
                                ),
                            );
                            before.layers.borrow_mut().push(Layer {
                                memory: memory.clone(),
                                inner: before.memory.clone(),
                                writes: Some(Writes::Keeps {
                                    sp: (sp, pointer_bits),
                                    stack,
                                    origin: [
                                        stack_origin(&before, sp, old_offset),
                                        stack_origin(&after, sp, new_offset),
                                    ],
                                    kept: Kept::Below,
                                }),
                                stored: None,
                            });
                        }
                        before.memory.clone_from(&memory);
                        after.memory = memory;
                    }
                }
            }
            (
                Stmt {
                    kind: StmtKind::BrifFlags { .. },
                    ..
                },
                _,
            ) => return Err("a branch on flags"),
            (
                Stmt {
                    kind: StmtKind::BrIndirect { .. },
                    ..
                },
                _,
            ) => return Err("an indirect branch"),
            (
                Stmt {
                    kind: StmtKind::Unsupported { .. },
                    ..
                },
                _,
            ) => return Err("an unsupported statement"),
            _ => unreachable!("statements of one shape are of one kind"),
        }
        before.follow_frame(old_stmt, *sp);
        after.follow_frame(new_stmt, *sp);
        (next_old, next_new) = (at_old + 1, at_new + 1);
        if ended {
            break;
        }
    }
    if !ended {
        if index + 1 < application.before.len() {
            edges.push((index + 1, path, before, after));
        } else if let Some(undefined) = undefined_after(&path, &before, &after) {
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
                format!("(and {path} {})", before.defined),
            ));
        }
        goes_on
    });
    for (target, path, before, after) in &edges {
        if let Some(undefined) = undefined_after(path, before, after) {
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
            let mut exit: Vec<String> = Vec::with_capacity(2 * registers.len() + 1);
            for side in [&mut before, &mut after] {
                for &register in registers {
                    exit.push(side.term(&mut script, register));
                }
            }
            exit.push(before.memory.clone());
            let path = format!("(and {path} {})", before.defined);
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

/// Each candidate in these states, by its number: empty for one not in `kept`, which a
/// block it does not start does not state.
fn stated(
    script: &mut Script,
    before: &mut Side,
    after: &mut Side,
    candidates: &[Candidate],
    kept: &BTreeSet<usize>,
) -> Vec<String> {
    candidates
        .iter()
        .enumerate()
        .map(|(number, candidate)| {
            if kept.contains(&number) {
                instantiate(script, before, after, candidate)
            } else {
                String::new()
            }
        })
        .collect()
}

/// The registers left out of the comparison, the stack pointer, the memory the program loads,
/// and where the function's own arguments lie.
type Known<'a> = (&'a BTreeSet<u16>, u16, &'a [(u64, u64)], Option<(i64, i64)>);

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
    (left_by_calls, path, meetings): (&mut BTreeSet<String>, &str, &mut Meetings),
    (masked, sp, loaded, own): Known<'_>,
) -> Result<Vec<Place>, &'static str> {
    let mut stored = Vec::new();
    let mut read: FxHashMap<(Option<u64>, MachineInstruction), Vec<Vec<String>>> =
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
    let mut given: Vec<(Key, Vec<String>)> = Vec::new();
    for wanted in old.iter().filter_map(key) {
        let count = undefined_count(wanted.2);
        if count > 0 && once(old, wanted) && once(new, wanted) {
            given.push((wanted, (0..count).map(|_| script.havoc(BITS)).collect()));
        }
    }
    let names = |stmt: &Stmt| -> Vec<String> {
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
            if through_copies(old, position, value).is_some() {
                return 0;
            }
        }
        undefined_count(value)
    };
    let old_free: Vec<usize> = old.iter().map(|stmt| free(stmt, true)).collect();
    let new_free: Vec<usize> = new.iter().map(|stmt| free(stmt, false)).collect();
    let mut shared_old: Vec<Vec<String>> = vec![Vec::new(); old.len()];
    let mut shared_new: Vec<Vec<String>> = vec![Vec::new(); new.len()];
    let total: usize = old_free.iter().sum();
    if total > 0 && total == new_free.iter().sum::<usize>() {
        let values: Vec<String> = (0..total).map(|_| script.havoc(BITS)).collect();
        for (free, shared) in [(&old_free, &mut shared_old), (&new_free, &mut shared_new)] {
            let mut next = values.iter();
            for (count, names) in free.iter().zip(shared.iter_mut()) {
                names.extend(next.by_ref().take(*count).cloned());
            }
        }
    }
    // What each place is assigned on the original side, in order.
    let mut assigned: BTreeMap<(Option<u64>, u16, u8), Vec<String>> = BTreeMap::new();
    let mut chosen: Vec<(&Expr, Vec<String>)> = Vec::new();
    // What the original's undefined values took, which the rewritten side may take too.
    let mut undefined_terms: BTreeSet<String> = BTreeSet::new();
    for (position, stmt) in old.iter().enumerate() {
        if let StmtKind::Machine {
            instruction,
            outputs,
            ..
        } = &stmt.kind
        {
            let terms: Vec<String> = outputs.iter().map(|_| script.havoc(BITS)).collect();
            for (output, term) in outputs.iter().zip(&terms) {
                before.set(*output, term);
                if masked.contains(&output.index) {
                    poison::set(before, after, output.index, &constant(0));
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
                after.assume(script, &outside);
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
                let terms: Vec<String> = holes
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
                            own[first].clone()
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
                let term = undefined.unwrap_or_else(|| constant(0));
                poison::set(before, after, dest.index, &term);
            }
            if !masked.contains(&dest.index) {
                let term = before.term(script, dest.index);
                let place = (stmt.at, dest.index, dest.width);
                assigned.entry(place).or_default().push(term);
            }
        }
    }
    let mut seen: BTreeMap<(Option<u64>, u16, u8), usize> = BTreeMap::new();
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
            for (output, term) in outputs.iter().zip(&terms) {
                after.set(*output, term);
            }
            after.follow_frame(stmt, sp);
            continue;
        }
        if matches!(&stmt.kind, StmtKind::Store { .. }) {
            let (place, outside) = store_alone(script, after, stmt, loaded, None)?;
            if let Some(outside) = outside {
                before.assume(script, &outside);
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
                before.assume(script, &apart);
                after.assume(script, &apart);
            }
            after.assign(script, *dest, value, &terms);
            let place = (stmt.at, dest.index, dest.width);
            let nth = seen.entry(place).or_default();
            if let Some(old) = assigned.get(&place).and_then(|terms| terms.get(*nth)) {
                let number = meetings.count;
                meetings.count += 1;
                let new = after.term(script, dest.index);
                if meetings.met.contains(&number) {
                    after.registers.insert(dest.index, old.clone());
                } else if new != *old {
                    let mismatch = format!(
                        "(and {path} {} {} (not (= {old} {new})))",
                        before.defined, after.defined
                    );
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
fn take(script: &mut Script, term: String, unknown: [&mut BTreeSet<String>; 2]) -> String {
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
) -> Result<(Place, Option<String>), &'static str> {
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
        side.assume(script, &value.defined);
        value.term
    });
    let place = side.place(script, addr, &address, *width);
    let outside = frame_outside(script, side, addr, &place, loaded);
    if let Some(outside) = &outside {
        side.assume(script, outside);
    }
    if let Some(apart) = own.and_then(|own| arguments_apart(script, side, addr, &place, own)) {
        side.assume(script, &apart);
    }
    side.store(script, &place, &value);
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
pub(super) fn through_copies(old: &[Stmt], position: usize, new: &Expr) -> Option<Vec<u16>> {
    /// A register's value, read in the registers' values when it was set, with the
    /// registers it reads once those are replaced in turn.
    struct Binding<'a> {
        value: &'a Expr,
        values: Rc<Values<'a>>,
        reads: Rc<BTreeSet<u16>>,
    }
    type Values<'a> = BTreeMap<u16, Rc<Binding<'a>>>;
    fn reads(expr: &Expr, values: &Values, out: &mut BTreeSet<u16>) {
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
        holes: &mut Vec<u16>,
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
        (
            Expr::Select {
                cond: a, width: at, ..
            },
            Expr::Select {
                cond: b, width: bt, ..
            },
        ) => (a, at) == (b, bt),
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
) -> Value {
    let a = side.evaluate(script, lhs, &[]);
    let b = side.evaluate(script, rhs, &[]);
    let bits = u32::from(width);
    Value {
        term: condition(cond, &a.term, &b.term, bits),
        defined: format!("(and {} {})", a.defined, b.defined),
    }
}

/// The registers `left` holding nothing to rely on after `stmt`, of those before it.
fn leave(stmt: &Stmt, left: &mut BTreeSet<u16>) {
    for register in vlk_ir::ir::visit::statement_writes(stmt) {
        left.remove(&register);
    }
    if matches!(&stmt.kind, StmtKind::Call(_)) {
        let routed: BTreeSet<u16> = stmt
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
            .filter(|register| super::dead_stores::enters_meaningless(convention, **register)),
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

/// The registers each block of `blocks` enters holding nothing to rely on,
/// on every path from the first block: what a call left in them, a register
/// it changes and no output takes, or, from the function's entry, `unset`;
/// none for a block no path reaches. A call that throws leaves no outputs, and the
/// landing pad finds the exception and its selector.
pub(super) fn left_on_entry(
    blocks: &[vlk_ir::ir::Block],
    landing_pads: &[(u64, Vec<(u64, u64)>)],
    unset: &BTreeSet<u16>,
) -> Vec<BTreeSet<u16>> {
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
    type State = BTreeSet<u16>;
    type Stop = std::convert::Infallible;

    fn step(
        &mut self,
        left: &mut BTreeSet<u16>,
        _: (usize, usize),
        stmt: &Stmt,
    ) -> Result<Way, Self::Stop> {
        leave(stmt, left);
        Ok(Way::On)
    }

    fn join(
        &self,
        known: &BTreeSet<u16>,
        other: &BTreeSet<u16>,
    ) -> Result<BTreeSet<u16>, Self::Stop> {
        Ok(known & other)
    }

    fn unwind(&self, before: &BTreeSet<u16>, _: &BTreeSet<u16>, call: &Stmt) -> BTreeSet<u16> {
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
fn stack_origin(side: &Side, sp: u16, offset: i64) -> Option<i64> {
    let frame = side.frame.as_ref()?;
    Some(frame.bases.get(&sp)? - offset)
}

/// How far below the stack pointer a call was made, where the frame is settled.
fn stack_depth(stmt: &Stmt) -> i64 {
    match &stmt.kind {
        StmtKind::Call(Call { stack_depth, .. }) => *stack_depth as i64,
        _ => 0,
    }
}
