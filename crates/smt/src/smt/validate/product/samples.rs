//! Concrete runs from one allowed start state break candidate equations before the
//! solver is asked, sparing slow counterexample queries. A run stops where the model
//! leaves a choice open, such as a division by zero.

use rustc_hash::FxHashMap;
use std::collections::{BTreeMap, BTreeSet};

use vlk_ir::ir::semantics::{fold, holds, mask, operand_width, scalar, sign_extend};
use vlk_ir::ir::{Block, Expr, Operation, RegRef, Stmt};

use super::{Application, Candidate, NARROW_STACK};
use crate::smt::validate::modeled;

const RUNS: u64 = 16;
const STEPS: usize = 40_000;

pub(super) fn broken(application: &Application, candidates: &[Candidate]) -> Vec<BTreeSet<usize>> {
    if !runnable(application) {
        return vec![BTreeSet::new(); application.before.len()];
    }
    let followed = followed(candidates);
    let mut watch = Watch::new(application.before.len(), candidates, &followed);
    for seed in 0..RUNS {
        if let Some(start) = starting(application, seed) {
            sample(application, &mut watch, seed, start);
        }
    }
    for (seed, start) in (RUNS..).zip(overlapping(application)) {
        sample(application, &mut watch, seed, start);
    }
    watch
        .kept
        .iter()
        .map(|kept| {
            let kept: BTreeSet<usize> = kept.iter().copied().collect();
            (0..candidates.len())
                .filter(|&number| followed[number] && !kept.contains(&number))
                .collect()
        })
        .collect()
}

/// The most times a run that takes every way enters one block.
const ENTRIES: u64 = 2;

/// The candidates, besides those `broken`, that runs taking every way out of each block
/// break. Such a state keeps what the blocks before it compute but not what the branches
/// taken say, so a candidate broken here may hold in every run of the function; those that
/// read a register such a branch compares are left alone.
pub(super) fn turned(
    application: &Application,
    candidates: &[Candidate],
    broken: &[BTreeSet<usize>],
) -> Vec<BTreeSet<usize>> {
    let blocks = application.before.len();
    if !runnable(application) {
        return vec![BTreeSet::new(); blocks];
    }
    let mut watch = Watch::new(blocks, candidates, &followed(candidates));
    for (kept, broken) in watch.kept.iter_mut().zip(broken) {
        kept.retain(|number| !broken.contains(number));
    }
    let before = watch.kept.clone();
    let index = vlk_ir::ir::cfg::index(&application.before);
    let successors = vlk_ir::ir::cfg::block_successors(&application.before);
    let extended = &application.result_extensions;
    let compared: Vec<[BTreeSet<u16>; 2]> = application
        .before
        .iter()
        .zip(&application.after)
        .map(|(old, new)| [old, new].map(compared))
        .collect();
    for seed in 0..RUNS {
        let Some(start) = starting(application, seed) else {
            break;
        };
        let mut entries = vec![0; blocks];
        let mut pending = vec![(0, [start.clone(), start], <[BTreeSet<u16>; 2]>::default())];
        while let Some((block, states, turned)) = pending.pop() {
            let [old, new] = &states;
            if entries[block] >= ENTRIES || !meets_facts(application, block, old, new) {
                continue;
            }
            entries[block] += 1;
            watch.enter(block, seed, [old, new], &turned);
            let key = [seed, block as u64, entries[block]];
            let both = [&application.before[block], &application.after[block]];
            let leaving = |way: Option<usize>| {
                let [mut old, mut new] = states.clone();
                let mut memories = Vec::new();
                let record = Calls::Record(&mut memories);
                let a = run(&mut old, both[0], &index, key, extended, record, way)?;
                let find = Calls::Find(&memories);
                let b = run(&mut new, both[1], &index, key, extended, find, way)?;
                Some(([a, b].map(|exit| exit.unwrap_or(block + 1)), [old, new]))
            };
            let taken = if successors[block].len() > 1 {
                leaving(None).map(|(exits, _)| exits)
            } else {
                None
            };
            let mut after = turned;
            for (side, stmts) in after.iter_mut().zip(both) {
                carry(&stmts.stmts, side);
            }
            for &next in &successors[block] {
                if entries[next] >= ENTRIES {
                    continue;
                }
                let Some((exits, states)) = leaving(Some(next)) else {
                    continue;
                };
                if exits != [next; 2] {
                    continue;
                }
                let mut turned = after.clone();
                if taken.is_some_and(|taken| taken != [next; 2]) {
                    for (side, compared) in turned.iter_mut().zip(&compared[block]) {
                        side.extend(compared);
                    }
                }
                pending.push((next, states, turned));
            }
        }
    }
    before
        .into_iter()
        .zip(watch.kept)
        .map(|(before, kept)| {
            let kept: BTreeSet<usize> = kept.into_iter().collect();
            before
                .into_iter()
                .filter(|number| !kept.contains(number))
                .collect()
        })
        .collect()
}

/// The registers the branches of `block` compare, and those their values come from in it.
fn compared(block: &Block) -> BTreeSet<u16> {
    let mut read = BTreeSet::new();
    for stmt in block.stmts.iter().rev() {
        match stmt {
            Stmt::Brif { lhs, rhs, .. } => {
                crate::smt::validate::registers_read(lhs, &mut read);
                crate::smt::validate::registers_read(rhs, &mut read);
            }
            Stmt::Switch { index, .. } => {
                crate::smt::validate::registers_read(index, &mut read);
            }
            Stmt::Assign { dest, value, .. } if read.contains(&dest.index) => {
                crate::smt::validate::registers_read(value, &mut read);
            }
            _ => {}
        }
    }
    read
}

/// Moves `held` past `stmts`: a register set from one among them joins them, and one set
/// from others leaves them.
fn carry(stmts: &[Stmt], held: &mut BTreeSet<u16>) {
    for stmt in stmts {
        if let Stmt::Assign { dest, value, .. } = stmt {
            let mut read = BTreeSet::new();
            crate::smt::validate::registers_read(value, &mut read);
            if read.is_disjoint(held) {
                held.remove(&dest.index);
            } else {
                held.insert(dest.index);
            }
        }
        for register in stmt.call_clobbers() {
            held.remove(&register);
        }
        for output in stmt.call_outputs() {
            held.remove(&output.dest.index);
        }
    }
}

/// The candidates a run follows: not those of the masks of undefined bits.
pub(super) fn followed(candidates: &[Candidate]) -> Vec<bool> {
    candidates
        .iter()
        .map(|(old, new)| {
            !applies_undefined(old) && !applies_undefined(new) && !super::poison::reads_mask(old)
        })
        .collect()
}

/// Whether the rewritten side has no undefined value and every call of it
/// changes and sets the registers the original's in its place does. A run gives
/// a call's outputs by the registers they come from and a machine statement's by
/// their places, so a rewrite may move them to other registers.
pub(super) fn runnable(application: &Application) -> bool {
    let calls = |block: &Block| -> Vec<_> {
        block
            .stmts
            .iter()
            .filter_map(|stmt| match stmt {
                Stmt::Call { .. } => Some((
                    stmt.call_clobbers(),
                    stmt.call_outputs()
                        .iter()
                        .map(|output| output.register)
                        .collect(),
                    0,
                )),
                Stmt::Machine { outputs, .. } => Some((Vec::new(), Vec::new(), outputs.len())),
                _ => None,
            })
            .collect()
    };
    application.before.len() == application.after.len()
        && application
            .before
            .iter()
            .zip(&application.after)
            .all(|(old, new)| {
                old.start == new.start
                    && calls(old) == calls(new)
                    && !new
                        .stmts
                        .iter()
                        .flat_map(Stmt::operands)
                        .any(applies_undefined)
            })
}

fn applies_undefined(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Apply {
            op: Operation::Undefined,
            ..
        }
    ) || vlk_ir::ir::visit::children(expr)
        .into_iter()
        .any(applies_undefined)
}

/// A value that `parts` fix: the same wherever they are the same.
fn chosen(parts: &[u64]) -> u64 {
    let mut state = 0x9e37_79b9_7f4a_7c15_u64;
    for &part in parts {
        state = (state ^ part).wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        state = z ^ (z >> 31);
    }
    state
}

#[derive(Clone)]
pub(super) struct State {
    /// The run, whose two lowest bits say whether registers and memory hold
    /// small values where nothing was written.
    seed: u64,
    registers: FxHashMap<u16, u64>,
    /// The bytes written; any other holds `fill`, or else what `chosen` gives its address.
    memory: FxHashMap<u64, u8>,
    fill: Option<u8>,
    /// The constant data, which no store changes.
    constants: std::rc::Rc<BTreeMap<u64, u8>>,
    big_endian: bool,
}

impl State {
    fn register(&self, index: u16) -> u64 {
        self.registers.get(&index).copied().unwrap_or_else(|| {
            let value = chosen(&[self.seed, 1, u64::from(index)]);
            if self.seed & 1 == 1 {
                value % 64
            } else {
                value
            }
        })
    }

    fn load(&self, address: u64, width: u8) -> u64 {
        (0..u64::from(width)).fold(0, |value, byte| {
            let at = address.wrapping_add(byte);
            let held = self
                .constants
                .get(&at)
                .or_else(|| self.memory.get(&at))
                .copied()
                .or(self.fill)
                .unwrap_or_else(|| {
                    let value = chosen(&[self.seed, 2, at]) as u8;
                    // A small value in each aligned eight bytes.
                    match (self.seed & 2 == 2, at % 8) {
                        (false, _) => value,
                        (true, 0) => value % 64,
                        (true, _) => 0,
                    }
                });
            value | (u64::from(held) << (8 * self.place(byte, width)))
        })
    }

    fn store(&mut self, address: u64, value: u64, width: u8) {
        for byte in 0..u64::from(width) {
            let place = self.place(byte, width);
            let at = address.wrapping_add(byte);
            if !self.constants.contains_key(&at) {
                self.memory.insert(at, (value >> (8 * place)) as u8);
            }
        }
    }

    /// Which byte of a value of `width` bytes the one `byte` past its
    /// address holds, the least significant being 0.
    fn place(&self, byte: u64, width: u8) -> u64 {
        if self.big_endian {
            u64::from(width) - 1 - byte
        } else {
            byte
        }
    }

    /// The value of `expr`, each undefined value it applies being what
    /// `undefined` gives next; none where the model gives no one value.
    fn evaluate(&self, expr: &Expr, undefined: &mut dyn FnMut() -> u64) -> Option<u64> {
        Some(match expr {
            Expr::Const(value) => *value,
            Expr::Reg { index, width } => self.register(*index) & mask(u32::from(*width)),
            Expr::Load {
                addr,
                width,
                signed,
            } => {
                let loaded = self.load(self.evaluate(addr, undefined)?, *width);
                if *signed {
                    sign_extend(loaded, u32::from(*width) * 8) as u64
                } else {
                    loaded
                }
            }
            Expr::SignExtend { value, width } => {
                sign_extend(self.evaluate(value, undefined)?, u32::from(*width) * 8) as u64
            }
            Expr::Bin { op, lhs, rhs } => scalar(
                *op,
                self.evaluate(lhs, undefined)?,
                self.evaluate(rhs, undefined)?,
                operand_width(lhs, rhs),
            )?,
            Expr::Select {
                cond,
                lhs,
                rhs,
                then,
                els,
            } => {
                let a = self.evaluate(lhs, undefined)?;
                let b = self.evaluate(rhs, undefined)?;
                if holds(*cond, a, b, operand_width(lhs, rhs)) {
                    self.evaluate(then, undefined)?
                } else {
                    self.evaluate(els, undefined)?
                }
            }
            Expr::Apply {
                op: Operation::Undefined,
                ..
            } => undefined(),
            Expr::Apply { op, args } => {
                let values = args
                    .iter()
                    .map(|arg| self.evaluate(arg, undefined))
                    .collect::<Option<Vec<u64>>>()?;
                if modeled(*op) {
                    fold(*op, &values)?
                } else {
                    let mut parts: Vec<u64> = format!("{op:?}").bytes().map(u64::from).collect();
                    parts.extend(values);
                    chosen(&parts)
                }
            }
        })
    }
}

/// The candidates no run has broken at each block, and the registers they read, whose
/// values are looked up once for all of them.
struct Watch<'a> {
    candidates: &'a [Candidate],
    registers: Vec<u16>,
    /// The places in `registers` of those each candidate reads on each side, and whether
    /// it reads memory.
    reads: Vec<([Vec<usize>; 2], bool)>,
    kept: Vec<Vec<usize>>,
    /// The run that last entered each block, and the registers' values on each side then.
    entered: Vec<Option<(u64, [Vec<u64>; 2])>>,
}

impl<'a> Watch<'a> {
    fn new(blocks: usize, candidates: &'a [Candidate], followed: &[bool]) -> Self {
        let read = |expr: &Expr| {
            let mut read = BTreeSet::new();
            crate::smt::validate::registers_read(expr, &mut read);
            read
        };
        let sides: Vec<[BTreeSet<u16>; 2]> = candidates
            .iter()
            .map(|(old, new)| [read(old), read(new)])
            .collect();
        let registers: Vec<u16> = sides
            .iter()
            .flatten()
            .flatten()
            .copied()
            .collect::<BTreeSet<u16>>()
            .into_iter()
            .collect();
        let place = |register: &u16| registers.binary_search(register).expect("a register read");
        let reads = sides
            .iter()
            .zip(candidates)
            .map(|(sides, (old, new))| {
                (
                    sides
                        .each_ref()
                        .map(|side| side.iter().map(place).collect()),
                    super::candidates::loads(old) || super::candidates::loads(new),
                )
            })
            .collect();
        let kept: Vec<usize> = (0..candidates.len())
            .filter(|&number| followed[number])
            .collect();
        Self {
            candidates,
            registers,
            reads,
            kept: vec![kept; blocks],
            entered: vec![None; blocks],
        }
    }

    /// Takes out of those kept at `block` the candidates that run `seed` breaks on entering
    /// it with `old` and `new`. One that reads no memory and only registers that hold what
    /// they held when the run last entered the block holds as it did then. One that reads a
    /// register among those `turned` of its side is not judged.
    fn enter(
        &mut self,
        block: usize,
        seed: u64,
        [old, new]: [&State; 2],
        turned: &[BTreeSet<u16>; 2],
    ) {
        let values =
            [old, new].map(|side| self.registers.iter().map(|&at| side.register(at)).collect());
        let last = self.entered[block].take().filter(|(run, _)| *run == seed);
        let mut none = || chosen(&[seed, 3]);
        let (candidates, reads) = (self.candidates, &self.reads);
        let turned = turned.each_ref().map(|side| {
            let place = |register| self.registers.binary_search(register).ok();
            side.iter().filter_map(place).collect::<BTreeSet<usize>>()
        });
        self.kept[block].retain(|&number| {
            let (places, loads) = &reads[number];
            if (0..2).any(|side| places[side].iter().any(|at| turned[side].contains(at))) {
                return true;
            }
            if let Some((_, last)) = &last
                && !loads
                && (0..2).all(|side| {
                    let (now, then): (&Vec<u64>, &Vec<u64>) = (&values[side], &last[side]);
                    places[side].iter().all(|&place| now[place] == then[place])
                })
            {
                return true;
            }
            let (old_expr, new_expr) = &candidates[number];
            if let (Expr::Reg { width: a, .. }, Expr::Reg { width: b, .. }) = (old_expr, new_expr) {
                return values[0][places[0][0]] & mask(u32::from(*a))
                    == values[1][places[1][0]] & mask(u32::from(*b));
            }
            match (
                old.evaluate(old_expr, &mut none),
                new.evaluate(new_expr, &mut none),
            ) {
                (Some(a), Some(b)) => a == b,
                _ => true,
            }
        });
        self.entered[block] = Some((seed, values));
    }
}

fn sample(application: &Application, watch: &mut Watch, seed: u64, start: State) {
    let index = vlk_ir::ir::cfg::index(&application.before);
    let (mut old, mut new) = (start.clone(), start);
    let mut block = 0;
    let mut steps = 0;
    let mut visits: BTreeMap<usize, u64> = BTreeMap::new();
    loop {
        if !meets_facts(application, block, &old, &new) {
            return;
        }
        watch.enter(block, seed, [&old, &new], &Default::default());
        let visit = visits.entry(block).or_default();
        *visit += 1;
        let key = [seed, block as u64, *visit];
        let (before, after) = (&application.before[block], &application.after[block]);
        steps += before.stmts.len() + after.stmts.len();
        if steps > STEPS {
            return;
        }
        let mut memories = Vec::new();
        let extended = &application.result_extensions;
        let old_exit = run(
            &mut old,
            before,
            &index,
            key,
            extended,
            Calls::Record(&mut memories),
            None,
        );
        let new_exit = run(
            &mut new,
            after,
            &index,
            key,
            extended,
            Calls::Find(&memories),
            None,
        );
        match (old_exit, new_exit) {
            (Some(a), Some(b)) if a == b => {
                let next = a.unwrap_or(block + 1);
                if next >= application.before.len() {
                    return;
                }
                block = next;
            }
            _ => return,
        }
    }
}

/// Each side's state in z3's `values` of a block's entry symbols, `shared` naming those of
/// the registers both sides hold alike; none where memory has a form not read here.
pub(super) fn modelled(
    application: &Application,
    shared: &super::Shared,
    values: &str,
    seed: u64,
) -> Option<[State; 2]> {
    use crate::smt::validate::integer::{Sexp, parse};
    let parsed = parse(values)?;
    let [Sexp::List(pairs)] = parsed.as_slice() else {
        return None;
    };
    let mut named: FxHashMap<&str, &Sexp> = FxHashMap::default();
    for pair in pairs {
        if let Sexp::List(pair) = pair
            && let [Sexp::Atom(name), value] = pair.as_slice()
        {
            named.insert(name, value);
        }
    }
    let mut memory = FxHashMap::default();
    let mut fill = None;
    if let Some(&array) = named.get("m") {
        let mut array = array;
        loop {
            match array {
                Sexp::List(items) => match items.as_slice() {
                    [Sexp::Atom(store), inner, at, value] if store == "store" => {
                        let (at, value) = (number(at)?, number(value)?);
                        memory.entry(at).or_insert(value as u8);
                        array = inner;
                    }
                    [Sexp::List(head), value]
                        if head.first() == Some(&Sexp::Atom("as".to_owned())) =>
                    {
                        fill = Some(number(value)? as u8);
                        break;
                    }
                    _ => return None,
                },
                Sexp::Atom(_) => return None,
            }
        }
    }
    let state = |prefix: &str, shared: &BTreeMap<u16, String>| -> Option<State> {
        let mut registers = FxHashMap::default();
        for (&name, value) in &named {
            if let Some(register) = name.strip_prefix(prefix).and_then(|rest| rest.parse().ok()) {
                registers.insert(register, number(value)?);
            }
        }
        for (&register, name) in shared {
            if let Some(value) = named.get(name.as_str()) {
                registers.insert(register, number(value)?);
            }
        }
        Some(State {
            seed,
            registers,
            memory: memory.clone(),
            fill,
            constants: std::rc::Rc::new(application.constant_reads.clone()),
            big_endian: application.big_endian,
        })
    };
    Some([state("b", &shared[0])?, state("a", &shared[1])?])
}

/// The value z3 prints as `value`, a bit-vector of at most 64 bits.
fn number(value: &crate::smt::validate::integer::Sexp) -> Option<u64> {
    use crate::smt::validate::integer::Sexp;
    match value {
        Sexp::Atom(text) => {
            if let Some(hex) = text.strip_prefix("#x") {
                u64::from_str_radix(hex, 16).ok()
            } else if let Some(binary) = text.strip_prefix("#b") {
                u64::from_str_radix(binary, 2).ok()
            } else {
                None
            }
        }
        Sexp::List(items) => match items.as_slice() {
            [Sexp::Atom(under), Sexp::Atom(value), _] if under == "_" => {
                value.strip_prefix("bv")?.parse().ok()
            }
            _ => None,
        },
    }
}

/// Runs both sides on from `states` entering `block`, the states of a model of the query of
/// an edge from it, and takes out of each block's `invariants` the candidates they break
/// there. Each such state is one the solver could have given for the edge it takes, as it
/// keeps the invariants left where it starts and the facts of the blocks it enters. The run
/// stops at a block where it breaks none, past the first, where it may break a candidate it
/// does not follow, or whose facts it does not meet; where the function returns; and after
/// so many steps.
pub(super) fn propagate(
    application: &Application,
    candidates: &[Candidate],
    followed: &[bool],
    states: [State; 2],
    mut block: usize,
    invariants: &mut [BTreeSet<usize>],
) -> bool {
    let index = vlk_ir::ir::cfg::index(&application.before);
    let [mut old, mut new] = states;
    let seed = old.seed;
    // A model gives only the constants its query reads, and the query only the
    // invariants its candidates need, so the state may break one of the source's
    // others: from there it could break candidates a run from the invariants never
    // does.
    if !meets_facts(application, block, &old, &new)
        || !holds_all(candidates, followed, &invariants[block], &old, &new, seed)
    {
        return false;
    }
    let mut steps = 0;
    let mut visits: BTreeMap<usize, u64> = BTreeMap::new();
    let mut weakened = false;
    for step in 0.. {
        let visit = visits.entry(block).or_default();
        *visit += 1;
        let key = [seed, block as u64, *visit];
        let (before, after) = (&application.before[block], &application.after[block]);
        steps += before.stmts.len() + after.stmts.len();
        if steps > STEPS {
            break;
        }
        let mut memories = Vec::new();
        let extended = &application.result_extensions;
        let old_exit = run(
            &mut old,
            before,
            &index,
            key,
            extended,
            Calls::Record(&mut memories),
            None,
        );
        let new_exit = run(
            &mut new,
            after,
            &index,
            key,
            extended,
            Calls::Find(&memories),
            None,
        );
        let next = match (old_exit, new_exit) {
            (Some(a), Some(b)) if a == b => a.unwrap_or(block + 1),
            _ => break,
        };
        if next >= application.before.len() {
            break;
        }
        block = next;
        if !meets_facts(application, block, &old, &new) {
            break;
        }
        let mut none = || chosen(&[seed, 3]);
        // The candidates the state breaks, and whether it keeps the rest: a state that may
        // break one not followed is run no farther.
        let mut kept = true;
        let broken: Vec<usize> = invariants[block]
            .iter()
            .copied()
            .filter(|&number| {
                let (old_expr, new_expr) = &candidates[number];
                if !followed[number] {
                    kept = false;
                    return false;
                }
                match (
                    old.evaluate(old_expr, &mut none),
                    new.evaluate(new_expr, &mut none),
                ) {
                    (Some(a), Some(b)) => a != b,
                    _ => {
                        kept = false;
                        false
                    }
                }
            })
            .collect();
        let last = !kept || (broken.is_empty() && step > 0);
        for number in broken {
            invariants[block].remove(&number);
            weakened = true;
        }
        if last {
            break;
        }
    }
    weakened
}

/// Whether both sides' states entering `block` meet the facts its queries take of every
/// state there, as `run::run` states them: each side's stack pointer that far from one
/// value on entry, in the narrow stack's range and aligned as on entry. A state that does
/// not is none a query could give, and breaks no candidate.
/// Whether the states keep every candidate in `invariants`, each one a run follows.
fn holds_all(
    candidates: &[Candidate],
    followed: &[bool],
    invariants: &BTreeSet<usize>,
    old: &State,
    new: &State,
    seed: u64,
) -> bool {
    let mut none = || chosen(&[seed, 3]);
    invariants.iter().all(|&number| {
        let (old_expr, new_expr) = &candidates[number];
        followed[number]
            && matches!(
                (old.evaluate(old_expr, &mut none), new.evaluate(new_expr, &mut none)),
                (Some(a), Some(b)) if a == b
            )
    })
}

fn meets_facts(application: &Application, block: usize, old: &State, new: &State) -> bool {
    let (sp, entries) = &application.stack_entries;
    let entered: Vec<Option<u64>> = [old, new]
        .into_iter()
        .zip(entries)
        .map(|(state, entries)| {
            let offset = (*entries.get(block)?)?;
            Some(state.register(*sp).wrapping_sub(offset as u64))
        })
        .collect();
    if let [Some(old), Some(new)] = entered[..]
        && old != new
    {
        return false;
    }
    entered.into_iter().flatten().all(|entered| {
        application
            .narrow_stack
            .is_none_or(|_| (NARROW_STACK.0..=NARROW_STACK.1).contains(&entered))
            && application
                .entry_alignment
                .is_none_or(|(register, alignment)| {
                    register != *sp || entered & (alignment.modulus - 1) == alignment.residue
                })
    })
}

/// The distances apart that the pointers of the starts in `overlapping` are.
const OVERLAPS: [i64; 7] = [0, 8, 16, 32, -8, -16, -32];

/// How far above the deepest stack pointer of the frame the pointers of the starts in
/// `overlapping` that reach into it are.
const INTO_FRAME: [u64; 4] = [0, 4, 8, 16];

/// The most pointers whose pairs `overlapping` starts with.
const POINTERS: usize = 4;

/// Starts in which two of the registers the function reads memory through from their
/// entry values point near each other or at one place, or one points into the frame
/// where nothing keeps it out. A function may be passed
/// overlapping buffers, and a candidate that holds only while they are apart, such as a
/// byte one buffer holds being kept by the stores to another, is broken by running such
/// a start instead of by a query that must find them overlapping through every store.
fn overlapping(application: &Application) -> Vec<State> {
    let pointers = pointers(application);
    // A register the entry facts tie to others keeps the value `starting` gives it.
    let tied = |register: u16| {
        application.entry_extensions.contains_key(&register)
            || application
                .entry_pairs
                .iter()
                .any(|(&joined, &(low, high))| {
                    register == joined || register == low || register == high
                })
            || application
                .entry_halves
                .iter()
                .any(|(&half, &(whole, _))| register == half || register == whole)
    };
    let mut starts = Vec::new();
    // Where neither side follows its frame addresses, nothing keeps a pointer from
    // reaching into the frame the function makes below the entry stack pointer.
    let sp = application.stack_entries.0;
    let deepest = application.stack_entries.1[0]
        .iter()
        .flatten()
        .min()
        .copied();
    if let Some(deepest) = deepest
        && application.frame_addresses.iter().all(Option::is_none)
        && application.private_frame.is_none()
    {
        for &pointer in pointers.iter().filter(|&&pointer| !tied(pointer)) {
            for above in INTO_FRAME {
                let seed = RUNS + starts.len() as u64;
                let Some(mut state) = starting(application, seed) else {
                    return starts;
                };
                let mut value = state
                    .register(sp)
                    .wrapping_add(deepest as u64)
                    .wrapping_add(above);
                if application.narrow_registers.contains(&pointer) {
                    value &= 0xffff_ffff;
                }
                state.registers.insert(pointer, value);
                starts.push(state);
            }
        }
    }
    for (at, &first) in pointers.iter().enumerate() {
        for &second in pointers[at + 1..].iter().filter(|&&second| !tied(second)) {
            for distance in OVERLAPS {
                let seed = RUNS + starts.len() as u64;
                let Some(mut state) = starting(application, seed) else {
                    return starts;
                };
                let mut value = state.register(first).wrapping_add(distance as u64);
                if application.narrow_registers.contains(&second) {
                    value &= 0xffff_ffff;
                }
                state.registers.insert(second, value);
                starts.push(state);
            }
        }
    }
    starts
}

/// The registers, at most `POINTERS`, that the function reads on entry and whose entry
/// values some load or store takes its address from, through the registers the function
/// sets from them anywhere.
pub(super) fn pointers(application: &Application) -> Vec<u16> {
    let blocks = &application.before;
    let sp = application.stack_entries.0;
    // The registers each block reads before it sets them, and those it sets.
    let (reads, sets): (Vec<BTreeSet<u16>>, Vec<BTreeSet<u16>>) = blocks
        .iter()
        .map(|block| {
            let (mut reads, mut sets) = (BTreeSet::new(), BTreeSet::new());
            for stmt in &block.stmts {
                for operand in stmt.operands() {
                    let mut read = BTreeSet::new();
                    crate::smt::validate::registers_read(operand, &mut read);
                    reads.extend(read.difference(&sets).copied().collect::<Vec<_>>());
                }
                if let Stmt::Assign { dest, .. } = stmt {
                    sets.insert(dest.index);
                }
            }
            (reads, sets)
        })
        .unzip();
    let successors = vlk_ir::ir::cfg::block_successors(blocks);
    let mut live = reads;
    loop {
        let mut grown = false;
        for block in (0..blocks.len()).rev() {
            let after: Vec<u16> = successors[block]
                .iter()
                .flat_map(|&next| &live[next])
                .filter(|register| !sets[block].contains(register))
                .copied()
                .collect();
            for register in after {
                grown |= live[block].insert(register);
            }
        }
        if !grown {
            break;
        }
    }
    let Some(mut entered) = live.into_iter().next() else {
        return Vec::new();
    };
    entered.remove(&sp);
    // The entry registers each register may hold a value from, wherever it is set.
    let mut from: BTreeMap<u16, BTreeSet<u16>> = entered
        .iter()
        .map(|&register| (register, BTreeSet::from([register])))
        .collect();
    let stmts = || application.before.iter().flat_map(|block| &block.stmts);
    let sources = |expr: &Expr, from: &BTreeMap<u16, BTreeSet<u16>>| {
        let mut read = BTreeSet::new();
        crate::smt::validate::registers_read(expr, &mut read);
        read.iter()
            .filter_map(|register| from.get(register))
            .flatten()
            .copied()
            .collect::<BTreeSet<u16>>()
    };
    loop {
        let mut grown = false;
        for stmt in stmts() {
            if let Stmt::Assign { dest, value, .. } = stmt {
                let more = sources(value, &from);
                let held = from.entry(dest.index).or_default();
                let before = held.len();
                held.extend(more);
                grown |= held.len() > before;
            }
        }
        if !grown {
            break;
        }
    }
    let mut pointers = BTreeSet::new();
    for stmt in stmts() {
        let mut addresses = Vec::new();
        for operand in stmt.operands() {
            loaded_from(operand, &mut addresses);
        }
        if let Stmt::Store { addr, .. } = stmt {
            addresses.push(addr);
        }
        for address in addresses {
            pointers.extend(sources(address, &from));
        }
    }
    pointers.into_iter().take(POINTERS).collect()
}

/// The addresses of the loads in `expr`.
fn loaded_from<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    if let Expr::Load { addr, .. } = expr {
        out.push(addr);
    }
    for child in vlk_ir::ir::visit::children(expr) {
        loaded_from(child, out);
    }
}

/// The state both sides start the function in, with the facts that
/// `run::start` and `run::starting` state of it.
fn starting(application: &Application, seed: u64) -> Option<State> {
    let mut state = State {
        seed,
        registers: FxHashMap::default(),
        memory: FxHashMap::default(),
        fill: None,
        constants: std::rc::Rc::new(application.constant_reads.clone()),
        big_endian: application.big_endian,
    };
    for &register in &application.narrow_registers {
        let value = state.register(register) & 0xffff_ffff;
        state.registers.insert(register, value);
    }
    for (&register, extension) in &application.entry_extensions {
        let value = extension.apply(state.register(register));
        state.registers.insert(register, value);
    }
    for (&parameter, &(low, high)) in &application.entry_pairs {
        let joined = (state.register(high) << 32) | (state.register(low) & 0xffff_ffff);
        state.registers.insert(parameter, joined);
    }
    for (&parameter, &(register, shift)) in &application.entry_halves {
        let half = (state.register(register) >> shift) & 0xffff_ffff;
        state.registers.insert(parameter, half);
    }
    // The frame lies apart from the small values other registers and memory
    // may start with, which address nothing in it.
    let sp = application.stack_entries.0;
    let mut stack = chosen(&[seed, 1, u64::from(sp)]);
    if let Some(narrow) = application.narrow_stack {
        if narrow != sp {
            return None;
        }
        stack = NARROW_STACK.0 + stack % (NARROW_STACK.1 - NARROW_STACK.0);
    }
    if let Some((register, alignment)) = application.entry_alignment {
        if register != sp {
            return None;
        }
        stack = (stack & !(alignment.modulus - 1)) | alignment.residue;
        if application.narrow_stack.is_some() && !(NARROW_STACK.0..=NARROW_STACK.1).contains(&stack)
        {
            return None;
        }
    }
    state.registers.insert(sp, stack);
    Some(state)
}

/// What a side's calls do with memory: the original's keep it and record
/// it, the rewritten's find what the original's had.
enum Calls<'a> {
    Record(&'a mut Vec<FxHashMap<u64, u8>>),
    Find(&'a [FxHashMap<u64, u8>]),
}

/// Runs one side's `block`, the `key[1]`-th, entered for the `key[2]`-th
/// time in run `key[0]`: where it goes, a block or, by falling through,
/// none; or none at all where the run stops. With a `way` it goes to that block
/// whatever its branches compare, where one of them may.
fn run(
    state: &mut State,
    block: &Block,
    index: &rustc_hash::FxHashMap<u64, usize>,
    key: [u64; 3],
    extended: &vlk_ir::ir::ResultExtensions,
    mut calls: Calls,
    way: Option<usize>,
) -> Option<Option<usize>> {
    let mut made = 0;
    let mut undefined_values = 0u64;
    let jump = |target: u64| index.get(&target).map(|&next| Some(next));
    for (number, stmt) in block.stmts.iter().enumerate() {
        let mut undefined = || {
            undefined_values += 1;
            chosen(&[key[0], key[1], key[2], 4, number as u64, undefined_values])
        };
        match stmt {
            Stmt::Assign { dest, value, .. } => {
                let value = state.evaluate(value, &mut undefined)?;
                set(state, *dest, value);
            }
            Stmt::Store {
                addr, value, width, ..
            } => {
                let address = state.evaluate(addr, &mut undefined)?;
                let value = state.evaluate(value, &mut undefined)?;
                state.store(address, value, *width);
            }
            Stmt::Call { .. } => {
                // A changed register an output takes keeps its value, the
                // output's destination taking the new one, as the product
                // has the passes read a call.
                let routed: BTreeSet<u16> = stmt
                    .call_outputs()
                    .iter()
                    .map(|output| output.register)
                    .collect();
                let mut fresh: BTreeMap<u16, u64> = stmt
                    .call_clobbers()
                    .into_iter()
                    .map(|register| {
                        let parts = [key[0], key[1], key[2], 5, made, u64::from(register)];
                        (register, chosen(&parts) & 0xffff_ffff)
                    })
                    .collect();
                if let Some(extension) = extended.of(stmt)
                    && let Some(primary) = stmt.primary_call_output()
                    && let Some(value) = fresh.get_mut(&primary.register)
                {
                    *value = extension.apply(*value);
                }
                let outputs: Vec<(RegRef, u64)> = stmt
                    .call_outputs()
                    .iter()
                    .map(|output| {
                        let value = fresh
                            .get(&output.register)
                            .copied()
                            .unwrap_or_else(|| state.register(output.register));
                        (output.dest, value)
                    })
                    .collect();
                for (&register, &value) in &fresh {
                    if !routed.contains(&register) {
                        state.registers.insert(register, value);
                    }
                }
                for (dest, value) in outputs {
                    set(state, dest, value);
                }
                leave(state, &mut calls, made)?;
                made += 1;
            }
            Stmt::Machine { outputs, .. } => {
                for (number, output) in outputs.iter().enumerate() {
                    let parts = [key[0], key[1], key[2], 6, made, number as u64];
                    set(state, *output, chosen(&parts));
                }
                leave(state, &mut calls, made)?;
                made += 1;
            }
            Stmt::Brif {
                cond,
                lhs,
                rhs,
                target,
                ..
            } => {
                let a = state.evaluate(lhs, &mut undefined)?;
                let b = state.evaluate(rhs, &mut undefined)?;
                let taken = match way {
                    Some(way) => index.get(target) == Some(&way),
                    None => holds(*cond, a, b, operand_width(lhs, rhs)),
                };
                if taken {
                    return jump(*target);
                }
            }
            Stmt::Br {
                target: Some(target),
                ..
            } => return jump(*target),
            Stmt::Switch {
                index: value,
                cases,
                default,
                ..
            } => {
                let value = state.evaluate(value, &mut undefined)?;
                if let Some(way) = way {
                    let mut targets = cases.iter().map(|(_, target)| *target).chain(*default);
                    return targets
                        .any(|target| index.get(&target) == Some(&way))
                        .then_some(Some(way));
                }
                let target = cases
                    .iter()
                    .find(|(case, _)| *case as u64 == value)
                    .map(|(_, target)| *target)
                    .or(*default)?;
                return jump(target);
            }
            _ => return None,
        }
    }
    Some(None)
}

/// The memory the `made`-th call or machine statement leaves: the
/// original side's as it was, which the rewritten side then finds.
fn leave(state: &mut State, calls: &mut Calls, made: u64) -> Option<()> {
    match calls {
        Calls::Record(memories) => memories.push(state.memory.clone()),
        Calls::Find(memories) => {
            state
                .memory
                .clone_from(memories.get(usize::try_from(made).ok()?)?);
        }
    }
    Some(())
}

/// Writes `value` to `dest`, which an assignment of any width writes whole.
fn set(state: &mut State, dest: RegRef, value: u64) {
    state
        .registers
        .insert(dest.index, value & mask(u32::from(dest.width)));
}
