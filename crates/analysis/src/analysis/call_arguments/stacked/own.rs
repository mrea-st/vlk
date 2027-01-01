//! Which of the values a function stores in its frame are its own rather than
//! arguments of a call: those it loads again, and those at or above an address in
//! the frame that something may reach them by.

use std::collections::hash_map::Entry;

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;

use vlk_base::target::Isa;
use vlk_ir::ir::cfg::{Cfg, Place, backward};
use vlk_ir::ir::frame::{Address, State, Value};
use vlk_ir::ir::{Call, Expr, Stmt, StmtKind};
use vlk_types::types::Convention;

use super::{Code, as_entered};
use crate::analysis::{Program, summary, variadic};
use crate::registers::RegisterSet;

#[derive(Default)]
pub(super) struct Own {
    accesses: Vec<Access>,
    /// The stores whose value the function loads.
    loaded: FxHashSet<Place>,
    addressed: Vec<Address>,
    /// The addresses registers held on some of the ways into a block, where
    /// what they hold in it is not known, and the registers so read.
    lost: Vec<(RegisterIndex, Address)>,
    read_lost: FxHashSet<RegisterIndex>,
    /// Whether the code keeps its parameters in the frame, as unoptimized
    /// code does with every variable.
    pub(super) unoptimized: bool,
}

/// A load from the frame, or a store into it.
pub(super) struct Access {
    pub(super) at: Place,
    pub(super) place: Address,
    pub(super) width: u8,
    pub(super) stores: bool,
}

/// A block, with the argument registers set on the way to it.
type Entered = (usize, u16);

/// What the walks of the code after a pop have shown, by the register and whether the pop only
/// drops a word: whether anything reads the register from a block on.
type Walked = FxHashMap<(RegisterIndex, bool), FxHashMap<Entered, bool>>;

/// Whether the load at `at` only takes a word off the stack: a pop into a register that
/// nothing reads after.
fn releases(code: &Code<'_>, at: Place, walked: &mut Walked) -> bool {
    let stmts = &code.blocks[at.block].stmts;
    let StmtKind::Assign { dest, .. } = &stmts[at.position].kind else {
        return false;
    };
    pops(code.isa, stmts, at.position)
        && unread_after(
            code,
            at,
            dest.index,
            drops(code.isa, stmts, at.position),
            walked,
        )
}

/// Whether the instruction of the statement at `position` moves the stack pointer after it.
fn pops(isa: Isa, stmts: &[Stmt], position: usize) -> bool {
    let sp = vlk_arch::arch::stack_pointer(isa);
    (stmts[position..].iter().skip(1))
        .take_while(|stmt| stmt.at == stmts[position].at)
        .any(|stmt| vlk_ir::ir::visit::statement_writes_register(stmt, sp))
}

/// Whether the statement at `position` pops a word that was on the stack for the call right
/// before, and is no register the code saved over it.
pub(in crate::analysis) fn drops(isa: Isa, stmts: &[Stmt], position: usize) -> bool {
    let sp = vlk_arch::arch::stack_pointer(isa);
    let StmtKind::Assign { dest, .. } = &stmts[position].kind else {
        return false;
    };
    let from_stack = |stmt: &&Stmt| {
        matches!(&stmt.kind, StmtKind::Assign { dest, value } if dest.index == sp
            || matches!(value, Expr::Load { addr, .. } if vlk_ir::ir::visit::reads_register(addr, sp)))
    };
    let mut before = stmts[..position].iter().rev().skip_while(from_stack);
    let called = before.next().is_some_and(|stmt| stmt.call().is_some());
    called
        && pops(isa, stmts, position)
        && before.all(|stmt| {
            !matches!(&stmt.kind, StmtKind::Store { value: Expr::Reg { index, .. }, .. }
                if *index == dest.index)
        })
}

/// Whether nothing after the statement at `at` reads what it leaves in `register`. The caller
/// reads a register that calls keep. The second result register is one only beside the first,
/// and an argument register passes something only with those before it, and nothing where the
/// statement only `drops` a word.
fn unread_after(
    code: &Code<'_>,
    at: Place,
    register: RegisterIndex,
    drops: bool,
    walked: &mut Walked,
) -> bool {
    let (arguments, results) = (code.convention.arguments(), code.convention.results());
    let kept = !code.convention.clobbers_register(None, register);
    let position = arguments.iter().position(|argument| *argument == register);
    let set = |set: &mut u16, stmt: &Stmt| {
        for (position, argument) in arguments.iter().enumerate() {
            if vlk_ir::ir::visit::statement_writes_register(stmt, *argument) {
                *set |= 1 << position;
            }
        }
    };
    let mut before = 0;
    for stmt in code.blocks[at.block].stmts[..at.position].iter().rev() {
        if matches!(stmt.kind, StmtKind::Call(_)) {
            break;
        }
        set(&mut before, stmt);
    }
    let walked = walked.entry((register, drops)).or_default();
    // Each with the one before it on the way there.
    let mut seen: FxHashMap<Entered, Option<Entered>> = FxHashMap::default();
    let mut left = vec![(at.block, at.position + 1, before, None)];
    while let Some((block, from, mut written, entered)) = left.pop() {
        let stmts = &code.blocks[block].stmts;
        let first_loaded = || {
            let first = results.first()?;
            let writes = |stmt: &&Stmt| vlk_ir::ir::visit::statement_writes_register(stmt, *first);
            Some(&stmts.iter().rfind(writes)?.kind)
        };
        let mut goes_on = true;
        for stmt in &stmts[from..] {
            let named = || {
                (stmt.operands().into_iter())
                    .any(|operand| vlk_ir::ir::visit::reads_register(operand, register))
            };
            // A word popped into a result register that no caller uses is only dropped.
            if matches!(stmt.kind, StmtKind::Ret { .. })
                && results.contains(&register)
                && !(code.returns)(register)
            {
                goes_on = false;
                break;
            }
            let reads = named()
                || match &stmt.kind {
                    StmtKind::Ret { .. } if kept || results.first() == Some(&register) => true,
                    StmtKind::Ret { .. } if results.contains(&register) => matches!(
                        first_loaded(),
                        Some(StmtKind::Assign {
                            value: Expr::Load { .. },
                            ..
                        })
                    ),
                    StmtKind::Call(call) if call.args.is_none() => {
                        !drops
                            && position.is_some_and(|position| {
                                written.trailing_ones() as usize >= position
                            })
                    }
                    StmtKind::BrIndirect { .. } => true,
                    _ => vlk_ir::ir::visit::unsupported_reads(stmt, register) == Some(true),
                };
            if reads {
                mark_read(walked, &seen, entered);
                return false;
            }
            if !kept && matches!(stmt.kind, StmtKind::Call(_))
                || vlk_ir::ir::visit::statement_writes_register(stmt, register)
            {
                goes_on = false;
                break;
            }
            set(&mut written, stmt);
        }
        if goes_on {
            for &next in &code.cfg.successors[block] {
                let next = (next, written);
                match walked.get(&next) {
                    Some(true) => {
                        mark_read(walked, &seen, entered);
                        return false;
                    }
                    Some(false) => {}
                    None => {
                        if let Entry::Vacant(new) = seen.entry(next) {
                            new.insert(entered);
                            left.push((next.0, 0, written, Some(next)));
                        }
                    }
                }
            }
        }
    }
    walked.extend(seen.into_keys().map(|entered| (entered, false)));
    true
}

/// Notes that the blocks on the way to `entered` lead to a read.
fn mark_read(
    walked: &mut FxHashMap<Entered, bool>,
    seen: &FxHashMap<Entered, Option<Entered>>,
    mut entered: Option<Entered>,
) {
    while let Some(block) = entered {
        walked.insert(block, true);
        entered = seen[&block];
    }
}

/// The stores that save an argument register, as the function was entered with it, by an
/// instruction that also moves the stack pointer, where nothing reads what they store and it is
/// none of what the calls are `passed`.
pub(super) fn padding(
    code: &Code<'_>,
    passed: &FxHashMap<Place, super::Passed>,
    takes: &dyn Fn(&Stmt) -> Option<super::Taken>,
) -> FxHashSet<Place> {
    let own = Own::of(code, None);
    let sp = vlk_arch::arch::stack_pointer(code.isa);
    let word = vlk_arch::arch::pointer_bytes(code.isa);
    let mut found = FxHashMap::default();
    let mut uses: Vec<Vec<(usize, Use)>> = Vec::new();
    for (index, block) in code.blocks.iter().enumerate() {
        let mut here = Vec::new();
        let Some(mut state) = code.frame.entry(index).cloned() else {
            uses.push(here);
            continue;
        };
        for (position, stmt) in block.stmts.iter().enumerate() {
            let at = Place {
                block: index,
                position,
            };
            if let StmtKind::Store { addr, width, .. } = &stmt.kind
                && *width >= word
                && let Some(place) = state.value(addr).in_frame()
            {
                here.push((position, Use::Stored(place)));
            }
            if let Some((addr, register)) =
                pushed(code.isa, code.convention, &block.stmts, position)
                && as_entered(&state, register)
                && let Some(place) = state.value(addr).in_frame()
                && !own.holds(at, place)
            {
                found.insert(at, place);
            }
            if let StmtKind::Call(call) = &stmt.kind
                && let Some(passed) = passed.get(&at)
                && let Some(sp) = state.register(sp).in_frame()
            {
                let sure = passed.sure(code.isa, call, sp, takes(stmt)).into_iter();
                here.extend(sure.map(|place| (position, Use::Passed(place))));
            }
            state.step(at, stmt);
        }
        uses.push(here);
    }
    found.retain(|at, place| !reaches_call(code, &uses, *at, *place));
    found.into_keys().collect()
}

/// What a statement does with a word of the frame.
enum Use {
    Stored(Address),
    Passed(Address),
}

/// Whether a call is passed the word at `place` as the statement at `at` left it. Each block
/// has its `uses` in order.
fn reaches_call(code: &Code<'_>, uses: &[Vec<(usize, Use)>], at: Place, place: Address) -> bool {
    let mut seen = FxHashSet::default();
    let mut left = vec![(at.block, at.position + 1)];
    while let Some((block, from)) = left.pop() {
        let next = uses[block].iter().find_map(|(position, one)| match one {
            _ if *position < from => None,
            Use::Stored(other) => (*other == place).then_some(false),
            Use::Passed(other) => (*other == place).then_some(true),
        });
        match next {
            Some(true) => return true,
            Some(false) => {}
            None => {
                let after = code.cfg.successors[block].iter();
                left.extend(
                    after
                        .filter(|next| seen.insert(**next))
                        .map(|next| (*next, 0)),
                );
            }
        }
    }
    false
}

/// Where the statement at `position` stores an argument register, and which, if its
/// instruction moves the stack pointer too.
pub(super) fn pushed(
    isa: Isa,
    convention: Convention,
    stmts: &[Stmt],
    position: usize,
) -> Option<(&Expr, RegisterIndex)> {
    let Stmt {
        at: Some(at),
        kind:
            StmtKind::Store {
                addr,
                value: Expr::Reg { index, .. },
                ..
            },
    } = &stmts[position]
    else {
        return None;
    };
    let sp = vlk_arch::arch::stack_pointer(isa);
    let of_one = |stmt: &&Stmt| stmt.at == Some(*at);
    let moves = |stmt: &Stmt| vlk_ir::ir::visit::statement_writes_register(stmt, sp);
    let (before, after) = stmts.split_at(position);
    let mut one = (before.iter().rev().take_while(of_one)).chain(after.iter().take_while(of_one));
    (convention.arguments().contains(index) && one.any(moves)).then_some((addr, *index))
}

impl Own {
    pub(super) fn of(code: &Code<'_>, program: Option<&Program>) -> Self {
        let mut own = Self::default();
        let assigned: RegisterSet = code
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .filter_map(|stmt| match &stmt.kind {
                StmtKind::Assign { dest, .. } => Some(dest.index),
                _ => None,
            })
            .collect();
        // An address in a register that nothing reads is not lost.
        let state = code.frame.start();
        let followed = assigned.iter().filter(|register| state.follows(*register));
        let followed: Vec<RegisterIndex> = followed.collect();
        let mut homes = Vec::new();
        for (index, block) in code.blocks.iter().enumerate() {
            let Some(mut state) = code.frame.entry(index).cloned() else {
                continue;
            };
            for (position, stmt) in block.stmts.iter().enumerate() {
                let at = Place {
                    block: index,
                    position,
                };
                own.collect(code, at, &state, stmt, program);
                if index == 0
                    && let StmtKind::Store {
                        addr,
                        value: Expr::Reg { index, .. },
                        ..
                    } = &stmt.kind
                    && code.convention.arguments().contains(index)
                    && as_entered(&state, *index)
                    && state.value(addr).in_frame().is_some()
                {
                    homes.push(at);
                }
                state.step(at, stmt);
            }
            let nexts = &code.cfg.successors[index];
            for &register in &followed {
                let Some(left) = state.register(register).in_frame() else {
                    continue;
                };
                let mut nexts = nexts.iter().filter_map(|next| code.frame.entry(*next));
                if nexts.any(|next| next.register(register) == Value::MayPoint) {
                    own.lost.push((register, left));
                }
            }
        }
        let lost = own
            .lost
            .iter()
            .filter(|(register, _)| own.read_lost.contains(register));
        own.addressed.extend(lost.map(|(_, address)| *address));
        // The lowest address from each base tells of those above it.
        own.addressed.sort_unstable();
        own.addressed.dedup_by_key(|address| address.base);
        let mut walked = Walked::default();
        own.accesses
            .retain(|access| access.stores || !releases(code, access.at, &mut walked));
        own.loaded = loaded(&own.accesses, code.cfg);
        own.unoptimized = homes.iter().any(|home| own.loaded.contains(home));
        own
    }

    /// Whether what the statement at `at` stores at `place` is the function's own.
    pub(super) fn holds(&self, at: Place, place: Address) -> bool {
        self.addressed
            .iter()
            .any(|lowest| lowest.base == place.base && lowest.offset <= place.offset)
            || self.loaded.contains(&at)
    }

    fn collect(
        &mut self,
        code: &Code<'_>,
        at: Place,
        state: &State,
        stmt: &Stmt,
        program: Option<&Program>,
    ) {
        match &stmt.kind {
            StmtKind::Assign { value, .. } => {
                let keeps = state.value(value).in_frame().is_none();
                let stmts = &code.blocks[at.block].stmts;
                let lowers = keeps && lowers_stack(code.isa, stmts, at.position);
                self.read(at, state, value, keeps && !lowers);
            }
            StmtKind::Store {
                addr, value, width, ..
            } => {
                let place = state.value(addr).in_frame();
                self.read(at, state, addr, place.is_none());
                self.read(at, state, value, true);
                self.accesses.extend(place.map(|place| Access {
                    at,
                    place,
                    width: *width,
                    stores: true,
                }));
            }
            StmtKind::Call(call) => {
                let Call {
                    args,
                    through,
                    target,
                    convention,
                    ..
                } = &**call;
                // The words a call passes on the stack are its own.
                let args = args.iter().flatten();
                for expr in args.filter(|arg| !super::on_stack(arg)).chain(through) {
                    self.read(at, state, expr, true);
                }
                // Whatever the register for the address of a result holds, a
                // callee known to return none in memory does not read it.
                let unread = target
                    .zip(program)
                    .filter(|(target, program)| {
                        variadic::defined(program, *target)
                            && !summary::summary(program, *target).indirect_result
                    })
                    .is_some()
                    || only_stores(code, at, state, call);
                let unread = convention.indirect_result().filter(|_| unread);
                let read = stmt.unnamed_call_reads();
                let read = read.filter(|register| Some(*register) != unread);
                self.addressed
                    .extend(read.filter_map(|register| state.register(register).in_frame()));
            }
            _ => {
                for expr in stmt.operands() {
                    self.read(at, state, expr, false);
                }
            }
        }
    }

    /// Notes what `expr` loads from the frame, and where it `keeps` an address
    /// in it that then is no longer followed.
    fn read(&mut self, at: Place, state: &State, expr: &Expr, keeps: bool) {
        if let Expr::Load { addr, width, .. } = expr {
            match state.value(addr).in_frame() {
                Some(place) => self.accesses.push(Access {
                    at,
                    place,
                    width: *width,
                    stores: false,
                }),
                None => self.read(at, state, addr, true),
            }
            return;
        }
        if let Expr::Reg { index, .. } = expr
            && state.register(*index) == Value::MayPoint
        {
            self.read_lost.insert(*index);
        }
        if keeps && let Some(place) = state.value(expr).in_frame() {
            self.addressed.push(place);
            return;
        }
        for child in vlk_ir::ir::visit::children(expr) {
            self.read(at, state, child, keeps);
        }
    }
}

/// Whether the statement at `position` takes memory of a computed size from the stack: what
/// it takes that from is the stack pointer from then on, and no address of what lies above.
fn lowers_stack(isa: Isa, stmts: &[Stmt], position: usize) -> bool {
    use vlk_ir::ir::visit::{statement_writes_register, unmasked};
    let sp = vlk_arch::arch::stack_pointer(isa);
    let bits = u32::from(vlk_arch::arch::pointer_bits(isa));
    let StmtKind::Assign { dest: taken, value } = &stmts[position].kind else {
        return false;
    };
    let becomes = |stmt: &&Stmt| {
        matches!(&stmt.kind, StmtKind::Assign { dest, value } if dest.index == sp
            && matches!(unmasked(value, bits), Expr::Reg { index, .. } if *index == taken.index))
    };
    let mut after = stmts[position + 1..].iter();
    crate::analysis::allocations::subtracts(value)
        && (taken.index == sp
            || (after.find(|stmt| becomes(stmt) || statement_writes_register(stmt, taken.index)))
                .is_some_and(|stmt| becomes(&stmt)))
}

/// Whether the register for the address of a result only had the stack pointer for the code to
/// store what `call` at `at` takes from the stack.
fn only_stores(code: &Code<'_>, at: Place, state: &State, call: &Call) -> bool {
    let sp = state.register(vlk_arch::arch::stack_pointer(code.isa));
    let Some(register) = (call.convention.indirect_result())
        .filter(|register| state.follows(*register))
        .filter(|register| sp.in_frame().is_some() && state.register(*register) == sp)
    else {
        return false;
    };
    let before = code.blocks[at.block].stmts[..at.position].iter().rev();
    before
        .take_while(|stmt| {
            stmt.call().is_none() && !vlk_ir::ir::visit::statement_writes_register(stmt, register)
        })
        .any(|stmt| {
            matches!(&stmt.kind, StmtKind::Store { addr, .. }
                if vlk_ir::ir::visit::reads_register(addr, register))
        })
}

/// The stores among `accesses`, which are in the order of the code, whose value a
/// load may see.
pub(super) fn loaded(accesses: &[Access], cfg: &Cfg) -> FxHashSet<Place> {
    let mut slots: Vec<(Address, u8)> = accesses
        .iter()
        .filter(|access| access.stores)
        .map(|access| (access.place, access.width))
        .collect();
    slots.sort_unstable();
    slots.dedup();
    // The slots a load sees some bytes of, or those a store leaves none of.
    let touched = |access: &Access| -> Vec<usize> {
        let start = access.place.offset;
        let end = start.saturating_add(i64::from(access.width));
        let from = |offset: i64| {
            let limit = Address {
                offset,
                ..access.place
            };
            slots.partition_point(|(place, _)| *place < limit)
        };
        (from(start.saturating_sub(i64::from(u8::MAX)))..from(end))
            .filter(|slot| {
                let (place, width) = slots[*slot];
                let past = place.offset.saturating_add(i64::from(width));
                if access.stores {
                    place.offset >= start && past <= end
                } else {
                    past > start
                }
            })
            .collect()
    };
    let mut blocks: Vec<Vec<(&Access, Vec<usize>)>> = vec![Vec::new(); cfg.len()];
    for access in accesses {
        blocks[access.at.block].push((access, touched(access)));
    }
    // The slots a later load may see, a bit for each.
    let leaving = |block: usize, entries: &[Vec<u64>], live: &mut [u64]| {
        for next in &cfg.successors[block] {
            for (word, other) in live.iter_mut().zip(&entries[*next]) {
                *word |= other;
            }
        }
    };
    let step = |live: &mut [u64], access: &Access, touched: &[usize]| {
        for slot in touched {
            let bit = 1 << (slot % 64);
            if access.stores {
                live[slot / 64] &= !bit;
            } else {
                live[slot / 64] |= bit;
            }
        }
    };
    let none = vec![0u64; slots.len().div_ceil(64)];
    let entries = backward(cfg, &none, |block, entries, live| {
        leaving(block, entries, live);
        for (access, touched) in blocks[block].iter().rev() {
            step(live, access, touched);
        }
    });
    let mut loaded = FxHashSet::default();
    for (block, accesses) in blocks.iter().enumerate() {
        let mut live = none.clone();
        leaving(block, &entries, &mut live);
        for (access, touched) in accesses.iter().rev() {
            if access.stores {
                let stored = (access.place, access.width);
                let slot = slots.partition_point(|slot| *slot < stored);
                if live[slot / 64] >> (slot % 64) & 1 != 0 {
                    loaded.insert(access.at);
                }
            }
            step(&mut live, access, touched);
        }
    }
    loaded
}
