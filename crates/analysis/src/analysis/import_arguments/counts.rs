//! How many integers a call passes, from its own code and the other calls of its callee.

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::visit::{low_word, reads_register, statement_writes_register};
use vlk_ir::ir::{BinOp, Block, Cond, Expr, Stmt, StmtKind, cfg, is_temp};
use vlk_loader::loader::Image;
use vlk_program::program::IntegersShown;
use vlk_types::types::Convention;

use super::entries::{Entries, Places};
use super::{Register, Site, Source, for_each_source, last_set};

/// What the function of a call does with the values in the integer registers, one bit for each
/// from the lowest.
#[derive(
    Clone, Copy, Debug, Default, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize,
)]
pub(super) struct Values {
    /// Those it writes on every way to the call, whoever else reads them.
    pub written: u16,
    /// Those it writes on one way for nothing but the call.
    pub set_on_some: u16,
    /// Those written on every way for nothing but calls.
    pub passed: u16,
    /// Those it writes on one way to the call where a call before leaves them changed on
    /// another.
    pub lost_on_some: u16,
    /// Those the code before the call computes something else from.
    pub computed: u16,
    /// Those the code before the call loads or stores through, or copies to another of them.
    pub elsewhere: u16,
    /// Those the code before the call stores through or compares with another value.
    pub spent: u16,
    /// Those the function only keeps in its frame of what it was entered with.
    pub stored: u16,
    /// The first, where the function is found from what it holds.
    pub led: u16,
    /// Those that hold a word popped after an earlier call that took it from the stack.
    pub popped: u16,
    /// Those that hold something else.
    pub dropped: u16,
}

impl Values {
    fn has(of: u16, position: usize) -> bool {
        of >> position & 1 != 0
    }

    /// Takes the register at `position` for one that holds nothing for the call.
    pub fn drop(&mut self, position: usize) {
        self.dropped |= 1 << position;
        self.written &= !(1 << position);
        self.set_on_some &= !(1 << position);
    }
}

/// What `sites`, calls of one callee, tell of how many integers it takes.
pub(super) fn shown<'a>(sites: impl IntoIterator<Item = &'a Site>) -> IntegersShown {
    let each = sites.into_iter().map(|site| {
        let set = set(site);
        let mut after = site.integers.iter().enumerate().skip(set);
        let empty = after.find(|(_, state)| **state == Register::Lost);
        IntegersShown {
            set,
            empty: empty.map_or(usize::MAX, |(position, _)| position),
            further: site.counts_vectors,
        }
    });
    each.fold(IntegersShown::default(), IntegersShown::with)
}

/// How many integers a call passes, and whether it may pass more than that.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Count {
    pub known: usize,
    pub open: bool,
}

/// How many registers there are up to the last one the call at `site` sets.
fn last(site: &Site) -> usize {
    let on_some = u16::BITS - site.values.set_on_some.leading_zeros();
    last_set(&site.integers).unwrap_or(0).max(on_some as usize)
}

/// How many registers the call at `site` sets, below the first that another call left changed.
fn set(site: &Site) -> usize {
    let states = &site.integers;
    let set = last(site);
    // A value of two words may leave one out before it.
    let words = |first: usize| {
        first.is_multiple_of(2)
            && (first..first + 2).all(|word| states.get(word) == Some(&Register::Set))
    };
    let mut before = states[..set].iter().enumerate();
    let empty = before.find(|(position, state)| {
        let left = match state {
            Register::Lost => !Values::has(site.values.lost_on_some, *position),
            Register::Given => *position != 0,
            _ => false,
        };
        left && !(site.aligned && words(position + 1))
    });
    empty.map_or(set, |(position, _)| position)
}

/// How many integers every call of the callee of `sites` passes in registers, where some pass
/// further ones on the stack beside them: at least the first is named.
pub(super) fn beside_stack(sites: &[Site]) -> Option<usize> {
    let further = sites.iter().filter(|site| site.further);
    further.map(|site| set(site).max(1)).max()
}

/// How many integers the call at `site` passes, where all calls of its callee show `shown`.
/// `fixed` tells whether they all pass as many unless they count vector registers.
pub(super) fn count(site: &Site, shown: IntegersShown, fixed: bool) -> Count {
    let states = &site.integers;
    let set = set(site);
    // The second word of a result is no argument, whatever is set after it.
    let cut = last(site) > set && states[set] == Register::Lost;
    // What leaves one changed that the others set never returns.
    let passes = |position: usize| match states[position] {
        Register::Lost => Values::has(site.values.lost_on_some, position),
        // Nothing shows that the function takes it, but every call has a first argument.
        Register::Entered => fixed || position == 0,
        state => state != Register::Given,
    };
    let most = shown.set.min(states.len());
    let fewer = set < most && !shown.further;
    if fewer && (set..most).all(passes) {
        return Count {
            known: most,
            open: !fixed && most != 1,
        };
    }
    let written = |position| Values::has(site.values.written, position);
    let computed = |position| Values::has(site.values.computed, position);
    // A call that sets a later register shows that the code that leaves one empty never runs.
    let limit = shown.empty.max(shown.set).min(states.len());
    let used = |position| computed(position) || Values::has(site.values.elsewhere, position);
    let kept = |position| Values::has(site.values.stored, position);
    let mut found = Count {
        known: set,
        open: cut || fewer,
    };
    // A parameter the function has no other use for than to find what it calls.
    let handed = |position| {
        states[position] == Register::Handed
            && (Values::has(site.unused, position) || Values::has(site.values.led, position))
    };
    // The last of them, where the callers set one and the function was entered with all before.
    let last_handed = (0..limit)
        .rfind(|position| handed(*position))
        .filter(|last| {
            let mut before = states[..=*last].iter();
            set == 0
                && before.all(|state| *state == Register::Handed)
                && (0..=*last).any(|position| Values::has(site.unused, position))
        });
    if set == 0 && limit != 0 && !handed(0) && last_handed.is_none() {
        if !written(0) {
            found.open |= match states[0] {
                Register::Lost | Register::Given => false,
                Register::Entered => fixed,
                _ => !kept(0) && !Values::has(site.values.dropped, 0),
            };
            return found;
        }
        found.known = 1;
        found.open |= computed(0);
    }
    // What only this call and those the code makes instead of it read is set for each of them.
    let passed = |position| {
        written(position)
            && Values::has(site.values.passed, position)
            && !Values::has(site.values.elsewhere, position)
    };
    while found.known < limit && (handed(found.known) || passed(found.known)) {
        // One that calls what its first parameter leads to is there to hand them all on.
        let forwards = set == 0 && site.values.led != 0;
        found.open |= found.known != 0 && handed(found.known) && !forwards;
        found.known += 1;
    }
    // Whatever the function does with those before, it hands that one on.
    if let Some(last) = last_handed.filter(|last| found.known <= *last) {
        return Count {
            known: last + 1,
            open: true,
        };
    }
    if found.known < limit {
        let next = found.known;
        let set_by_callers = (0..next).any(|position| Values::has(site.unused, position));
        // All of them are as the function was entered with them.
        if (fixed || states[next] == Register::Handed)
            && states[..=next]
                .iter()
                .all(|state| matches!(state, Register::Handed | Register::Entered))
        {
            if !set_by_callers {
                return Count {
                    known: 0,
                    open: true,
                };
            }
            if states[next] == Register::Handed {
                let handed = states
                    .iter()
                    .take_while(|state| **state == Register::Handed);
                return Count {
                    known: handed.count().min(limit),
                    open: true,
                };
            }
        }
        found.open |= match states[next] {
            Register::Handed => !kept(next) && !used(next),
            Register::Held | Register::Shared => {
                written(next)
                    && (!used(next) || shown.further && shown.set > next && !computed(next))
            }
            // The last call may hand on all that is left. A function that keeps a parameter in
            // its frame keeps them all there.
            Register::Entered => fixed && site.tail && site.values.stored == 0,
            // One written to the frame is written for that.
            Register::Set | Register::Kept | Register::Given | Register::Lost => false,
        };
    }
    found
}

/// The register `expr` reads the low word of.
fn read(expr: &Expr) -> Option<RegisterIndex> {
    match low_word(expr) {
        Expr::Reg { index, .. } => Some(*index),
        _ => None,
    }
}

/// Whether one of the two registers is still a copy of the other at the end of `stmts`.
fn copied(stmts: &[Stmt], [one, other]: [RegisterIndex; 2]) -> bool {
    let writes = |stmt: &&Stmt| {
        [one, other]
            .iter()
            .any(|each| vlk_ir::ir::visit::statement_writes_register(stmt, *each))
    };
    let last = stmts.iter().rfind(writes);
    matches!(last.map(|stmt| &stmt.kind), Some(StmtKind::Assign { dest, value })
        if read(value).is_some_and(|from| [[dest.index, from], [from, dest.index]].contains(&[one, other])))
}

/// What the call at `site` through a pointer passes that surely passes `count`. What it writes to
/// the next registers on every way and does not use before is mostly there for it, though other
/// code reads it too. Of a function called by its name the other calls would show that. A test
/// against a constant may guard the call, and a value kept in memory may be passed as well.
pub(super) fn with_unused(site: &Site, mut count: Count, shown: IntegersShown) -> Count {
    let limit = shown.empty.max(shown.set).min(site.integers.len());
    let values = &site.values;
    let used = values.computed | values.elsewhere | values.spent | values.popped;
    while count.known < limit
        && matches!(
            site.integers[count.known],
            Register::Held | Register::Shared
        )
        && Values::has(values.written & !used, count.known)
    {
        count = Count {
            known: count.known + 1,
            open: true,
        };
    }
    count
}

/// Whether each of the calls at `places` in `blocks` tells in al how many vector registers it
/// uses.
pub(super) fn counting_vectors(
    image: &Image,
    convention: Convention,
    blocks: &[Block],
    places: impl Iterator<Item = (usize, usize)>,
) -> Vec<bool> {
    let mut places = places.peekable();
    let counter: &[RegisterIndex] = convention.call_extra();
    if convention != Convention::SysV || places.peek().is_none() {
        return places.map(|_| false).collect();
    }
    let entries = Entries::of(image, blocks, counter, Places::Each);
    let last = |block: usize, position: usize| {
        let before = blocks[block].stmts.iter().enumerate().take(position);
        for (at, stmt) in before.rev() {
            let mut found = None;
            for_each_source(image, counter, stmt, (block, at), |_, source| {
                found = Some(source);
            });
            if let Some(source) = found {
                return Some(vec![source]);
            }
        }
        entries.sources(block)?.pop()
    };
    let counts = |source: &Source| {
        matches!(source, Source::Write(block, position)
        if matches!(&blocks[*block].stmts[*position], Stmt {
            kind: StmtKind::Assign { value, .. },
            ..
        } if low_byte(value).is_some_and(|count| count <= 8)))
    };
    places
        .map(|(block, position)| {
            last(block, position)
                .is_some_and(|sources| !sources.is_empty() && sources.iter().all(counts))
        })
        .collect()
}

/// The lowest byte of what `value` is, where it is known.
fn low_byte(value: &Expr) -> Option<u8> {
    match value {
        Expr::Const(value, _) => Some(*value as u8),
        Expr::Bin { op, lhs, rhs, .. } => match (op, low_byte(lhs), low_byte(rhs)) {
            (BinOp::And, Some(0), _) | (BinOp::And, _, Some(0)) => Some(0),
            (BinOp::And, Some(lhs), Some(rhs)) => Some(lhs & rhs),
            (BinOp::Or, Some(lhs), Some(rhs)) => Some(lhs | rhs),
            _ => None,
        },
        _ => None,
    }
}

/// The blocks each of `blocks` is entered from.
pub(super) fn entered_from(blocks: &[Block]) -> Vec<Vec<usize>> {
    let cfg = cfg::Cfg::normal(blocks);
    let mut from = vec![Vec::new(); blocks.len()];
    for block in 0..blocks.len() {
        for next in cfg.branches(block) {
            from[*next].push(block);
        }
    }
    from
}

/// The blocks from which the code may go on to each block that was asked about.
#[derive(Default)]
pub(super) struct Ways(FxHashMap<usize, FxHashSet<usize>>);

impl Ways {
    /// Whether the code may go from `used` on to the call at `at`, which comes after it.
    /// `entered` tells what each block is entered from.
    pub fn lead(
        &mut self,
        entered: &[Vec<usize>],
        used: (usize, usize),
        at: (usize, usize),
    ) -> bool {
        if used.0 == at.0 || at.0 >= entered.len() {
            return true;
        }
        let before = self.0.entry(at.0).or_insert_with(|| {
            let mut before = FxHashSet::default();
            let mut left = vec![at.0];
            while let Some(block) = left.pop() {
                let from = entered[block].iter().copied();
                left.extend(from.filter(|from| before.insert(*from)));
            }
            before
        });
        before.contains(&used.0)
    }
}

/// Whether the statement at `position` stores to an address made with `register`, or compares
/// what it holds, or a copy for the flags, with another value than a constant. What is computed
/// of it may only tell whether it overflowed.
pub(super) fn spends(stmts: &[Stmt], position: usize, register: RegisterIndex) -> bool {
    let compares = |stmt: &Stmt, register: RegisterIndex| {
        let StmtKind::Brif { lhs, rhs, .. } = &stmt.kind else {
            return false;
        };
        [(lhs, rhs), (rhs, lhs)].into_iter().any(|(one, other)| {
            read(one) == Some(register) && !matches!(low_word(other), Expr::Const(..))
        })
    };
    let stmt = &stmts[position];
    match &stmt.kind {
        StmtKind::Store { addr, .. } => reads_register(addr, register),
        StmtKind::Assign { dest, value }
            if is_temp(dest.index) && read(value) == Some(register) =>
        {
            stmts[position + 1..]
                .iter()
                .take_while(|stmt| !statement_writes_register(stmt, dest.index))
                .any(|stmt| compares(stmt, dest.index))
        }
        _ => compares(stmt, register),
    }
}

/// Whether the code tests `register` before the call at `at` for a constant and only reaches
/// the call where it is that one, which a copy of it tells too. It would set an argument to the
/// constant. `entered` tells what each block is entered from.
pub(super) fn tested(
    blocks: &[Block],
    entered: &[Vec<usize>],
    register: RegisterIndex,
    at: (usize, usize),
) -> bool {
    let tested = |expr: &Expr| match low_word(expr) {
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } if lhs == rhs => read(lhs),
        expr => read(expr),
    };
    let holds = |from: usize, expr: &Expr| {
        tested(expr).is_some_and(|tested| {
            tested == register || copied(&blocks[from].stmts, [tested, register])
        })
    };
    let keeps = |stmts: &[Stmt]| {
        (stmts.iter()).all(|stmt| !vlk_ir::ir::visit::statement_writes_register(stmt, register))
    };
    let equal = |from: usize, start: u64| {
        matches!(blocks[from].stmts.last().map(|stmt| &stmt.kind),
        Some(StmtKind::Brif { cond, lhs, rhs: Expr::Const(..), target, .. })
        if holds(from, lhs)
            && match cond {
                Cond::Eq => *target == start,
                Cond::Ne => *target != start,
                _ => false,
            })
    };
    let before = &blocks[at.0].stmts;
    if !keeps(&before[..at.1.min(before.len())]) {
        return false;
    }
    let mut seen = vec![at.0];
    let mut next = 0;
    while let Some(block) = seen.get(next).copied() {
        next += 1;
        if entered[block].is_empty() {
            return false;
        }
        for &from in &entered[block] {
            if equal(from, blocks[block].start) || seen.contains(&from) {
                continue;
            }
            if !keeps(&blocks[from].stmts) {
                return false;
            }
            seen.push(from);
        }
    }
    true
}
