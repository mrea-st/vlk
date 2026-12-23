//! Two functions of which a pass gave one other blocks, written with the same blocks.

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

use vlk_ir::ir::semantics::case;
use vlk_ir::ir::{Block, Cond, Expr, Stmt, StmtKind, cfg};

use super::run::{observable, same_kind};

/// The most blocks looked at to pair the two functions, past which they are left as they are.
const STEPS: usize = 20_000;

/// The most branches followed one inside another, which bounds the stack the search takes.
const DEPTH: usize = 100;

/// Both functions with the same blocks in the same order.
pub struct Paired {
    pub before: Vec<Block>,
    pub after: Vec<Block>,
    /// Blocks that are reached where a branch the rewritten side leaves out goes the other
    /// way than it does there, which is to be shown never to happen.
    pub unreached: BTreeSet<u64>,
}

/// `before` and `after` with the same blocks, where jumps, blocks merged or shared and
/// branches decided are all that tells their blocks apart; none where they have the same
/// already, or something else does.
///
/// Each step leaves what its function does: a jump to a block becomes the statements of
/// that block, a block no path reaches is left out, and the rewritten side gets a branch
/// it always or never takes, with any statements where it never goes. That the original's
/// branch goes the same way is for the check to prove.
pub fn paired(
    before: &[Block],
    after: &[Block],
    landing_pads: &[(u64, Vec<(u64, u64)>)],
) -> Option<Paired> {
    let alike = before.len() == after.len()
        && before.iter().zip(after).all(|(old, new)| {
            let branches = |block: &Block| {
                let last = block.stmts.last().filter(|stmt| observable(stmt));
                last.map(std::mem::discriminant)
            };
            old.start == new.start && branches(old) == branches(new)
        });
    if alike || !landing_pads.is_empty() || before.first()?.start != after.first()?.start {
        return None;
    }
    let blocks = [bodies(before)?, bodies(after)?];
    let last = before
        .iter()
        .chain(after)
        .flat_map(|block| {
            std::iter::once(block.start).chain(block.stmts.iter().flat_map(Stmt::targets).copied())
        })
        .max()?;
    let mut pairing = Pairing {
        blocks,
        found: BTreeMap::new(),
        replaced: Vec::new(),
        open: Vec::new(),
        steps: 0,
        depth: 0,
    };
    let entry = before[0].start;
    let common: Vec<u64> = before
        .iter()
        .map(|block| block.start)
        .filter(|start| pairing.blocks.iter().all(|side| side.contains_key(start)))
        .collect();
    for &start in &common {
        let [old, new] = [0, 1].map(|side| pairing.blocks[side][&start].clone());
        if !pairing.pair(start, old, new) {
            return None;
        }
    }
    pairing.assembled(entry, last)
}

/// The statements of a block, and the block it goes on to after a last statement that does
/// not say.
#[derive(Clone, Debug, PartialEq)]
struct Body {
    stmts: Vec<Stmt>,
    next: Option<u64>,
}

/// What follows a paired block's last statement on both sides.
#[derive(Clone, Debug, PartialEq)]
enum Rest {
    None,
    Both(Box<Pair>),
    /// The rewritten side always branches, so the original's is not reached.
    Unreached(u64),
}

#[derive(Clone, Debug, PartialEq)]
struct Pair {
    old: Vec<Stmt>,
    new: Vec<Stmt>,
    rest: Rest,
}

impl Pair {
    /// How many statements both sides have in their place, but assignments.
    fn same(&self) -> usize {
        let [old, new] =
            [&self.old, &self.new].map(|stmts| stmts.iter().filter(|stmt| observable(stmt)));
        let here = old.zip(new).filter(|(old, new)| old == new).count();
        here + match &self.rest {
            Rest::Both(rest) => rest.same(),
            Rest::None | Rest::Unreached(_) => 0,
        }
    }
}

struct Pairing {
    blocks: [BTreeMap<u64, Body>; 2],
    found: BTreeMap<u64, Pair>,
    /// What each pair put into `found` took the place of, for taking it out again.
    replaced: Vec<(u64, Option<Pair>)>,
    /// The blocks whose pairs are being searched, each for the one before it.
    open: Vec<u64>,
    steps: usize,
    depth: usize,
}

fn jump(target: u64) -> Stmt {
    Stmt::branch(target)
}

/// The blocks a path reaches, each ending with where it goes unless a branch does; none
/// where control goes somewhere the blocks do not say.
fn bodies(blocks: &[Block]) -> Option<BTreeMap<u64, Body>> {
    let graph = cfg::Cfg::normal(blocks);
    let reached = graph.reached_within()?;
    let mut found = BTreeMap::new();
    for (index, block) in blocks.iter().enumerate() {
        if !reached[index] {
            continue;
        }
        let (last, inner) = match block.stmts.split_last() {
            Some((last, inner)) => (Some(last), inner),
            None => (None, &block.stmts[..]),
        };
        if inner
            .iter()
            .any(|stmt| !cfg::runs_on(Some(stmt)) || branches(stmt))
        {
            return None;
        }
        let mut body = Body {
            stmts: block.stmts.clone(),
            next: None,
        };
        if cfg::runs_on(last) {
            let next = blocks.get(index + 1)?.start;
            if last.is_some_and(branches) {
                body.next = Some(next);
            } else {
                body.stmts.push(jump(next));
            }
        }
        if found.insert(block.start, body).is_some() {
            return None;
        }
    }
    Some(found)
}

fn branches(stmt: &Stmt) -> bool {
    matches!(
        &stmt.kind,
        StmtKind::Brif { .. } | StmtKind::BrifFlags { .. }
    )
}

/// A branch to `target` that is always taken, or never.
fn decided(target: u64, taken: bool) -> Stmt {
    Stmt::branch_if(
        if taken { Cond::Eq } else { Cond::Ne },
        64,
        Expr::number(0),
        Expr::number(0),
        target,
    )
}

impl Pairing {
    /// Finds the pair that starts at `start`, unless it is another there already.
    fn pair(&mut self, start: u64, old: Body, new: Body) -> bool {
        let Some(pair) = self.matched(old, new, &mut [BTreeSet::new(), BTreeSet::new()]) else {
            return false;
        };
        let same = self.found.get(&start).is_none_or(|other| *other == pair);
        self.put(start, pair);
        same
    }

    fn put(&mut self, start: u64, pair: Pair) {
        let other = self.found.insert(start, pair);
        self.replaced.push((start, other));
    }

    /// Takes out the pairs found since `replaced` had `kept` entries, and gives them.
    fn undo(&mut self, kept: usize) -> Vec<(u64, Pair)> {
        let mut undone = Vec::new();
        while self.replaced.len() > kept {
            let (start, other) = self.replaced.pop().expect("more than are kept");
            let pair = match other {
                Some(other) => self.found.insert(start, other),
                None => self.found.remove(&start),
            };
            undone.push((start, pair.expect("a pair put there")));
        }
        undone.reverse();
        undone
    }

    /// `old` and `new` as they go on side by side, each jump to a block the other side does
    /// not have followed once at most.
    fn matched(&mut self, old: Body, new: Body, followed: &mut [BTreeSet<u64>; 2]) -> Option<Pair> {
        self.steps += 1;
        if self.steps > STEPS || self.depth == DEPTH {
            return None;
        }
        self.depth += 1;
        let pair = self.matched_within(old, new, followed);
        self.depth -= 1;
        pair
    }

    fn matched_within(
        &mut self,
        mut old: Body,
        mut new: Body,
        followed: &mut [BTreeSet<u64>; 2],
    ) -> Option<Pair> {
        loop {
            let absent = |side: usize, body: &Body| -> Option<u64> {
                let Some(Stmt {
                    kind: StmtKind::Br { target, .. },
                    ..
                }) = body.stmts.last()
                else {
                    return None;
                };
                (!self.blocks[1 - side].contains_key(target)).then_some(*target)
            };
            let (side, body, target) = if let Some(target) = absent(1, &new) {
                (1, &mut new, target)
            } else if let Some(target) = absent(0, &old) {
                (0, &mut old, target)
            } else {
                break;
            };
            if !followed[side].insert(target) {
                return None;
            }
            let goes = self.blocks[side].get(&target)?;
            body.stmts.pop();
            body.stmts.extend(goes.stmts.iter().cloned());
            body.next = goes.next;
        }
        let positions = |body: &Body| -> Vec<usize> {
            (0..body.stmts.len())
                .filter(|&at| observable(&body.stmts[at]))
                .collect()
        };
        let (old_at, new_at) = (positions(&old), positions(&new));
        let inner = old_at.len() - 1;
        if new_at.len() < old_at.len()
            || old_at[..inner]
                .iter()
                .zip(&new_at)
                .any(|(&a, &b)| !same_kind(&old.stmts[a], &new.stmts[b]))
        {
            return None;
        }
        let last = old.stmts.last()?.clone();
        let across = &new.stmts[new_at[inner]];
        if new_at.len() == old_at.len() && same_kind(&last, across) {
            let rest = match (old.next, new.next) {
                (None, None) => Rest::None,
                (Some(a), Some(b)) => Rest::Both(Box::new(self.matched(
                    going(a),
                    going(b),
                    &mut followed.clone(),
                )?)),
                _ => return None,
            };
            return Some(Pair {
                old: old.stmts,
                new: new.stmts,
                rest,
            });
        }
        // The rewritten side leaves the original's branch out: what it does after the
        // statements paired so far, it does wherever the original's branch goes.
        let from = inner.checked_sub(1).map_or(0, |before| new_at[before] + 1);
        // What the original assigns before its branch the rewritten side does before it too, so
        // that the two go on from the same values.
        let mut assigned = old.stmts[inner.checked_sub(1).map_or(0, |before| old_at[before] + 1)..]
            .iter()
            .filter(|stmt| !observable(stmt));
        let place = |stmt: &Stmt| match stmt {
            Stmt {
                at,
                kind: StmtKind::Assign { dest, .. },
            } => Some((dest.index, *at)),
            _ => None,
        };
        let before = new.stmts[from..]
            .iter()
            .take_while(|stmt| {
                place(stmt).is_some() && assigned.any(|other| place(other) == place(stmt))
            })
            .count();
        let left = Body {
            stmts: new.stmts.split_off(from + before),
            next: new.next,
        };
        match (&last, old.next) {
            (
                Stmt {
                    kind: StmtKind::Brif { target, .. },
                    ..
                },
                Some(next),
            ) => {
                let kept = self.replaced.len();
                let on = self.matched(going(next), left.clone(), &mut followed.clone());
                let past = self.undo(kept);
                let taken = self.taken(*target, left);
                // Where the rewritten side may be either way by its kinds of statements, the
                // statements it still has as they were tell.
                let on = match (on, &taken) {
                    (Some(on), Some((_, there))) => match on.same().cmp(there) {
                        Ordering::Greater => Some(on),
                        Ordering::Less => None,
                        Ordering::Equal => return None,
                    },
                    (on, _) => on,
                };
                if let Some(on) = on {
                    self.undo(kept);
                    for (start, pair) in past {
                        self.put(start, pair);
                    }
                    new.stmts.push(decided(*target, false));
                    return Some(Pair {
                        old: old.stmts,
                        new: new.stmts,
                        rest: Rest::Both(Box::new(on)),
                    });
                }
                new.stmts.extend(taken?.0);
                new.stmts.push(decided(*target, true));
                Some(Pair {
                    old: old.stmts,
                    new: new.stmts,
                    rest: Rest::Unreached(next),
                })
            }
            (
                Stmt {
                    kind:
                        StmtKind::Switch {
                            width,
                            cases,
                            default,
                            ..
                        },
                    ..
                },
                None,
            ) => {
                let other = (0..=cases.len() as i64).find(|&number| {
                    let held = case(number, *width);
                    held == number as u64 && cases.iter().all(|(it, _)| case(*it, *width) != held)
                });
                let mut tried = BTreeSet::new();
                let kept = self.replaced.len();
                let mut found = Vec::new();
                for (number, target) in cases.iter().copied().chain(other.zip(*default)) {
                    if tried.insert(target)
                        && let Some((_, same)) = self.taken(target, left.clone())
                    {
                        found.push((same, number, target));
                    }
                    self.undo(kept);
                }
                // As with a branch, the statements it still has as they were tell the way.
                let &(most, number, target) = found.iter().max()?;
                if found.iter().filter(|(same, ..)| *same == most).count() > 1 {
                    return None;
                }
                new.stmts.extend(self.taken(target, left)?.0);
                let mut switch = last.clone();
                if let StmtKind::Switch { index, .. } = &mut switch.kind {
                    *index = Expr::number(number as u64);
                }
                new.stmts.push(switch);
                Some(Pair {
                    old: old.stmts,
                    new: new.stmts,
                    rest: Rest::None,
                })
            }
            _ => None,
        }
    }

    /// What the rewritten side still assigns before it goes where the original's branch to
    /// `target` does, if `left` goes there: by a jump, or as it holds that block itself. With
    /// it, how many statements are the same there.
    fn taken(&mut self, target: u64, left: Body) -> Option<(Vec<Stmt>, usize)> {
        if let Some((
            Stmt {
                kind: StmtKind::Br { target: goes, .. },
                ..
            },
            assigned,
        )) = left.stmts.split_last()
            && *goes == target
            && !assigned.iter().any(observable)
        {
            return Some((assigned.to_vec(), 1));
        }
        // A block searched inside its own search goes on without end.
        if self.blocks[1].contains_key(&target) || self.open.contains(&target) {
            return None;
        }
        let kept = self.replaced.len();
        let old = self.blocks[0].get(&target)?.clone();
        self.open.push(target);
        let paired = self.pair(target, old, left);
        self.open.pop();
        if !paired {
            self.undo(kept);
            return None;
        }
        Some((Vec::new(), self.found[&target].same()))
    }

    /// The blocks found, and those only the original has where a branch left out goes.
    fn assembled(mut self, entry: u64, last: u64) -> Option<Paired> {
        let mut paired = Paired {
            before: Vec::new(),
            after: Vec::new(),
            unreached: BTreeSet::new(),
        };
        let mut pending: Vec<u64> = self.found.keys().copied().collect();
        // The function starts in its first block.
        pending.retain(|&start| start != entry);
        pending.push(entry);
        let mut placed = BTreeSet::new();
        let mut fresh = last;
        while let Some(start) = pending.pop() {
            if !placed.insert(start) {
                continue;
            }
            let mut pair = match self.found.remove(&start) {
                Some(pair) => pair,
                None => {
                    let body = self.blocks[0].get(&start)?;
                    paired.unreached.insert(start);
                    Pair {
                        old: body.stmts.clone(),
                        new: body.stmts.clone(),
                        rest: body.next.map_or(Rest::None, Rest::Unreached),
                    }
                }
            };
            let mut at = start;
            loop {
                pending.extend(pair.old.iter().flat_map(Stmt::targets).copied());
                paired.before.push(Block {
                    start: at,
                    stmts: pair.old,
                });
                paired.after.push(Block {
                    start: at,
                    stmts: pair.new,
                });
                if pair.rest == Rest::None {
                    break;
                }
                fresh = fresh.checked_add(1)?;
                at = fresh;
                pair = match pair.rest {
                    Rest::Both(rest) => *rest,
                    Rest::Unreached(next) => {
                        paired.unreached.insert(at);
                        Pair {
                            old: vec![jump(next)],
                            new: vec![jump(next)],
                            rest: Rest::None,
                        }
                    }
                    Rest::None => unreachable!("gone on from"),
                };
            }
        }
        Some(paired)
    }
}

fn going(next: u64) -> Body {
    Body {
        stmts: vec![jump(next)],
        next: None,
    }
}
