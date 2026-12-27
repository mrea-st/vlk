//! Which of the values a function stores in its frame are its own rather than
//! arguments of a call: those it loads again, and those at or above an address in
//! the frame that something may reach them by.

use rustc_hash::FxHashSet;
use vlk_arch::arch::RegisterIndex;

use vlk_ir::ir::cfg::{Cfg, Place, backward};
use vlk_ir::ir::frame::{Address, State, Value};
use vlk_ir::ir::{Call, Expr, Stmt, StmtKind};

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

/// Whether the load at `at` only takes a word off the stack as the function returns: a pop
/// into a register that nothing reads after. The second result register is one only beside
/// the first.
fn releases(code: &Code<'_>, at: Place) -> bool {
    let stmts = &code.blocks[at.block].stmts;
    let StmtKind::Assign { dest, .. } = &stmts[at.position].kind else {
        return false;
    };
    let (register, convention) = (dest.index, code.convention);
    let returns = matches!(
        stmts.last().map(|stmt| &stmt.kind),
        Some(StmtKind::Ret { .. })
    );
    let popped = stmts[at.position..]
        .iter()
        .skip(1)
        .take_while(|stmt| stmt.at == stmts[at.position].at)
        .any(|stmt| {
            let sp = vlk_arch::arch::stack_pointer(code.isa);
            vlk_ir::ir::visit::statement_writes_register(stmt, sp)
        });
    let first_loaded = || {
        let first = convention.results().first();
        stmts.iter().any(|stmt| {
            matches!(&stmt.kind, StmtKind::Assign { dest, value: Expr::Load { .. } }
                if Some(&dest.index) == first)
        })
    };
    returns
        && popped
        && convention.clobbers_register(None, register)
        && !(convention.results().contains(&register) && first_loaded())
        && !stmts[at.position + 1..]
            .iter()
            .any(|stmt| vlk_ir::ir::visit::statement_reads_register(stmt, register))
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
                own.collect(at, &state, stmt, program);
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
        own.accesses
            .retain(|access| access.stores || !releases(code, access.at));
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

    fn collect(&mut self, at: Place, state: &State, stmt: &Stmt, program: Option<&Program>) {
        match &stmt.kind {
            StmtKind::Assign { value, .. } => {
                self.read(at, state, value, state.value(value).in_frame().is_none());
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
                    .and_then(|_| convention.indirect_result());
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
