use rustc_hash::FxHashMap;
use vlk_arch::arch::RegisterIndex;

use vlk_base::target::Isa;
use vlk_ir::ir::cfg::{Cfg, Place, analysis, forward_on_known_ways, has_unknown_cases, replace};
use vlk_ir::ir::frame::{Address, Base, Frame, Rules, State, Value};
use vlk_ir::ir::memory::sp_offset;
use vlk_ir::ir::{Block, Expr, Stmt, StmtKind};
use vlk_types::types::{CallKind, Convention};

#[derive(Default)]
pub(super) struct StackFrame {
    pub(super) offsets: Vec<i64>,
    /// How many bytes of each argument the body reads, under Go's assembly
    /// ABI; eight elsewhere.
    pub(super) widths: Vec<u8>,
    /// For each argument the body reads memory through, the width of the
    /// first such access: the argument is a pointer to that element.
    pub(super) pointees: Vec<Option<u8>>,
    pub(super) results: Vec<(i64, u8)>,
    /// The bytes the arguments and results take under Go's assembly ABI, where every
    /// access to the caller's frame is followed.
    pub(super) bytes: Option<u32>,
    /// The arguments an x87 load reads as an extended value, by the offset
    /// of their significand.
    pub(super) extended: Vec<i64>,
    /// The body reads past the slots that are followed, so its arguments are not known.
    pub(super) unknown: bool,
    /// The first argument whose address the body keeps or hands on: it may read more there
    /// than `offsets` lists.
    pub(super) reached: Option<usize>,
}

/// The slots followed: an offset in the code would else decide how many there are.
const STACK_SLOTS: usize = 64;

type Written = [u8; STACK_SLOTS];

struct CallerFrame {
    isa: Isa,
    start: i64,
    slot_bytes: i64,
    go_assembly: bool,
    /// Whether every argument is on the stack, of the callees too.
    passes_on_stack: bool,
    /// Whether the body may write an argument's slot before reading it:
    /// then only a read of bytes it has not written reads an argument.
    tracks_writes: bool,
}

#[derive(Default)]
struct FrameUses {
    last: Option<i64>,
    extent: FxHashMap<i64, i64>,
    written: Vec<(i64, i64)>,
    handed: Vec<i64>,
    /// The first argument whose address a callee gets.
    given: Option<i64>,
    /// The addresses of arguments put in a register or in memory.
    kept: Vec<i64>,
    /// A callee gets the address of the first argument.
    hands_first: bool,
    pointees: FxHashMap<i64, u8>,
    extended: std::collections::BTreeSet<i64>,
    beyond: bool,
    /// Something may reach the caller's frame at a place not known.
    lost: bool,
    /// The body writes the slot of an argument.
    overwrites: bool,
}

/// Arguments are loads from the caller's frame up to the last one read, or the first
/// alone where the body only hands on its address. Under Go's
/// assembly ABI results follow: what the body writes past the last argument read, or
/// a slot whose address it hands to a call.
pub(super) fn stack_arguments(
    blocks: &[Block],
    landing_pads: &[(u64, Vec<(u64, u64)>)],
    isa: Isa,
    convention: Convention,
) -> StackFrame {
    let Some(start) = convention.stack_arguments() else {
        return StackFrame::default();
    };
    if blocks.is_empty() {
        return StackFrame::default();
    }
    let caller = CallerFrame {
        isa,
        start,
        slot_bytes: i64::from(vlk_arch::arch::pointer_bytes(isa)),
        go_assembly: convention.go_assembly(),
        passes_on_stack: convention.arguments().is_empty() && !convention.go_assembly(),
        tracks_writes: matches!(
            convention,
            Convention::Aapcs32
                | Convention::AppleArm32
                | Convention::Aapcs64
                | Convention::AppleArm64
                | Convention::WindowsArm64
                | Convention::Lp64
                | Convention::Ilp32
                | Convention::O32
                | Convention::N64
                | Convention::PowerPc
                | Convention::Elfv2
                | Convention::GoAmd64
                | Convention::GoArm64
        ),
    };
    let cfg = Cfg::open(blocks, landing_pads);
    let rules = Rules::new(isa, convention, convention.entry_alignment());
    let frame = Frame::new(blocks, &cfg, rules);
    let scanned = |written: &dyn Fn(usize) -> Option<Written>| {
        let mut uses = FrameUses::default();
        for block in 0..blocks.len() {
            if let (Some(state), Some(written)) = (frame.entry(block), written(block)) {
                caller.scan(blocks, block, state.clone(), written, true, &mut uses);
            }
        }
        uses
    };
    // Most bodies write no slot of an argument: then no block is entered with one written.
    let mut uses = scanned(&|_| Some([0; STACK_SLOTS]));
    if uses.overwrites || blocks.iter().any(has_unknown_cases) {
        let written = caller.written(blocks, &cfg, &frame);
        uses = scanned(&|block| written[block]);
    }
    // A way back to the first block can make its frame unknown, but not what it
    // reads when it runs first.
    let first = frame.start().clone();
    caller.scan(blocks, 0, first, [0; STACK_SLOTS], false, &mut uses);
    caller.arguments_and_results(&uses, convention.results().len())
}

impl CallerFrame {
    fn slot(&self, at: i64) -> i64 {
        at - (at - self.start).rem_euclid(self.slot_bytes)
    }

    /// Where in the caller's frame `addr` points.
    fn located(&self, addr: &Expr, state: &State) -> Option<i64> {
        state
            .stack(addr)
            .filter(|at| *at >= self.start && at - self.start < 8 * STACK_SLOTS as i64)
    }

    /// Whether `width` bytes at `value` may lie in the caller's frame, at no known place.
    fn loses(&self, value: Value, width: u8) -> bool {
        let (from, offset) = match value {
            Value::At(Address { base, offset }) => match base {
                Base::Stack => return offset >= self.start + 8 * STACK_SLOTS as i64,
                Base::Moved { below, .. } => (below, offset),
                Base::Entry(_) | Base::Zero => return false,
            },
            Value::MayPoint => return true,
            Value::Outside => return false,
        };
        from.and_then(|from| from.checked_add(offset)?.checked_add(i64::from(width)))
            .is_none_or(|end| end > self.start)
    }

    /// Whether what `stmt` hands to other code may reach the caller's frame.
    fn hands_caller(&self, stmt: &Stmt, state: &State) -> bool {
        match &stmt.kind {
            StmtKind::Call(call) if call.kind == CallKind::Tail => true,
            StmtKind::Call(_) | StmtKind::Machine { .. } => {
                let sp = vlk_arch::arch::stack_pointer(self.isa);
                let through = usize::from(stmt.plain_machine_memory().is_some());
                let named = stmt.operands().into_iter().skip(through);
                let unnamed = stmt.unnamed_call_reads();
                named
                    .map(|operand| state.value(operand))
                    .chain(
                        unnamed
                            .filter(|register| *register != sp)
                            .map(|register| state.register(register)),
                    )
                    .any(|value| {
                        self.loses(value, 1) || value.stack().is_some_and(|at| at >= self.start)
                    })
            }
            StmtKind::Unsupported { .. } => true,
            _ => false,
        }
    }

    fn bounded_bytes(&self, at: i64, width: u8) -> Option<std::ops::Range<i64>> {
        if !matches!(width, 1 | 2 | 4 | 8) {
            return None;
        }
        let end = at.checked_add(i64::from(width))?;
        (end <= self.start + 8 * STACK_SLOTS as i64).then_some(at..end)
    }

    /// The bytes of the arguments `stmt` stores to, where that is followed.
    fn stored(&self, stmt: &Stmt, state: &State) -> Option<std::ops::Range<i64>> {
        match &stmt.kind {
            StmtKind::Store { addr, width, .. } if self.tracks_writes => {
                self.bounded_bytes(self.located(addr, state)?, *width)
            }
            _ => None,
        }
    }

    /// The bytes of the arguments the body has written wherever each block is entered, none
    /// for one no known way leads to.
    fn written(&self, blocks: &[Block], cfg: &Cfg, frame: &Frame) -> Vec<Option<Written>> {
        let mut stores: FxHashMap<Place, std::ops::Range<i64>> = FxHashMap::default();
        frame.visit(blocks, |state, at, stmt| {
            if let Some(bytes) = self.stored(stmt, state) {
                stores.insert(at, bytes);
            }
        });
        forward_on_known_ways(
            &mut analysis(
                |written: &mut Written, at, _| {
                    if let Some(bytes) = stores.get(&at) {
                        self.write(written, bytes.clone());
                    }
                },
                |known, other| {
                    let both = std::array::from_fn(|slot| known[slot] & other[slot]);
                    replace(known, both)
                },
            ),
            blocks,
            cfg,
            [(0, [0; STACK_SLOTS])],
        )
    }

    fn write(&self, written: &mut Written, bytes: std::ops::Range<i64>) {
        for at in bytes {
            let byte = (at - self.start) as usize;
            written[byte / 8] |= 1 << (byte % 8);
        }
    }

    fn scan(
        &self,
        blocks: &[Block],
        block: usize,
        mut state: State,
        mut initialized: Written,
        effects: bool,
        uses: &mut FrameUses,
    ) {
        // Registers that hold an argument loaded from its slot.
        let mut arguments: FxHashMap<RegisterIndex, i64> = FxHashMap::default();
        let sp = vlk_arch::arch::stack_pointer(self.isa);
        // A return under Go's assembly ABI pops nothing.
        let restored = self
            .go_assembly
            .then(|| restored(&blocks[block].stmts, sp))
            .flatten();
        for (position, stmt) in blocks[block].stmts.iter().enumerate() {
            let loads = vlk_ir::ir::visit::statement_loads(stmt);
            let stored = match &stmt.kind {
                StmtKind::Store { addr, width, .. } => Some((addr, *width)),
                _ => None,
            };
            for (addr, width) in loads.iter().copied().chain(stored) {
                uses.lost |= self.go_assembly && self.loses(state.value(addr), width);
                if let Some(slot) = self.argument_base(addr, &state, &arguments) {
                    uses.pointees.entry(slot).or_insert(width);
                }
            }
            if let StmtKind::Assign {
                dest,
                value: Expr::Load { addr, width: 8, .. },
                ..
            } = &stmt.kind
                && matches!(self.isa, Isa::I386 | Isa::X86_64)
                && dest.index == vlk_arch::arch::x86::st(0, false)
                && let Some(at) = self.located(addr, &state)
            {
                uses.extended.insert(at);
            }
            let loaded = match &stmt.kind {
                StmtKind::Assign { dest, value, .. } => {
                    Some((dest.index, self.argument_value(value, &state)))
                }
                _ => None,
            };
            for &(addr, width) in &loads {
                uses.beyond |= state
                    .stack(addr)
                    .and_then(|at| at.checked_add(i64::from(width)))
                    .is_some_and(|end| end > self.start + 8 * STACK_SLOTS as i64);
                let Some(at) = self.located(addr, &state) else {
                    continue;
                };
                if self.tracks_writes {
                    if let Some(bytes) = self.bounded_bytes(at, width)
                        && let Some(needed) = bytes.rev().find(|at| {
                            let byte = (at - self.start) as usize;
                            initialized[byte / 8] & (1 << (byte % 8)) == 0
                        })
                    {
                        uses.last = uses.last.max(Some(self.slot(needed)));
                    }
                } else {
                    // A read wider than a slot reads the slots after it too.
                    let end = at.saturating_add(i64::from(width).max(1) - 1);
                    uses.last = uses.last.max(Some(self.slot(end)));
                }
                if self.go_assembly {
                    let reach = uses.extent.entry(self.slot(at)).or_default();
                    *reach = (*reach).max(at - self.slot(at) + i64::from(width));
                }
            }
            uses.lost |= self.go_assembly && self.hands_caller(stmt, &state);
            if !self.go_assembly && !self.passes_on_stack {
                self.reach(stmt, &state, uses);
            }
            match &stmt.kind {
                StmtKind::Store { addr, width, .. } if self.go_assembly && effects => {
                    if let Some(at) = self.located(addr, &state) {
                        uses.written.push((at, i64::from(*width)));
                    }
                }
                StmtKind::Call(_) if self.go_assembly && effects => {
                    vlk_ir::ir::visit::for_each_read(stmt, |register| {
                        let at = state.register(register).stack();
                        let handed = at.filter(|at| *at >= self.start);
                        uses.handed.extend(handed.map(|at| self.slot(at)));
                    });
                }
                StmtKind::Call(_) if self.passes_on_stack => {
                    uses.hands_first |= self.hands_first(&state);
                }
                _ => {}
            }
            if let Some(bytes) = self.stored(stmt, &state) {
                uses.overwrites = true;
                self.write(&mut initialized, bytes);
            }
            state.step(Place { block, position }, stmt);
            if let Some((at, offset)) = restored
                && at == position
                && state.displacement().is_none()
            {
                state.place_stack_pointer(offset);
            }
            arguments.retain(|register, _| {
                !vlk_ir::ir::visit::statement_writes_register(stmt, *register)
            });
            if let Some((register, Some(slot))) = loaded {
                arguments.insert(register, slot);
            }
        }
    }

    /// Notes the addresses of arguments that `stmt` hands to a callee or keeps.
    fn reach(&self, stmt: &Stmt, state: &State, uses: &mut FrameUses) {
        let argument = |value: Value| value.stack().filter(|at| *at >= self.start);
        match &stmt.kind {
            StmtKind::Call(call) => {
                let values: Vec<Value> = match &call.args {
                    Some(args) => args.iter().map(|arg| state.value(arg)).collect(),
                    None => (call.convention.arguments().iter())
                        .map(|register| state.register(*register))
                        .collect(),
                };
                let given = values.into_iter().filter_map(argument);
                uses.given = given.chain(uses.given).min();
            }
            StmtKind::Store { value, .. } => uses.kept.extend(argument(state.value(value))),
            StmtKind::Assign { dest, value }
                if dest.index != vlk_arch::arch::stack_pointer(self.isa)
                    && dest.index != vlk_arch::arch::frame_pointer(self.isa) =>
            {
                uses.kept.extend(argument(state.value(value)));
            }
            _ => {}
        }
    }

    /// Whether a call at `state` gets the address of the first argument, which no
    /// list of further ones starts at: C names an argument before it. A function that
    /// aligns its stack keeps that address for itself, but its calls are at no known
    /// distance from the entry.
    fn hands_first(&self, state: &State) -> bool {
        let Some(sp) = state.displacement() else {
            return false;
        };
        (sp..0)
            .step_by(self.slot_bytes as usize)
            .take(STACK_SLOTS)
            .any(|at| {
                state
                    .slot(Address::stack(at), self.slot_bytes as u8)
                    .is_some_and(|held| held.stack() == Some(self.start))
            })
    }

    /// The argument slot an address is based on, when the argument's value
    /// is the base.
    fn argument_base(
        &self,
        addr: &Expr,
        state: &State,
        arguments: &FxHashMap<RegisterIndex, i64>,
    ) -> Option<i64> {
        match vlk_ir::ir::visit::low_word(addr) {
            Expr::Reg { index, .. } => arguments.get(index).copied(),
            // Of two arguments added, which is the base is unknown.
            Expr::Bin {
                op: vlk_ir::ir::BinOp::Add,
                lhs,
                rhs,
                ..
            } if !lhs.is_address() && !rhs.is_address() => match (
                self.argument_base(lhs, state, arguments),
                self.argument_base(rhs, state, arguments),
            ) {
                (Some(slot), None) | (None, Some(slot)) => Some(slot),
                _ => None,
            },
            Expr::Bin {
                op: vlk_ir::ir::BinOp::Sub,
                lhs,
                ..
            } => self.argument_base(lhs, state, arguments),
            _ => self.argument_value(addr, state),
        }
    }

    /// The argument slot a whole-slot load reads.
    fn argument_value(&self, value: &Expr, state: &State) -> Option<i64> {
        let Expr::Load { addr, width, .. } = vlk_ir::ir::visit::low_word(value) else {
            return None;
        };
        self.located(addr, state).filter(|at| {
            i64::from(*width) == self.slot_bytes && (at - self.start) % self.slot_bytes == 0
        })
    }

    fn arguments_and_results(&self, uses: &FrameUses, result_limit: usize) -> StackFrame {
        if uses.beyond {
            return StackFrame {
                unknown: true,
                ..StackFrame::default()
            };
        }
        let last = uses.last.or(uses.hands_first.then_some(self.start));
        // The end of the frame is the address of the first argument too.
        let kept = (uses.kept.iter().copied())
            .filter(|at| *at > self.start && last.is_none_or(|last| *at > last));
        let reached = kept.chain(uses.given).min();
        // A result follows every argument read. An address handed on may be
        // that of the arguments, unless some argument is read before it.
        let past = |at: i64| last.is_none_or(|last| at > last);
        let first = uses
            .written
            .iter()
            .map(|(at, _)| self.slot(*at))
            .filter(|at| past(*at))
            .chain(
                uses.handed
                    .iter()
                    .copied()
                    .filter(|at| last.is_some() && past(*at)),
            )
            .min();
        let step = self.slot_bytes as usize;
        let offsets: Vec<i64> = match (first, last) {
            (Some(first), _) => (self.start..first).step_by(step).collect(),
            (None, Some(last)) => (self.start..=last).step_by(step).collect(),
            (None, None) => Vec::new(),
        };
        let widths = offsets
            .iter()
            .map(|at| match uses.extent.get(at) {
                Some(reach) => (*reach as u64).next_power_of_two().min(8) as u8,
                None => self.slot_bytes as u8,
            })
            .collect();
        let results = first.map_or_else(Vec::new, |first| {
            results_from(first, &uses.written, &uses.handed, result_limit)
        });
        let bytes = (self.go_assembly && !uses.lost)
            .then(|| {
                let read = uses.extent.iter().map(|(at, reach)| at + reach);
                let written = uses.written.iter().map(|(at, width)| at + width);
                let end = read.chain(written).max().unwrap_or(self.start);
                u32::try_from(end - self.start).ok()
            })
            .flatten();
        let pointees = offsets
            .iter()
            .map(|at| uses.pointees.get(at).copied())
            .collect();
        StackFrame {
            extended: uses
                .extended
                .iter()
                .copied()
                .filter(|at| offsets.contains(at))
                .collect(),
            offsets,
            widths,
            pointees,
            results,
            bytes,
            unknown: false,
            reached: reached.map(|at| ((at - self.start) / self.slot_bytes) as usize),
        }
    }
}

/// The statement that takes the stack pointer from elsewhere before the return that ends
/// `stmts`, as from where it was kept while a callee ran on another stack, and how far that
/// is past its value on entry, which it has again at the return.
fn restored(stmts: &[Stmt], sp: RegisterIndex) -> Option<(usize, i64)> {
    let (
        Stmt {
            kind: StmtKind::Ret { .. },
            ..
        },
        before,
    ) = stmts.split_last()?
    else {
        return None;
    };
    let mut offset = 0;
    for (position, stmt) in before.iter().enumerate().rev() {
        if !vlk_ir::ir::visit::statement_writes_register(stmt, sp) {
            continue;
        }
        let StmtKind::Assign { value, .. } = &stmt.kind else {
            return None;
        };
        match sp_offset(value, sp) {
            Some(by) => offset -= by,
            None => {
                let elsewhere = matches!(value, Expr::Reg { .. } | Expr::Load { .. });
                return elsewhere.then_some((position, offset));
            }
        }
    }
    None
}

/// The results at `first` and after: the written bytes and the slots handed
/// to a call, joined where they overlap. Empty when one of them is not a
/// value a register holds, aligned to its size.
fn results_from(
    first: i64,
    written: &[(i64, i64)],
    handed: &[i64],
    limit: usize,
) -> Vec<(i64, u8)> {
    // A result handed on is written whole.
    let mut fields: Vec<(i64, i64)> = written
        .iter()
        .copied()
        .chain(handed.iter().map(|at| (*at, 8)))
        .filter(|(at, _)| *at >= first)
        .map(|(at, width)| (at, at + width))
        .collect();
    fields.sort_unstable();
    let mut merged: Vec<(i64, i64)> = Vec::new();
    for (from, to) in fields {
        match merged.last_mut() {
            Some(last) if from < last.1 => last.1 = last.1.max(to),
            _ => merged.push((from, to)),
        }
    }
    if merged.iter().any(|(from, to)| {
        let width = to - from;
        !matches!(width, 1 | 2 | 4 | 8) || from % width != 0
    }) {
        return Vec::new();
    }
    merged
        .into_iter()
        .take(limit)
        .map(|(from, to)| (from, (to - from) as u8))
        .collect()
}
