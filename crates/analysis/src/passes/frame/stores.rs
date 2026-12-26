//! Stores to the frame that nothing reads.

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;

use vlk_ir::ir::cfg::{Cfg, Place, backward};
use vlk_ir::ir::frame::{Address, Base, Frame, Rules, State, VolatileSlots};
use vlk_ir::ir::va_list::is_list_access;
use vlk_ir::ir::visit::{children, for_each_write, statement_loads, statement_writes_register};
use vlk_ir::ir::{Call, Expr, FunctionIr, Stmt, StmtKind};

use crate::passes::memory::{private_place, spill_range};

/// Removes the stores to the function's own part of the stack whose bytes no path reads
/// before they are stored again or the function returns.
pub fn drop_dead_frame_stores(ir: &mut FunctionIr) {
    crate::observer::checked("passes::frame::drop_dead_frame_stores", ir, unchecked)
}

/// A set of bytes of the frame, by their numbers.
type Bytes = Vec<u64>;

/// What a statement does with the bytes of the frame that are stored to.
#[derive(Default)]
struct Effect {
    /// It may read these.
    reads: Vec<usize>,
    /// It stores these, whole.
    writes: Vec<usize>,
    /// It may read any.
    reads_all: bool,
    /// It counts the addresses of this base from elsewhere than before.
    moves: Option<Base>,
    /// It only stores to these.
    droppable: bool,
}

fn unchecked(ir: &mut FunctionIr) {
    if !may_store_to_frame(ir) {
        return;
    }
    let cfg = Cfg::of(ir);
    let frame = Frame::new(&ir.code.blocks, &cfg, Rules::of(ir));
    let spills = spill_range(ir);
    let volatile = VolatileSlots::of(ir);
    let pushed = pushes_of_nothing(ir, &cfg);
    let droppable = |at: Address, bytes: u8, place: Place| {
        !volatile.accessed(at, bytes) || place.block == 0 && pushed.contains(&place.position)
    };
    let mut numbers: FxHashMap<Address, usize> = FxHashMap::default();
    frame.visit(&ir.code.blocks, |state, place, stmt| {
        if let StmtKind::Store { addr, width, .. } = &stmt.kind
            && let Some(at) = state.value(addr).in_frame()
            && private_place(at, *width, spills)
            && droppable(at, *width, place)
        {
            for byte in bytes(at, *width) {
                let next = numbers.len();
                numbers.entry(byte).or_insert(next);
            }
        }
    });
    if numbers.is_empty() {
        return;
    }
    // Addresses counted from different places may name the same bytes.
    let mixed = numbers.keys().any(|byte| byte.base != Base::Stack);
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let mut effects: Vec<Vec<Effect>> = ir.code.blocks.iter().map(|_| Vec::new()).collect();
    frame.visit(&ir.code.blocks, |state, place, stmt| {
        let mut effect = Effect::of(state, place, stmt, &numbers, mixed, sp);
        if let StmtKind::Store { addr, width, .. } = &stmt.kind
            && let Some(at) = state.value(addr).in_frame()
        {
            effect.droppable &= droppable(at, *width, place);
        }
        effects[place.block].push(effect);
    });
    let words = numbers.len().div_ceil(64);
    // Goes from the end of `block` to its start and gives `see` the places of the stores
    // that nothing reads.
    let walk = |block: usize, entering: &[Bytes], live: &mut Bytes, see: &mut dyn FnMut(Place)| {
        // Code no known path leads to has no known frame.
        let known = frame.entry(block).is_some() && !cfg.leaves(block);
        live.fill(if known { 0 } else { u64::MAX });
        for next in cfg.branches(block) {
            add(live, &entering[*next]);
        }
        let mut unwinds = cfg.unwinds[block].iter().rev().peekable();
        for (position, effect) in effects[block].iter().enumerate().rev() {
            if effect.dropped(live) {
                see(Place { block, position });
            } else {
                effect.before(&numbers, live);
            }
            while let Some(unwind) = unwinds.next_if(|unwind| unwind.position == position) {
                add(live, &entering[unwind.pad]);
            }
        }
    };
    let entering = backward(&cfg, &vec![0u64; words], |block, entering, live| {
        walk(block, entering, live, &mut |_| {});
    });
    let mut dead: FxHashSet<Place> = FxHashSet::default();
    let mut live: Bytes = vec![0; words];
    for block in 0..cfg.len() {
        walk(block, &entering, &mut live, &mut |place| {
            dead.insert(place);
        });
    }
    if !dead.is_empty() {
        crate::passes::dce::remove(ir, |place| dead.contains(&place));
    }
}

/// Whether a store may be to the frame: where one is, its address or what a register or a
/// slot was given is counted from the stack pointer.
pub(crate) fn may_store_to_frame(ir: &FunctionIr) -> bool {
    fn counted(expr: &Expr, sp: RegisterIndex) -> bool {
        match expr {
            Expr::Reg { index, .. } => *index == sp,
            Expr::Load { .. } => false,
            _ => (children(expr).into_iter()).any(|child| counted(child, sp)),
        }
    }
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let (mut stores, mut framed) = (false, false);
    let mut stmts = ir.code.blocks.iter().flat_map(|block| &block.stmts);
    stmts.any(|stmt| {
        match &stmt.kind {
            StmtKind::Store { addr, value, .. } => {
                stores = true;
                framed |= counted(addr, sp) || counted(value, sp);
            }
            StmtKind::Assign { dest, value } if dest.index != sp => framed |= counted(value, sp),
            StmtKind::Call(_) => {
                let mut kept = stmt.preserved_output_sources().into_iter();
                framed |= kept.any(|(_, source)| source == sp);
            }
            _ => {}
        }
        stores && framed
    })
}

/// The stores of the first block, by position, of registers that hold nothing of the
/// function's: a compiler makes room for a local by pushing one.
fn pushes_of_nothing(ir: &FunctionIr, cfg: &Cfg) -> Vec<usize> {
    let mut written: FxHashSet<RegisterIndex> = ir
        .declaration
        .params
        .iter()
        .map(|param| param.index)
        .collect();
    let mut found = Vec::new();
    if ir.code.blocks.is_empty() || !cfg.predecessors[0].is_empty() {
        return found;
    }
    for (position, stmt) in ir.code.blocks[0].stmts.iter().enumerate() {
        if let StmtKind::Store {
            value: Expr::Reg { index, .. },
            ..
        } = &stmt.kind
            && !written.contains(index)
        {
            found.push(position);
        }
        for_each_write(stmt, |register| {
            written.insert(register);
        });
    }
    found
}

fn add(live: &mut Bytes, other: &Bytes) {
    for (word, other) in live.iter_mut().zip(other) {
        *word |= other;
    }
}

/// Whether each byte of the caller's frame is one of those Go's function table gives a
/// callee of its assembly for arguments, past the ones the call names.
fn unnamed_arguments(state: &State, stmt: &Stmt) -> Option<impl Fn(Address) -> bool + use<>> {
    let StmtKind::Call(Call {
        args: Some(args),
        convention,
        argument_bytes: Some(bytes),
        stack_depth,
        ..
    }) = &stmt.kind
    else {
        return None;
    };
    let sp = state.stack_pointer()?;
    let depth = i64::try_from(*stack_depth).ok()?;
    let start = convention.stack_arguments()? - convention.pushed_by_call() - depth;
    let named = i64::try_from(args.len()).ok()? * convention.stack_slot_bytes();
    let unnamed = start + named..start + i64::from(*bytes);
    Some(move |byte: Address| {
        byte.base != sp.base || unnamed.contains(&byte.offset.saturating_sub(sp.offset))
    })
}

impl Effect {
    fn of(
        state: &State,
        place: Place,
        stmt: &Stmt,
        numbers: &FxHashMap<Address, usize>,
        mixed: bool,
        sp: RegisterIndex,
    ) -> Self {
        let unnamed = unnamed_arguments(state, stmt);
        // A callee whose arguments are not known may read any that were pushed for it, and
        // code that has an address in the frame reads what it likes.
        let mut effect = Self {
            reads_all: is_list_access(stmt)
                || matches!(
                    &stmt.kind,
                    StmtKind::Unsupported { .. } | StmtKind::Call(Call { args: None, .. })
                )
                || matches!(&stmt.kind, StmtKind::Call(_) | StmtKind::Machine { .. })
                    && state.escaped_after(stmt),
            ..Self::default()
        };
        if let Some(unnamed) = unnamed {
            effect.reads.extend(
                numbers
                    .iter()
                    .filter(|(byte, _)| unnamed(**byte))
                    .map(|(_, number)| number),
            );
        }
        let read = stmt
            .machine_memory()
            .filter(|(_, accessed)| accessed.reads)
            .map(|(addr, accessed)| (addr, accessed.bytes));
        for (addr, width) in statement_loads(stmt).into_iter().chain(read) {
            let at = state.value(addr);
            match at.in_frame() {
                Some(at) => {
                    let named = bytes(at, width).filter_map(|byte| numbers.get(&byte));
                    let other = numbers
                        .iter()
                        .filter(|(byte, _)| mixed && !byte.apart(1, at, width))
                        .map(|(_, number)| number);
                    effect.reads.extend(named.chain(other));
                }
                None => effect.reads_all |= at.may_point(),
            }
        }
        if let StmtKind::Store { addr, width, .. } = &stmt.kind
            && let Some(at) = state.value(addr).in_frame()
        {
            effect.writes = bytes(at, *width)
                .filter_map(|byte| numbers.get(&byte).copied())
                .collect();
            effect.droppable = effect.writes.len() == usize::from(*width);
        }
        if statement_writes_register(stmt, sp) {
            let mut after = state.clone();
            after.step(place, stmt);
            effect.moves = after
                .stack_pointer()
                .map(|sp| sp.base)
                .filter(|base| matches!(base, Base::Moved { at, .. } if *at == place));
        }
        effect
    }

    fn dropped(&self, live: &Bytes) -> bool {
        self.droppable
            && !self
                .writes
                .iter()
                .any(|byte| live[byte / 64] >> (byte % 64) & 1 != 0)
    }

    /// Goes from what is read after it to what is read before it.
    fn before(&self, numbers: &FxHashMap<Address, usize>, live: &mut Bytes) {
        for byte in &self.writes {
            live[byte / 64] &= !(1 << (byte % 64));
        }
        if self.reads_all {
            live.fill(u64::MAX);
        }
        let moved = self.moves.into_iter().flat_map(|base| {
            numbers
                .iter()
                .filter(move |(byte, _)| byte.base == base)
                .map(|(_, number)| number)
        });
        for byte in self.reads.iter().chain(moved) {
            live[byte / 64] |= 1 << (byte % 64);
        }
    }
}

fn bytes(at: Address, width: u8) -> impl Iterator<Item = Address> {
    (0..width).map(move |byte| Address {
        offset: at.offset.saturating_add(i64::from(byte)),
        ..at
    })
}
