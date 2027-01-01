use rustc_hash::FxHashMap;
use std::cell::OnceCell;
use std::collections::BTreeSet;
use vlk_arch::arch::RegisterIndex;

use vlk_base::target::Isa;
use vlk_ir::ir::cfg::Cfg;
use vlk_ir::ir::frame::{Base, Frame, Rules, State};
use vlk_ir::ir::semantics::mask;
use vlk_ir::ir::{BinOp, Block, Expr, FunctionIr, MachineInstruction, RegRef, Stmt, StmtKind};
use vlk_loader::loader::{ArmMode, Image};

use crate::registers::RegisterSet;
use crate::ssa::Ssa;
use crate::ssa::memory::Memory;

/// Two blocks stand before the function's own: the way in, which leads to its first block
/// and its landing pads, and where jumps not understood go.
const WAY_IN: usize = 0;
const ANYWHERE: usize = 1;
const OWN: usize = 2;

/// Addresses no block has.
const WAY_IN_START: u64 = u64::MAX;
pub(super) const ANYWHERE_START: u64 = u64::MAX - 1;

/// Where jumps go as far as is known, by the start of their blocks; `ANYWHERE_START` among
/// them where they may go elsewhere too.
pub(super) type Known = FxHashMap<u64, BTreeSet<u64>>;

/// The SSA form of what decides where the jumps through registers go in a function whose
/// every such jump goes where it may.
pub(super) struct Graph<'a> {
    image: &'a Image,
    /// The function's own, which are [`OWN`] further on here.
    blocks: &'a [Block],
    known: &'a Known,
    pub ssa: Ssa,
    pub memory: Memory,
    /// The statements kept of each block, by where they are in it.
    kept: Vec<Vec<usize>>,
    definitions: FxHashMap<RegisterIndex, Site>,
    /// The lowest address in the frame given away, once asked for.
    given: OnceCell<i64>,
}

/// Where a value is set: at the start of a block or by one of the statements kept of it.
#[derive(Clone, Copy)]
enum Site {
    Phi(usize),
    Statement(usize, usize),
}

fn anywhere_known() -> Expr {
    Expr::Load {
        addr: Box::new(Expr::number(0)),
        width: 8,
        signed: false,
    }
}

/// A jump to one of `targets`, or anywhere where that is among them.
fn leading_to(index: Expr, targets: impl IntoIterator<Item = u64>) -> Stmt {
    let (anywhere, targets): (Vec<u64>, Vec<u64>) = targets
        .into_iter()
        .partition(|target| *target == ANYWHERE_START);
    Stmt {
        at: None,
        kind: StmtKind::Switch {
            width: 64,
            index,
            cases: targets
                .into_iter()
                .map(|target| (target as i64, target))
                .collect(),
            default: anywhere.first().copied(),
            open: false,
        },
    }
}

/// The two blocks and the last statement of each of the function's, which tells where it leads,
/// with every jump through a register going where it may.
fn connected(image: &Image, blocks: &[Block], known: &Known) -> Vec<Block> {
    let bits = u32::from(vlk_arch::arch::pointer_bits(image.isa));
    let mut all = vec![
        Block {
            start: WAY_IN_START,
            stmts: Vec::new(),
        },
        Block {
            start: ANYWHERE_START,
            stmts: Vec::new(),
        },
    ];
    all.extend(blocks.iter().map(|block| Block {
        start: block.start,
        stmts: block.stmts.last().cloned().into_iter().collect(),
    }));
    let mut open = false;
    for block in &mut all[OWN..] {
        let Some(Stmt {
            kind: StmtKind::BrIndirect { target, .. },
            ..
        }) = block.stmts.last()
        else {
            continue;
        };
        let index = Expr::bin(BinOp::And, target.clone(), Expr::number(mask(bits)));
        let targets = known.get(&block.start).into_iter().flatten().copied();
        open |= targets.clone().any(|target| target == ANYWHERE_START);
        let mut jump = leading_to(index, targets);
        if let StmtKind::Switch { cases, .. } = &mut jump.kind
            && image.isa == Isa::Arm32
        {
            // The address of Thumb code that a jump computes has its lowest bit set.
            for (address, target) in cases {
                *address |= i64::from(image.arm_mode(*target) == ArmMode::Thumb);
            }
        }
        block.stmts.pop();
        block.stmts.push(jump);
    }
    let first = all[OWN].start;
    let mut entered = vec![false; all.len()];
    entered[OWN] = true;
    for next in Cfg::normal(&all[OWN..]).successors.iter().flatten() {
        entered[OWN + next] = true;
    }
    if open {
        let landings: Vec<u64> = (OWN..all.len())
            .filter(|block| !entered[*block])
            .map(|block| all[block].start)
            .collect();
        all[ANYWHERE]
            .stmts
            .push(leading_to(anywhere_known(), landings));
    } else {
        all[ANYWHERE].stmts.push(Stmt::trap());
    }
    let ways_in = all[OWN..].iter().map(|block| block.start);
    let ways_in = ways_in.filter(|start| *start == first || image.landing_pads.contains_key(start));
    all[WAY_IN].stmts = vec![leading_to(anywhere_known(), ways_in.collect::<Vec<_>>())];
    all
}

/// The statements before the last of a block of the function whose own are `blocks`.
fn before_last(blocks: &[Block], block: usize) -> &[Stmt] {
    let own = block
        .checked_sub(OWN)
        .map(|own| blocks[own].stmts.as_slice());
    own.and_then(<[Stmt]>::split_last)
        .map_or(&[], |(_, before)| before)
}

/// The blocks of [`connected`] with only the statements that decide where a jump through a
/// register goes, those that write memory among them, and where each was in its block.
fn slice(
    blocks: &[Block],
    connected: Vec<Block>,
    jumps: &[usize],
) -> (Vec<Block>, Vec<Vec<usize>>) {
    let cfg = Cfg::normal(&connected);
    let mut leads = vec![false; connected.len()];
    let mut pending = jumps.to_vec();
    while let Some(block) = pending.pop() {
        if !std::mem::replace(&mut leads[block], true) {
            pending.extend(&cfg.predecessors[block]);
        }
    }
    let live = vlk_ir::ir::cfg::backward(
        &cfg,
        &RegisterSet::default(),
        |block, entries, live: &mut RegisterSet| {
            if leads[block] {
                for next in &cfg.successors[block] {
                    live.unite(&entries[*next]);
                }
                let last = &connected[block].stmts;
                for stmt in before_last(blocks, block).iter().chain(last).rev() {
                    needed(stmt, live);
                }
            }
        },
    );
    connected
        .into_iter()
        .enumerate()
        .map(|(index, Block { start, stmts: last })| {
            if !leads[index] {
                let stmts = vec![Stmt::trap()];
                return (Block { start, stmts }, vec![0]);
            }
            let mut after = RegisterSet::default();
            for next in &cfg.successors[index] {
                after.unite(&live[*next]);
            }
            let before = before_last(blocks, index);
            let (mut kept, mut stmts) = (Vec::new(), Vec::new());
            let ends = last.iter().map(|stmt| (before.len(), stmt));
            for (at, stmt) in ends.chain(before.iter().enumerate().rev()) {
                let Some(written) = needed(stmt, &mut after) else {
                    continue;
                };
                kept.push(at);
                // Of what these do, only that they write memory and these registers matters.
                stmts.push(if opaque(stmt) {
                    Stmt::machine(MachineInstruction::ArmCacheZero, Vec::new(), written)
                } else {
                    stmt.clone()
                });
            }
            kept.reverse();
            stmts.reverse();
            (Block { start, stmts }, kept)
        })
        .unzip()
}

/// The lowest address in the frame of the function `blocks` are of that a register holds,
/// besides those that count its frame, or that is stored or given to a callee. A callee may
/// write from the address of an object on, whose end nothing tells.
fn lowest_given(ir: &FunctionIr, blocks: &[Block]) -> i64 {
    /// The lowest address in the frame that `expr` is or is computed from.
    fn lowest(state: &State, expr: &Expr) -> i64 {
        match state.value(expr).in_frame() {
            Some(at) if at.base == Base::Stack => at.offset,
            Some(_) => i64::MIN,
            None if matches!(expr, Expr::Load { .. }) => i64::MAX,
            None => vlk_ir::ir::visit::children(expr)
                .into_iter()
                .map(|child| lowest(state, child))
                .min()
                .unwrap_or(i64::MAX),
        }
    }
    let counts = [
        vlk_arch::arch::stack_pointer(ir.isa),
        vlk_arch::arch::frame_pointer(ir.isa),
    ];
    let mut given = i64::MAX;
    let frame = Frame::new(blocks, &Cfg::normal(blocks), Rules::of(ir));
    frame.visit(blocks, |state, _, stmt| {
        let held = |register: RegisterIndex| lowest(state, &Expr::reg(register, 64));
        let mut give = |address: i64| given = given.min(address);
        match &stmt.kind {
            StmtKind::Assign { dest, value } => {
                if counts.contains(&dest.index) {
                    // A frame counted from an unknown place holds addresses not known here.
                    if state.value(value).in_frame().is_none() && dest.index == counts[0] {
                        give(i64::MIN);
                    }
                } else {
                    give(lowest(state, value));
                }
            }
            StmtKind::Store { value, .. } => give(lowest(state, value)),
            StmtKind::Call(_) | StmtKind::Machine { .. } | StmtKind::Unsupported { .. } => {
                let through = usize::from(stmt.plain_machine_memory().is_some());
                for operand in stmt.operands().into_iter().skip(through) {
                    give(lowest(state, operand));
                }
                for register in stmt.unnamed_call_reads() {
                    if register != counts[0] {
                        give(held(register));
                    }
                }
            }
            _ => {}
        }
    });
    given
}

/// Whether `stmt` is taken to read nothing that decides where a jump goes.
fn opaque(stmt: &Stmt) -> bool {
    matches!(
        stmt.kind,
        StmtKind::Call(_) | StmtKind::Machine { .. } | StmtKind::Unsupported { .. }
    )
}

/// The registers in `live` that `stmt` writes, unless it is not needed where they are read
/// after it; `live` becomes those read before it.
fn needed(stmt: &Stmt, live: &mut RegisterSet) -> Option<Vec<RegRef>> {
    if let StmtKind::Assign { dest, .. } = &stmt.kind
        && !live.contains(dest.index)
    {
        return None;
    }
    let mut written = Vec::new();
    vlk_ir::ir::visit::for_each_write(stmt, |register| {
        if live.contains(register) {
            live.remove(register);
            written.push(RegRef {
                index: register,
                width: 64,
            });
        }
    });
    if !opaque(stmt) {
        for operand in stmt.operands() {
            vlk_ir::ir::visit::for_each_expr_read(operand, &mut |register| {
                live.insert(register);
            });
        }
    }
    Some(written)
}

impl<'a> Graph<'a> {
    /// None where a call returns two results in one register or to one place.
    pub fn new(image: &'a Image, blocks: &'a [Block], known: &'a Known) -> Option<Self> {
        let connected = connected(image, blocks, known);
        let jumps: Vec<usize> = (OWN..connected.len())
            .filter(|block| {
                matches!(
                    connected[*block].stmts.last(),
                    Some(Stmt {
                        kind: StmtKind::Switch { .. },
                        ..
                    })
                )
            })
            .collect();
        let (sliced, kept) = slice(blocks, connected, &jumps);
        let mut ir = FunctionIr::single_block(image.isa, Vec::new());
        ir.code.blocks = sliced.into();
        let mut ssa = crate::ssa::own(ir)?;
        let bits = u32::from(vlk_arch::arch::pointer_bits(image.isa));
        let big_endian = image.byte_order() == Some(object::Endianness::Big);
        let memory = Memory::name(&mut ssa, bits, big_endian);
        let mut definitions = FxHashMap::default();
        for (block, contents) in ssa.ir.code.blocks.iter().enumerate() {
            for phi in &ssa.phis[block] {
                definitions.insert(phi.value, Site::Phi(block));
            }
            for (position, stmt) in contents.stmts.iter().enumerate() {
                vlk_ir::ir::visit::for_each_write(stmt, |written| {
                    definitions.insert(written, Site::Statement(block, position));
                });
            }
        }
        Some(Self {
            image,
            blocks,
            known,
            ssa,
            memory,
            kept,
            definitions,
            given: OnceCell::new(),
        })
    }

    /// The constant a frame slot held where `value` was read from it, when nothing but the
    /// store of it may have written there.
    pub fn spilled(&self, value: RegisterIndex) -> Option<u64> {
        let given = || {
            *self.given.get_or_init(|| {
                let mut whole = connected(self.image, self.blocks, self.known);
                for (index, block) in whole.iter_mut().enumerate() {
                    let before = before_last(self.blocks, index);
                    block.stmts.splice(..0, before.iter().cloned());
                }
                lowest_given(&self.ssa.ir, &whole)
            })
        };
        self.memory.spilled(&self.ssa, value, given)
    }

    /// The jumps through a register: each by its block here and in the function, with the
    /// address it goes to.
    pub fn jumps(&self, blocks: &[Block]) -> Vec<(usize, usize, Expr)> {
        blocks
            .iter()
            .enumerate()
            .filter(|(_, block)| {
                matches!(
                    block.stmts.last(),
                    Some(Stmt {
                        kind: StmtKind::BrIndirect { .. },
                        ..
                    })
                )
            })
            .filter_map(|(own, _)| {
                let block = own + OWN;
                match self.ssa.ir.code.blocks[block].stmts.last() {
                    Some(Stmt {
                        kind: StmtKind::Switch { index, .. },
                        ..
                    }) => Some((block, own, index.clone())),
                    _ => None,
                }
            })
            .collect()
    }

    pub fn start(&self, block: usize) -> u64 {
        self.ssa.ir.code.blocks[block].start
    }

    /// The statements of a block of the function, none of one that stands before its own.
    fn stmts(&self, block: usize) -> &[Stmt] {
        let own = block.checked_sub(OWN);
        own.map_or(&[], |own| &self.blocks[own].stmts)
    }

    /// Where the branch that ends `from` goes when it does not go to `to`.
    pub fn other_way(&self, from: usize, to: usize) -> Option<u64> {
        let Some(Stmt {
            kind: StmtKind::Brif { target, .. },
            ..
        }) = self.stmts(from).last()
        else {
            return None;
        };
        if *target == self.start(to) {
            self.blocks.get(from + 1 - OWN).map(|next| next.start)
        } else {
            Some(*target)
        }
    }

    /// What `value` is assigned, and how many bits of it.
    pub fn assigned(&self, value: RegisterIndex) -> Option<(&Expr, u8)> {
        self.assigned_at(*self.definitions.get(&value)?)
    }

    fn assigned_at(&self, site: Site) -> Option<(&Expr, u8)> {
        let Site::Statement(block, position) = site else {
            return None;
        };
        match &self.ssa.ir.code.blocks[block].stmts[position].kind {
            StmtKind::Assign { dest, value } => Some((value, dest.width)),
            _ => None,
        }
    }

    /// `expr` as the registers and the frame hold it where the statement at `position` of
    /// `block` starts, when they still do. Other memory is read only where the code does.
    pub fn readable(&mut self, expr: &Expr, block: usize, position: usize) -> Option<Expr> {
        let Expr::Reg { index, width } = expr else {
            let mut read = expr.clone();
            for child in vlk_ir::ir::visit::children_mut(&mut read) {
                *child = self.readable(child, block, position)?;
            }
            return Some(read);
        };
        let (value, width) = (*index, *width);
        if self.memory.read_of(value).is_none() && self.held(value, block, position) {
            return Some(Expr::reg(self.ssa.register_of(value), width));
        }
        let mut copies: Vec<RegisterIndex> = self
            .definitions
            .iter()
            .filter(|(_, site)| {
                self.assigned_at(**site).is_some_and(|(copied, written)| {
                    written >= width
                        && matches!(vlk_ir::ir::visit::unmasked(copied, width.into()),
                            Expr::Reg { index, width: read } if *index == value && *read >= width)
                })
            })
            .map(|(copy, _)| *copy)
            .collect();
        copies.sort_unstable();
        if let Some(copy) = copies
            .into_iter()
            .find(|copy| self.held(*copy, block, position))
        {
            return Some(Expr::reg(self.ssa.register_of(copy), width));
        }
        if let Some((assigned, written)) = self.assigned(value) {
            let assigned = super::low_bits(assigned.clone(), u32::from(written.min(width)));
            return self.readable(&assigned, block, position);
        }
        let read = self.memory.read_of(value)?;
        if !self.memory.in_frame(value) {
            return None;
        }
        let load = Expr::Load {
            addr: Box::new(read.address.clone()),
            width: read.width,
            signed: false,
        };
        let kept = self.kept[block].partition_point(|at| *at < position);
        if !self.memory.holds(&self.ssa, value, block, kept) {
            return None;
        }
        let load = super::low_bits(load, u32::from(width));
        self.readable(&load, block, position)
    }

    /// Whether the register `value` was set in still holds it where the statement at
    /// `position` of `block` starts. Blocks no way leads to yet do not change it.
    fn held(&self, value: RegisterIndex, block: usize, position: usize) -> bool {
        let register = self.ssa.register_of(value);
        let site = self.definitions.get(&value).copied();
        let reached = self.ssa.cfg.reached();
        let mut seen = vec![false; self.ssa.ir.code.blocks.len()];
        let mut pending = vec![(block, position)];
        while let Some((at, end)) = pending.pop() {
            let last = self.stmts(at)[..end]
                .iter()
                .rposition(|stmt| vlk_ir::ir::visit::statement_writes_register(stmt, register));
            if let Some(last) = last {
                match site {
                    Some(Site::Statement(block, position))
                        if (block, self.kept[block][position]) == (at, last) =>
                    {
                        continue;
                    }
                    _ => return false,
                }
            }
            if matches!(site, Some(Site::Phi(block)) if block == at) {
                continue;
            }
            if at == WAY_IN && site.is_some() {
                return false;
            }
            for &from in &self.ssa.predecessors[at] {
                if from != crate::ssa::ENTRY
                    && reached[from]
                    && !std::mem::replace(&mut seen[from], true)
                {
                    pending.push((from, self.stmts(from).len()));
                }
            }
        }
        true
    }
}
