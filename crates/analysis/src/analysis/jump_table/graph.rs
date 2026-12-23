use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::BTreeSet;

use vlk_ir::ir::cfg::Cfg;
use vlk_ir::ir::semantics::mask;
use vlk_ir::ir::{BinOp, Block, Expr, FunctionIr, MachineInstruction, RegRef, Stmt, StmtKind};
use vlk_loader::loader::Image;

use crate::ssa::Ssa;
use crate::ssa::memory::Memory;

/// Two blocks stand before the function's own: the way in, which leads to its first block
/// and to every other that nothing shown enters, and where jumps not understood go.
const WAY_IN: usize = 0;
const ANYWHERE: usize = 1;
const OWN: usize = 2;

/// Addresses no block has.
const WAY_IN_START: u64 = u64::MAX;
const ANYWHERE_START: u64 = u64::MAX - 1;

/// Where the jumps found to go through tables go, by the start of their blocks.
pub(super) type Known = FxHashMap<u64, BTreeSet<u64>>;

/// A function's blocks with every jump through a register going where it may, and the SSA
/// form of what decides where they go.
pub(super) struct Graph {
    blocks: Vec<Block>,
    pub ssa: Ssa,
    pub memory: Memory,
    /// The statements kept of each block, by where they are in it.
    kept: Vec<Vec<usize>>,
    sliced: Vec<Block>,
    definitions: FxHashMap<u16, Definition>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Site {
    Phi(usize),
    Statement(usize, usize),
}

struct Definition {
    site: Site,
    /// What an assignment sets the value to, and how many of its bits.
    value: Option<(Expr, u8)>,
}

fn anywhere_known() -> Expr {
    Expr::Load {
        addr: Box::new(Expr::Const(0)),
        width: 8,
        signed: false,
    }
}

fn leading_to(index: Expr, targets: impl IntoIterator<Item = u64>) -> Stmt {
    Stmt {
        at: None,
        kind: StmtKind::Switch {
            index,
            cases: targets
                .into_iter()
                .map(|target| (target as i64, target))
                .collect(),
            default: None,
            open: false,
        },
    }
}

fn connected(blocks: &[Block], known: &Known, bits: u32) -> Vec<Block> {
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
    all.extend_from_slice(blocks);
    let mut open = false;
    for block in &mut all[OWN..] {
        let Some(Stmt {
            kind: StmtKind::BrIndirect { target, .. },
            ..
        }) = block.stmts.last()
        else {
            continue;
        };
        let index = Expr::bin(BinOp::And, target.clone(), Expr::Const(mask(bits)));
        let jump = match known.get(&block.start) {
            Some(targets) => leading_to(index, targets.iter().copied()),
            None => {
                open = true;
                Stmt {
                    at: None,
                    kind: StmtKind::Switch {
                        index,
                        cases: Vec::new(),
                        default: Some(ANYWHERE_START),
                        open: false,
                    },
                }
            }
        };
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
    // One way in after another, as a loop nothing enters needs one of its own.
    all[WAY_IN].stmts.push(Stmt::trap());
    let successors = Cfg::normal(&all).successors;
    let mut seen = vec![false; all.len()];
    let mut ways_in = vec![first];
    let mut pending = vec![OWN];
    for block in OWN..=all.len() {
        while let Some(at) = pending.pop() {
            if !std::mem::replace(&mut seen[at], true) {
                pending.extend(&successors[at]);
            }
        }
        if block < all.len() && !seen[block] {
            ways_in.push(all[block].start);
            pending.push(block);
        }
    }
    all[WAY_IN].stmts = vec![leading_to(anywhere_known(), ways_in)];
    all
}

/// The blocks with only the statements that decide where a jump through a register goes,
/// those that write memory among them, and where each was.
fn slice(blocks: &[Block], jumps: &[usize]) -> (Vec<Block>, Vec<Vec<usize>>) {
    let cfg = Cfg::normal(blocks);
    let mut leads = vec![false; blocks.len()];
    let mut pending = jumps.to_vec();
    while let Some(block) = pending.pop() {
        if !std::mem::replace(&mut leads[block], true) {
            pending.extend(&cfg.predecessors[block]);
        }
    }
    let live = vlk_ir::ir::cfg::backward(
        &cfg,
        &FxHashSet::default(),
        |block, entries, live: &mut FxHashSet<u16>| {
            if leads[block] {
                for next in &cfg.successors[block] {
                    live.extend(&entries[*next]);
                }
                for stmt in blocks[block].stmts.iter().rev() {
                    needed(stmt, live);
                }
            }
        },
    );
    blocks
        .iter()
        .enumerate()
        .map(|(index, block)| {
            if !leads[index] {
                let stmts = vec![Stmt::trap()];
                return (
                    Block {
                        start: block.start,
                        stmts,
                    },
                    vec![0],
                );
            }
            let mut after = FxHashSet::default();
            for next in &cfg.successors[index] {
                after.extend(&live[*next]);
            }
            let (mut kept, stmts): (Vec<usize>, Vec<Stmt>) = block
                .stmts
                .iter()
                .enumerate()
                .rev()
                .filter_map(|(at, stmt)| Some((at, needed(stmt, &mut after)?)))
                .unzip();
            kept.reverse();
            (
                Block {
                    start: block.start,
                    stmts: stmts.into_iter().rev().collect(),
                },
                kept,
            )
        })
        .unzip()
}

/// What of `stmt` is needed where the registers in `live` are read after it; `live`
/// becomes those read before it.
fn needed(stmt: &Stmt, live: &mut FxHashSet<u16>) -> Option<Stmt> {
    if let StmtKind::Assign { dest, .. } = &stmt.kind
        && !live.contains(&dest.index)
    {
        return None;
    }
    let mut written = Vec::new();
    vlk_ir::ir::visit::for_each_write(stmt, |register| {
        if live.remove(&register) {
            written.push(RegRef {
                index: register,
                width: 64,
            });
        }
    });
    let needed = match stmt {
        // Of what these do, only that they write memory and these registers matters.
        Stmt {
            kind: StmtKind::Call(_),
            ..
        }
        | Stmt {
            kind: StmtKind::Machine { .. },
            ..
        }
        | Stmt {
            kind: StmtKind::Unsupported { .. },
            ..
        } => Stmt::machine(MachineInstruction::ArmCacheZero, Vec::new(), written),
        stmt => stmt.clone(),
    };
    for operand in needed.operands() {
        vlk_ir::ir::visit::collect_reads(operand, live);
    }
    Some(needed)
}

impl Graph {
    /// None when the function has more values than SSA form can name.
    pub fn new(image: &Image, blocks: &[Block], known: &Known) -> Option<Self> {
        let bits = u32::from(vlk_arch::arch::pointer_bytes(image.isa)) * 8;
        let blocks = connected(blocks, known, bits);
        let jumps: Vec<usize> = (OWN..blocks.len())
            .filter(|block| {
                matches!(
                    blocks[*block].stmts.last(),
                    Some(Stmt {
                        kind: StmtKind::Switch { .. },
                        ..
                    })
                )
            })
            .collect();
        let (sliced, kept) = slice(&blocks, &jumps);
        let mut ir = FunctionIr::single_block(image.isa, Vec::new());
        ir.blocks = sliced.clone();
        let mut ssa = crate::ssa::build(&ir)?;
        let big_endian = image.byte_order() == Some(object::Endianness::Big);
        let memory = Memory::name(&mut ssa, bits, big_endian)?;
        let mut definitions = FxHashMap::default();
        for (block, contents) in ssa.ir.blocks.iter().enumerate() {
            for phi in &ssa.phis[block] {
                let site = Site::Phi(block);
                definitions.insert(phi.value, Definition { site, value: None });
            }
            for (position, stmt) in contents.stmts.iter().enumerate() {
                let site = Site::Statement(block, kept[block][position]);
                let value = match &stmt.kind {
                    StmtKind::Assign { dest, value, .. } => Some((value.clone(), dest.width)),
                    _ => None,
                };
                vlk_ir::ir::visit::for_each_write(stmt, |written| {
                    let value = value.clone();
                    definitions.insert(written, Definition { site, value });
                });
            }
        }
        Some(Self {
            blocks,
            ssa,
            memory,
            kept,
            sliced,
            definitions,
        })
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
                match self.ssa.ir.blocks[block].stmts.last() {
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
        self.blocks[block].start
    }

    /// Where the branch that ends `from` goes when it does not go to `to`.
    pub fn other_way(&self, from: usize, to: usize) -> Option<u64> {
        let Some(Stmt {
            kind: StmtKind::Brif { target, .. },
            ..
        }) = self.blocks[from].stmts.last()
        else {
            return None;
        };
        if *target == self.start(to) {
            self.blocks.get(from + 1).map(|next| next.start)
        } else {
            Some(*target)
        }
    }

    /// What `value` is assigned, and how many bits of it.
    pub fn assigned(&self, value: u16) -> Option<(&Expr, u8)> {
        let (expr, width) = self.definitions.get(&value)?.value.as_ref()?;
        Some((expr, *width))
    }

    /// `expr` as the registers and memory hold it where the statement at `position` of
    /// `block` starts, when they still do.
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
        let mut copies: Vec<u16> = self
            .definitions
            .iter()
            .filter(|(_, definition)| {
                matches!(&definition.value, Some((Expr::Reg { index, width: read }, written))
                    if *index == value && *read >= width && *written >= width)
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
        let load = Expr::Load {
            addr: Box::new(read.address.clone()),
            width: read.width,
            signed: false,
        };
        let sliced = self.kept[block].partition_point(|at| *at < position);
        if !self.memory.holds(value, &self.sliced, block, sliced) {
            return None;
        }
        let load = super::low_bits(load, u32::from(width));
        self.readable(&load, block, position)
    }

    /// Whether the register `value` was set in still holds it where the statement at
    /// `position` of `block` starts.
    fn held(&self, value: u16, block: usize, position: usize) -> bool {
        let register = self.ssa.register_of(value);
        let site = self
            .definitions
            .get(&value)
            .map(|definition| definition.site);
        let mut seen = vec![false; self.blocks.len()];
        let mut pending = vec![(block, position)];
        while let Some((at, end)) = pending.pop() {
            let last = self.blocks[at].stmts[..end]
                .iter()
                .rposition(|stmt| vlk_ir::ir::visit::statement_writes_register(stmt, register));
            if let Some(last) = last {
                if site != Some(Site::Statement(at, last)) {
                    return false;
                }
                continue;
            }
            if site == Some(Site::Phi(at)) {
                continue;
            }
            if at == WAY_IN && site.is_some() {
                return false;
            }
            for &from in &self.ssa.predecessors[at] {
                if from != crate::ssa::ENTRY && !std::mem::replace(&mut seen[from], true) {
                    pending.push((from, self.blocks[from].stmts.len()));
                }
            }
        }
        true
    }
}
