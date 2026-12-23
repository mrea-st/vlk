use rustc_hash::{FxHashMap, FxHashSet};

use vlk_base::target::Isa;
use vlk_ir::ir::{Block, Expr, FLAG_OPERANDS, RegRef, Stmt, StmtKind};

use super::{constants, flags};

/// How a block leaves the flags: as its own code set them, if it changed
/// them, or else as they came in.
#[derive(Clone)]
pub(super) struct Exit {
    pub(super) flags: Option<flags::Flags>,
    pub(super) touched: bool,
}

impl Exit {
    pub(super) fn untouched() -> Self {
        Self {
            flags: None,
            touched: false,
        }
    }

    /// Flags the block sets when they are known, else as they came in.
    pub(super) fn setting(flags: Option<flags::Flags>) -> Self {
        Self {
            touched: flags.is_some(),
            flags,
        }
    }
}

/// What blocks begin with, found by lifting once: the flags each block
/// that reads them unknown should start from, with the blocks before them
/// that pass their flags on, and the constants the registers hold.
#[derive(Default)]
pub(super) struct Carried {
    pub(super) constants: FxHashMap<u64, constants::Facts>,
    pub(super) entry: FxHashMap<u64, flags::Flags>,
    pub(super) exporters: FxHashSet<u64>,
    pub(super) zero_exporters: FxHashSet<u64>,
    pub(super) condition_exporters: FxHashSet<u64>,
}

use vlk_ir::ir::temporaries::{CONDITION_BYTE, CONDITION_OVERFLOW, ZERO_CARRIED};

/// The flags as a byte laid out as x86's `lahf` gives them, and the
/// overflow flag, where the value of each is known.
pub(super) fn condition_values(flags: &flags::Flags, isa: Isa) -> Option<(Expr, Expr)> {
    use vlk_ir::ir::{BinOp, Cond};
    let [
        (negative, _),
        (zero, _),
        (adjust, _),
        (parity, _),
        (not_carry, _),
    ] = flags.byte_tests(isa);
    let bit = |test: flags::Test| test.select(Expr::constant(1), Expr::constant(0));
    let (Some(negative), Some(zero), Some(not_carry), Some(overflow)) = (
        bit(negative),
        bit(zero),
        bit(not_carry),
        bit(flags.test(Cond::Vs, isa)),
    ) else {
        return None;
    };
    let mut byte = Expr::bin(
        BinOp::Or,
        Expr::bin(
            BinOp::Or,
            Expr::bin(BinOp::Shl, negative, Expr::constant(7)),
            Expr::bin(BinOp::Shl, zero, Expr::constant(6)),
        ),
        not_carry,
    );
    if matches!(isa, Isa::I386 | Isa::X86_64) {
        let Some(parity) = bit(parity) else {
            return None;
        };
        let Some(adjust) = bit(adjust) else {
            return None;
        };
        byte = Expr::bin(
            BinOp::Or,
            byte,
            Expr::bin(BinOp::Shl, parity, Expr::constant(2)),
        );
        byte = Expr::bin(
            BinOp::Or,
            byte,
            Expr::bin(BinOp::Shl, adjust, Expr::constant(4)),
        );
    }
    Some((byte, overflow))
}

/// What the blocks begin with after one lift: the flags of one shape that
/// the blocks before a block leave, else their values as a byte, else the
/// zero flag alone.
pub(super) fn flags(
    isa: Isa,
    blocks: &[Block],
    exits: &FxHashMap<u64, Exit>,
    extra_targets: &FxHashSet<u64>,
) -> Carried {
    let predecessors = flag_predecessors(blocks);
    let mut carried = carry_flags(blocks, exits, extra_targets, &predecessors);
    carry_conditions(
        isa,
        blocks,
        exits,
        extra_targets,
        &predecessors,
        &mut carried,
    );
    carry_zero(
        isa,
        blocks,
        exits,
        extra_targets,
        &predecessors,
        &mut carried,
    );
    carried
}

fn carry_conditions(
    isa: Isa,
    blocks: &[Block],
    exits: &FxHashMap<u64, Exit>,
    extra_targets: &FxHashSet<u64>,
    predecessors: &[Vec<usize>],
    carried: &mut Carried,
) {
    if !matches!(isa, Isa::Arm32 | Isa::AArch64 | Isa::I386 | Isa::X86_64) {
        return;
    }
    if !blocks.iter().any(reads_unknown_flags) {
        return;
    }
    let known = known_flag_entries(blocks, exits, extra_targets, predecessors, |index, exit| {
        !blocks[index]
            .stmts
            .iter()
            .any(|stmt| matches!(&stmt.kind, StmtKind::Unsupported { .. }))
            && exit
                .flags
                .as_ref()
                .and_then(|flags| condition_values(flags, isa))
                .is_some()
    });
    for (index, block) in blocks.iter().enumerate() {
        if !known[index] || !reads_unknown_flags(block) || carried.entry.contains_key(&block.start)
        {
            continue;
        }
        carried.entry.insert(
            block.start,
            flags::Flags::stored(
                Expr::reg(CONDITION_BYTE, 64),
                Some(Expr::reg(CONDITION_OVERFLOW, 64)),
            ),
        );
        flag_exporters(
            blocks,
            exits,
            predecessors,
            index,
            &mut carried.condition_exporters,
        );
    }
}

/// Normal predecessors in block and successor order, including repeated edges.
pub(super) fn flag_predecessors(blocks: &[Block]) -> Vec<Vec<usize>> {
    vlk_ir::ir::cfg::Cfg::normal(blocks).predecessors
}

/// Whether a block reads flags its own code did not set: a branch on them,
/// or a select, setcc or carry left unsupported for want of them.
fn reads_unknown_flags(block: &Block) -> bool {
    block.stmts.iter().any(|stmt| match &stmt.kind {
        StmtKind::BrifFlags { .. }
        | StmtKind::Machine {
            instruction: vlk_ir::ir::MachineInstruction::ReadFlags,
            ..
        } => true,
        StmtKind::Unsupported { text, .. } => {
            text.contains("without compare") || text.contains("not modelled")
        }
        _ => false,
    })
}

/// A forward pass: a join keeps flags only of one shape from every block before it.
/// A jump-table case may be entered by a jump the blocks do not show, so it never
/// takes flags.
pub(super) fn carry_flags(
    blocks: &[Block],
    exits: &FxHashMap<u64, Exit>,
    extra_targets: &FxHashSet<u64>,
    predecessors: &[Vec<usize>],
) -> Carried {
    let mut carried = Carried::default();
    let count = blocks.len();
    let exit = |index: usize| exits.get(&blocks[index].start);
    let mut entry: Vec<Option<flags::Flags>> = vec![None; count];
    let opaque = |index: usize| index == 0 || extra_targets.contains(&blocks[index].start);
    let out = |index: usize, entry: &[Option<flags::Flags>]| match exit(index) {
        Some(Exit {
            touched: true,
            flags,
        }) => flags.as_ref().map(|flags| flags.carried().0),
        Some(Exit { touched: false, .. }) => entry[index].clone(),
        None => None,
    };
    loop {
        let mut changed = false;
        for index in 0..count {
            if opaque(index) || predecessors[index].is_empty() {
                continue;
            }
            let shapes: Vec<Option<flags::Flags>> = predecessors[index]
                .iter()
                .map(|pred| out(*pred, &entry))
                .collect();
            let merged = match shapes.first() {
                Some(Some(first)) if shapes.iter().all(|shape| shape.as_ref() == Some(first)) => {
                    Some(first.clone())
                }
                _ => None,
            };
            if merged != entry[index] {
                entry[index] = merged;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    for (index, block) in blocks.iter().enumerate() {
        if let Some(shape) = &entry[index]
            && reads_unknown_flags(block)
        {
            carried.entry.insert(block.start, shape.clone());
            flag_exporters(blocks, exits, predecessors, index, &mut carried.exporters);
        }
    }
    carried
}

/// A join may have a known zero flag even when its predecessors set it
/// with different operations or widths.
pub(super) fn carry_zero(
    isa: Isa,
    blocks: &[Block],
    exits: &FxHashMap<u64, Exit>,
    extra_targets: &FxHashSet<u64>,
    predecessors: &[Vec<usize>],
    carried: &mut Carried,
) {
    if !matches!(isa, Isa::X86_64 | Isa::I386 | Isa::Arm32) {
        return;
    }
    let zero = |exit: &Exit| {
        exit.flags.as_ref().and_then(|flags| {
            flags
                .test(vlk_ir::ir::Cond::Eq, isa)
                .select(Expr::constant(1), Expr::constant(0))
        })
    };
    let known = known_flag_entries(blocks, exits, extra_targets, predecessors, |_, exit| {
        zero(exit).is_some()
    });
    for (index, block) in blocks.iter().enumerate() {
        if !known[index] || !reads_unknown_flags(block) || carried.entry.contains_key(&block.start)
        {
            continue;
        }
        carried
            .entry
            .insert(block.start, flags::Flags::zero(Expr::reg(ZERO_CARRIED, 64)));
        flag_exporters(
            blocks,
            exits,
            predecessors,
            index,
            &mut carried.zero_exporters,
        );
    }
}

fn known_flag_entries(
    blocks: &[Block],
    exits: &FxHashMap<u64, Exit>,
    extra_targets: &FxHashSet<u64>,
    predecessors: &[Vec<usize>],
    available: impl Fn(usize, &Exit) -> bool,
) -> Vec<bool> {
    let cfg = vlk_ir::ir::cfg::Cfg::normal(blocks);
    let reachable = cfg.reached();
    let mut known: Vec<_> = blocks
        .iter()
        .enumerate()
        .map(|(index, block)| {
            reachable[index]
                && index != 0
                && !extra_targets.contains(&block.start)
                && !predecessors[index].is_empty()
        })
        .collect();
    loop {
        let mut changed = false;
        for index in 1..blocks.len() {
            if !known[index] {
                continue;
            }
            if !predecessors[index]
                .iter()
                .all(|pred| match exits.get(&blocks[*pred].start) {
                    Some(exit) if exit.touched => available(*pred, exit),
                    Some(_) => known[*pred],
                    None => false,
                })
            {
                known[index] = false;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    known
}

/// Adds the blocks that set the flags block `index` begins with: those
/// reached backwards from it through blocks that leave the flags alone.
fn flag_exporters(
    blocks: &[Block],
    exits: &FxHashMap<u64, Exit>,
    predecessors: &[Vec<usize>],
    index: usize,
    exporters: &mut FxHashSet<u64>,
) {
    let mut work = predecessors[index].clone();
    let mut seen = FxHashSet::default();
    while let Some(pred) = work.pop() {
        if !seen.insert(pred) {
            continue;
        }
        match exits.get(&blocks[pred].start) {
            Some(exit) if exit.touched => {
                exporters.insert(blocks[pred].start);
            }
            _ => work.extend(predecessors[pred].iter().copied()),
        }
    }
}

/// Ends a block: a block whose flags carry on passes their operands, before
/// the branch that leaves it.
pub(super) fn finish_block(
    exit: Option<flags::Flags>,
    touched: bool,
    isa: Isa,
    start: u64,
    mut stmts: Vec<Stmt>,
    carried: &Carried,
    exits: &mut FxHashMap<u64, Exit>,
) -> Block {
    if carried.condition_exporters.contains(&start)
        && touched
        && let Some(flags) = &exit
        && let Some((byte, overflow)) = condition_values(flags, isa)
    {
        let at = stmts
            .iter()
            .position(|stmt| {
                matches!(
                    &stmt.kind,
                    StmtKind::Br { .. }
                        | StmtKind::Brif { .. }
                        | StmtKind::BrifFlags { .. }
                        | StmtKind::Switch { .. }
                        | StmtKind::BrIndirect { .. }
                )
            })
            .unwrap_or(stmts.len());
        stmts.splice(
            at..at,
            [(CONDITION_BYTE, byte), (CONDITION_OVERFLOW, overflow)]
                .into_iter()
                .map(|(index, value)| Stmt::assign(RegRef { index, width: 64 }, value)),
        );
    }
    if carried.exporters.contains(&start)
        && touched
        && let Some(flags) = &exit
    {
        let (_, values) = flags.carried();
        let at = match stmts.last() {
            Some(
                Stmt {
                    kind: StmtKind::Br { .. },
                    ..
                }
                | Stmt {
                    kind: StmtKind::Brif { .. },
                    ..
                }
                | Stmt {
                    kind: StmtKind::BrifFlags { .. },
                    ..
                }
                | Stmt {
                    kind: StmtKind::Switch { .. },
                    ..
                }
                | Stmt {
                    kind: StmtKind::BrIndirect { .. },
                    ..
                },
            ) => stmts.len() - 1,
            _ => stmts.len(),
        };
        let passes = vlk_ir::ir::FLAG_CARRIED
            .into_iter()
            .zip(values)
            .map(|(slot, value)| {
                Stmt::assign(
                    RegRef {
                        index: slot,
                        width: 64,
                    },
                    value,
                )
            });
        stmts.splice(at..at, passes);
    }
    if carried.zero_exporters.contains(&start)
        && let Some(flags) = &exit
        && let Some(value) = flags
            .test(vlk_ir::ir::Cond::Eq, isa)
            .select(Expr::constant(1), Expr::constant(0))
    {
        let at = stmts
            .iter()
            .position(|stmt| {
                matches!(
                    &stmt.kind,
                    StmtKind::Br { .. }
                        | StmtKind::Brif { .. }
                        | StmtKind::BrifFlags { .. }
                        | StmtKind::Switch { .. }
                        | StmtKind::BrIndirect { .. }
                )
            })
            .unwrap_or(stmts.len());
        stmts.insert(
            at,
            Stmt::assign(
                RegRef {
                    index: ZERO_CARRIED,
                    width: 64,
                },
                value,
            ),
        );
    }
    exits.insert(
        start,
        Exit {
            flags: exit,
            touched: touched
                || stmts
                    .iter()
                    .any(|stmt| matches!(&stmt.kind, StmtKind::Call(_))),
        },
    );
    Block { start, stmts }
}

/// Removes the copies of compare operands no branch went on to read: most
/// instructions set flags that nothing tests.
pub(super) fn drop_unread_compare_operands(blocks: &mut [Block]) {
    let mut read = FxHashSet::default();
    for stmt in blocks.iter().flat_map(|block| &block.stmts) {
        read.extend(
            vlk_ir::ir::visit::statement_reads(stmt)
                .into_iter()
                .filter(|register| FLAG_OPERANDS.contains(register)),
        );
    }
    for block in blocks.iter_mut() {
        block.stmts.retain(|stmt| {
            !matches!(&stmt.kind, StmtKind::Assign { dest, .. }
                if FLAG_OPERANDS.contains(&dest.index) && !read.contains(&dest.index))
        });
    }
    let saved = [
        vlk_ir::ir::temporaries::STRING_FLAGS,
        vlk_ir::ir::temporaries::STRING_OVERFLOW,
    ];
    if !blocks.iter().flat_map(|block| &block.stmts).any(
        |stmt| matches!(&stmt.kind, StmtKind::Assign { dest, .. } if saved.contains(&dest.index)),
    ) {
        return;
    }
    let bits = |contains: &dyn Fn(&u16) -> bool| {
        u8::from(contains(&saved[0])) | (u8::from(contains(&saved[1])) << 1)
    };
    let step = |stmt: &Stmt, live: u8| {
        let (writes, reads) = vlk_ir::ir::visit::statement_registers(stmt);
        (live & !bits(&|register| writes.contains(register)))
            | bits(&|register| reads.contains(register))
    };
    let cfg = vlk_ir::ir::cfg::Cfg::normal(blocks);
    let leaving = |entries: &[u8], index: usize| {
        cfg.successors[index]
            .iter()
            .fold(0, |live, next| live | entries[*next])
    };
    let entries = vlk_ir::ir::cfg::backward(&cfg, &0, |index, known, live| {
        *live = blocks[index]
            .stmts
            .iter()
            .rev()
            .fold(leaving(known, index), |live, stmt| step(stmt, live));
    });
    for (index, block) in blocks.iter_mut().enumerate() {
        let mut live = leaving(&entries, index);
        let mut kept = Vec::new();
        for stmt in block.stmts.drain(..).rev() {
            if matches!(&stmt.kind, StmtKind::Assign { dest, .. }
                if saved.contains(&dest.index) && live & (1 << (dest.index - saved[0])) == 0)
            {
                continue;
            }
            live = step(&stmt, live);
            kept.push(stmt);
        }
        kept.reverse();
        block.stmts = kept;
    }
}
