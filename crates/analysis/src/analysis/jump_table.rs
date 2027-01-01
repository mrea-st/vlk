use std::cell::{OnceCell, RefCell};
use vlk_arch::arch::RegisterIndex;

use rustc_hash::FxHashSet;
use std::collections::BTreeSet;

use vlk_base::target::Isa;
use vlk_ir::ir::semantics::mask;
use vlk_ir::ir::{BinOp, Block, Expr, Stmt, StmtKind};
use vlk_loader::loader::{ArmMode, Image};
use vlk_program::program::{JumpTable, Program};

use crate::ssa::ranges::{Fact, Ranges};
use address::{Indexed, Jump};
use graph::{ANYWHERE_START, Graph, Known};

mod address;
mod graph;

/// The jumps in `blocks` through tables of addresses or offsets the image holds. An index
/// takes the values the branches before the jump and its own computation leave it; where
/// they leave more than the table holds, entries are read while they lead into `extent`,
/// to none of the addresses in `between`, where no instruction starts, and before any
/// address the code computes. A jump that calls one of a table of functions is none of them.
pub fn recover(
    blocks: &[Block],
    program: &Program,
    extent: std::ops::Range<u64>,
    between: &FxHashSet<u64>,
) -> Vec<JumpTable> {
    let mut known = Known::default();
    // A table's cases may bring other values to the next jump, or be the way to it. A jump
    // leads nowhere until its table is found: what it brings to the code of its own cases
    // would hide the table. Those whose table is not found then lead anywhere.
    loop {
        let tables = Tables {
            program,
            extent: extent.clone(),
            between,
            known: &known,
        };
        let recovered = tables.recover(blocks);
        if recovered.is_empty() {
            return recovered;
        }
        let mut grown = false;
        for table in &recovered {
            let targets = known.entry(table.block_start).or_default();
            let unknown = table.estimated.then_some(ANYWHERE_START);
            for target in table.targets().into_iter().chain(unknown) {
                grown |= targets.insert(target);
            }
        }
        if !grown {
            for block in blocks {
                if ends_in_jump(block)
                    && recovered
                        .iter()
                        .all(|table| table.block_start != block.start)
                {
                    let targets = known.entry(block.start).or_default();
                    grown |= targets.insert(ANYWHERE_START);
                }
            }
        }
        if !grown {
            return recovered;
        }
    }
}

/// Whether `block` ends in a jump to an address it computes.
pub(super) fn ends_in_jump(block: &Block) -> bool {
    matches!(
        block.stmts.last(),
        Some(Stmt {
            kind: StmtKind::BrIndirect { .. },
            ..
        })
    )
}

struct Tables<'a> {
    program: &'a Program,
    extent: std::ops::Range<u64>,
    between: &'a FxHashSet<u64>,
    known: &'a Known,
}

/// The values of an index with the case each leads to, and where the entries are.
struct Entries {
    cases: Vec<(u64, u64)>,
    table: std::ops::Range<u64>,
    estimated: bool,
}

impl Tables<'_> {
    fn recover(&self, blocks: &[Block]) -> Vec<JumpTable> {
        if !blocks.iter().any(ends_in_jump) {
            return Vec::new();
        }
        let Some(mut graph) = Graph::new(self.program.image(), blocks, self.known) else {
            return Vec::new();
        };
        let found: Vec<_> = {
            let ranges = Ranges::solve(&graph.ssa);
            graph
                .jumps(blocks)
                .into_iter()
                .filter(|(block, ..)| ranges.executable(*block))
                .map(|(block, own, target)| {
                    let jump = Jump {
                        graph: &graph,
                        ranges: &ranges,
                        image: self.program.image(),
                        block,
                        target: &target,
                        facts: RefCell::default(),
                    };
                    let found = self.entries(&jump).into_iter().map(|(index, entries)| {
                        let default = default(&jump, &index);
                        (jump.without_offset(&index), index, entries, default)
                    });
                    (block, own, found.collect::<Vec<_>>())
                })
                .collect()
        };
        let heights = OnceCell::new();
        // Whether the frame the function opened is released again where the block ends.
        let released = |own: usize| {
            let heights = heights.get_or_init(|| {
                crate::lift::stack_heights(blocks, self.program.image(), self.extent.start)
            });
            heights[own] == Some(0) && heights.iter().flatten().any(|height| *height < 0)
        };
        found
            .into_iter()
            .filter(|(_, own, found)| {
                let mut entries = found.iter().map(|(_, _, entries, _)| entries);
                !entries.any(|entries| self.functions(entries)) || !released(*own)
            })
            .filter_map(|(block, own, found)| {
                let end = blocks[own].stmts.len() - 1;
                let (shifted, (index, width, read_at), entries, default) = found
                    .into_iter()
                    .find_map(|(shifted, index, entries, default)| {
                        let read = read_index(&mut graph, block, end, shifted.as_ref(), &index)?;
                        Some((shifted, read, entries, default))
                    })?;
                let (_, offset, bits) = shifted.unwrap_or((Expr::number(0), 0, 64));
                Some(JumpTable {
                    block_start: blocks[own].start,
                    index,
                    width,
                    read_at: (read_at < end).then_some(read_at),
                    cases: entries
                        .cases
                        .iter()
                        .map(|(value, case)| (case_value(*value, offset, bits), *case))
                        .collect(),
                    default,
                    table: (entries.table.start, entries.table.end - entries.table.start),
                    estimated: entries.estimated,
                })
            })
            .collect()
    }

    /// Whether the cases may be functions of their own: none lies in the function, and none
    /// is the code after it, which the scan for functions may have parted from it.
    fn functions(&self, entries: &Entries) -> bool {
        let start = self.extent.start;
        let functions = &self.program.image().functions;
        let Some(function) = functions.get(&start) else {
            return false;
        };
        let end = start.saturating_add(function.size.unwrap_or(super::UNKNOWN_SIZE));
        let next = functions.range(start + 1..).next().map(|(next, _)| *next);
        let own = |case: u64| (start..end).contains(&case) || next == Some(case);
        !entries.cases.iter().any(|(_, case)| own(*case))
    }

    /// The indices the entry the jump reads may be counted with, the best first, each with
    /// the entries it leads to.
    fn entries(&self, jump: &Jump) -> Vec<(Expr, Entries)> {
        let Some((entry, read)) = jump
            .entry()
            .and_then(|entry| Some((entry, jump.graph.memory.read_of(entry)?)))
        else {
            return Vec::new();
        };
        let width = u64::from(read.width);
        // An index counts entries from where the table is; where no such index is found or
        // left to read, a distance in bytes takes its place, and the address last.
        let mut ways = jump.indexed(&read.address);
        ways.sort_by_key(|way| (way.base == 0, !way.scale.is_multiple_of(width)));
        let (estimated, whole): (Vec<_>, Vec<_>) = ways
            .iter()
            .filter_map(|way| Some((way, self.read(jump, entry, width, way)?)))
            .partition(|(_, entries)| entries.estimated);
        if whole.is_empty() {
            let first = estimated.into_iter().next();
            return first
                .map(|(way, entries)| self.counted(way, width, entries))
                .into_iter()
                .collect();
        }
        // Another index into the same table has as many entries.
        let table = whole[0].1.table.clone();
        let count = whole[0].1.cases.len();
        let same = estimated.into_iter().filter_map(|(way, mut entries)| {
            if entries.table.start != table.start || entries.cases.len() < count {
                return None;
            }
            entries.cases.truncate(count);
            let (table, estimated) = (table.clone(), false);
            Some((
                way,
                Entries {
                    table,
                    estimated,
                    ..entries
                },
            ))
        });
        whole
            .into_iter()
            .chain(same)
            .map(|(way, entries)| self.counted(way, width, entries))
            .collect()
    }

    /// The entries the index of `way` leads to. What the index may be is no more than an
    /// upper bound, so the table ends before that at the next one, at the first entry that
    /// leads nowhere, or at its first case, whose code lies there; and it begins no earlier
    /// than its own address.
    fn read(
        &self,
        jump: &Jump,
        entry: RegisterIndex,
        width: u64,
        way: &Indexed,
    ) -> Option<Entries> {
        let fact = jump.fact(&way.index, true);
        // A branch that bounds the index shows that every entry is meant, one in a part of
        // the function that lies elsewhere too.
        let bounded = fact.singleton().is_some() || default(jump, &way.index).is_some();
        let before = Some(jump.wrap(way.table.wrapping_sub(way.base)))
            .filter(|before| *before <= jump.wrap(u64::MAX) >> 1)
            .map_or(0, |before| before.div_ceil(way.scale));
        let mut cases = Vec::new();
        let mut table: Option<std::ops::Range<u64>> = None;
        let mut limit = u64::MAX;
        let mut gaps = false;
        let mut estimated = false;
        for value in fact.meet(Fact::range(before, u64::MAX)?)?.values() {
            let at = jump.wrap(way.base.wrapping_add(way.scale.wrapping_mul(value)));
            let start = match &table {
                Some(table) if at < table.end => return None,
                Some(table) => {
                    gaps |= at != table.end;
                    table.start
                }
                None => {
                    limit = self.next_table(at, width);
                    at
                }
            };
            let case = (at < limit)
                .then(|| self.case(jump, entry, at, width))
                .flatten()
                .filter(|case| bounded || self.extent.contains(case))
                .filter(|case| !(start..=at).contains(case));
            let Some(case) = case else {
                estimated = true;
                break;
            };
            if case > start {
                limit = limit.min(case);
            }
            cases.push((value, case));
            table = Some(start..at + width);
        }
        if estimated && (gaps || cases.len() < 2) {
            return None;
        }
        Some(Entries {
            table: table?,
            cases,
            estimated,
        })
    }

    /// The index of `way` with its `entries`, of `width` bytes each: an address is counted
    /// from where the table starts, and a distance in bytes that leads only to whole entries
    /// is divided to count them.
    fn counted(&self, way: &Indexed, width: u64, mut entries: Entries) -> (Expr, Entries) {
        let image = self.program.image();
        let start = entries.table.start;
        let mut index = way.index.clone();
        let address = entries
            .cases
            .first()
            .is_some_and(|(value, _)| image.section_at(*value).is_some());
        if address && image.section_at(way.base).is_none() {
            index = Expr::bin(BinOp::Sub, index, Expr::address(start));
            for (value, _) in &mut entries.cases {
                *value = value.wrapping_sub(start);
            }
        }
        let parts = width / way.scale;
        let mut values = entries.cases.iter().map(|(value, _)| value);
        if parts > 1 && values.all(|value| value.is_multiple_of(parts)) {
            let by = Expr::number(parts.trailing_zeros().into());
            index = Expr::bin(BinOp::Shr, index, by);
            for (value, _) in &mut entries.cases {
                *value /= parts;
            }
        }
        (index, entries)
    }

    /// Where the code computes the next address an entry of the table at `start` could have.
    fn next_table(&self, start: u64, width: u64) -> u64 {
        self.program
            .facts()
            .addressed
            .get_or_init(|| referenced_addresses(self.program.image()))
            .range(start.saturating_add(1)..)
            .copied()
            .find(|address| (address - start).is_multiple_of(width))
            .unwrap_or(u64::MAX)
    }

    /// Where the jump goes by the entry at `at`, when that is code of the instruction set
    /// it selects, an instruction may start there and the program cannot write the entry.
    fn case(&self, jump: &Jump, entry: RegisterIndex, at: u64, width: u64) -> Option<u64> {
        let image = self.program.image();
        image.section_at(at).filter(|section| section.fixed())?;
        at.checked_add(width)?;
        let word = image.value(image.read_vaddr(at, width)?);
        let target = jump.goes(entry, word)?;
        let case = image.code_address(target);
        let selected = image.isa != Isa::Arm32
            || match image.arm_mode(case) {
                ArmMode::Thumb => target & 1 != 0,
                ArmMode::Arm => target.is_multiple_of(4),
                ArmMode::Data => false,
            };
        (selected && image.is_code(case) && !self.between.contains(&case)).then_some(case)
    }
}

/// Where the branch that limits `index` goes when the index is past the table.
fn default(jump: &Jump, index: &Expr) -> Option<u64> {
    let dominators = jump.graph.ssa.cfg.dominators();
    jump.values(index)
        .into_iter()
        .filter_map(|value| jump.ranges.bounding_edge(value, jump.block))
        .reduce(|one, other| {
            if dominators.dominates(one.1, other.1) {
                other
            } else {
                one
            }
        })
        .and_then(|(from, to)| jump.graph.other_way(from, to))
}

/// The index as the block's registers and memory hold it, how many of its bits count, and
/// the last statement of the block before which they do: the value it was before a
/// constant was added to it, when that is `shifted`.
fn read_index(
    graph: &mut Graph,
    block: usize,
    end: usize,
    shifted: Option<&(Expr, u64, u32)>,
    index: &Expr,
) -> Option<(Expr, u8, usize)> {
    (0..=end).rev().find_map(|at| {
        let Some((value, offset, bits)) = shifted else {
            return Some((graph.readable(index, block, at)?, 64, at));
        };
        let value = graph.readable(value, block, at).or_else(|| {
            let index = graph.readable(index, block, at)?;
            Some(Expr::bin(BinOp::Sub, index, Expr::number(*offset)))
        })?;
        Some(match bits {
            8 | 16 | 32 => (value, *bits as u8, at),
            _ => (low_bits(value, *bits), 64, at),
        })
    })
}

/// The value, of `bits`, that `offset` is added to for the index `value`.
fn case_value(value: u64, offset: u64, bits: u32) -> i64 {
    (value.wrapping_sub(offset) & mask(bits)) as i64
}

fn low_bits(expr: Expr, bits: u32) -> Expr {
    let widest = crate::ssa::ranges::of(&expr).hi;
    if widest <= mask(bits) {
        expr
    } else {
        Expr::bin(BinOp::And, expr, Expr::number(mask(bits)))
    }
}

/// Puts a switch in the place of each jump, and gives the blocks that held one to the
/// address in a register, with that register.
pub fn apply(blocks: &mut [Block], recovered: &[JumpTable]) -> Vec<(usize, RegisterIndex)> {
    let mut held = Vec::new();
    for entry in recovered {
        let Some(position) = blocks
            .iter()
            .position(|block| block.start == entry.block_start)
        else {
            continue;
        };
        let block = &mut blocks[position];
        if !ends_in_jump(block) {
            continue;
        }
        let jump = block.stmts.pop();
        if let Some(Stmt {
            kind:
                StmtKind::BrIndirect {
                    target: Expr::Reg { index, .. },
                },
            ..
        }) = &jump
        {
            held.push((position, *index));
        }
        let at = jump.and_then(|stmt| stmt.at);
        let index = match entry.read_at {
            None => entry.index.clone(),
            Some(position) => {
                block.stmts.insert(
                    position,
                    Stmt::assign(
                        vlk_ir::ir::RegRef {
                            index: vlk_ir::ir::SWITCH_INDEX,
                            width: 64,
                        },
                        entry.index.clone(),
                    ),
                );
                Expr::reg(vlk_ir::ir::SWITCH_INDEX, 64)
            }
        };
        block.stmts.push(Stmt {
            at,
            kind: StmtKind::Switch {
                width: entry.width,
                index,
                cases: entry.cases.clone(),
                default: entry.default,
                open: entry.estimated,
            },
        });
    }
    held
}

/// Removes table bytes decoded as instructions when no control-flow path
/// reaches them. An unresolved jump may still enter them, so keeps them.
pub(super) fn drop_data(
    blocks: &mut Vec<Block>,
    recovered: &[JumpTable],
    landing_pads: &[(u64, Vec<(u64, u64)>)],
) {
    if recovered.is_empty() {
        return;
    }
    let cfg = vlk_ir::ir::cfg::Cfg::new(blocks, landing_pads);
    let Some(seen) = cfg.reached_within() else {
        return;
    };
    let mut index = 0;
    blocks.retain(|block| {
        let reached = seen[index];
        index += 1;
        reached
            || !recovered.iter().any(|entry| {
                let (start, size) = entry.table;
                block.start >= start && block.start - start < size
            })
    });
}

/// The addresses `lea r, [rip + d]`, or `adrp` and the `add` right after it,
/// compute anywhere in the code.
pub(crate) fn referenced_addresses(image: &Image) -> BTreeSet<u64> {
    let mut out = BTreeSet::new();
    for section in image.sections.iter().filter(|section| section.executable) {
        let Some(bytes) = image.bytes_from(section.vaddr, section.size) else {
            continue;
        };
        match image.isa {
            vlk_base::target::Isa::X86_64 => {
                for (at, window) in bytes.windows(7).enumerate() {
                    if let Some(address) =
                        rip_relative_lea(window, section.vaddr.wrapping_add(at as u64))
                    {
                        out.insert(address);
                    }
                }
            }
            vlk_base::target::Isa::AArch64 => {
                let words = bytes.as_chunks::<4>().0;
                for (index, pair) in words.windows(2).enumerate() {
                    let (adrp, add) = (u32::from_le_bytes(pair[0]), u32::from_le_bytes(pair[1]));
                    let site = section.vaddr.wrapping_add(index as u64 * 4);
                    if let Some(address) = adrp_add(adrp, add, site) {
                        out.insert(address);
                    }
                }
            }
            vlk_base::target::Isa::Arm32
            | vlk_base::target::Isa::I386
            | vlk_base::target::Isa::RiscV32
            | vlk_base::target::Isa::RiscV64
            | vlk_base::target::Isa::Mips32
            | vlk_base::target::Isa::Mips64
            | vlk_base::target::Isa::PowerPc
            | vlk_base::target::Isa::PowerPc64
            | vlk_base::target::Isa::Wasm32
            | vlk_base::target::Isa::Unsupported => {}
        }
    }
    out
}

fn rip_relative_lea(bytes: &[u8], site: u64) -> Option<u64> {
    if bytes[0] & 0xf8 != 0x48 || bytes[1] != 0x8d || bytes[2] & 0xc7 != 0x05 {
        return None;
    }
    let displacement = i32::from_le_bytes([bytes[3], bytes[4], bytes[5], bytes[6]]);
    Some(
        site.wrapping_add(7)
            .wrapping_add(displacement as i64 as u64),
    )
}

/// The address `adrp xd, page` at `site` followed by `add xd', xd, #imm12`
/// (no shift) computes. An ADRP into the zero register pairs with no ADD,
/// whose register 31 is the stack pointer.
fn adrp_add(adrp: u32, add: u32, site: u64) -> Option<u64> {
    if adrp & 0x1f == 31 || add & 0xffc0_0000 != 0x9100_0000 || (add >> 5) & 0x1f != adrp & 0x1f {
        return None;
    }
    let page = vlk_arch::arch::aarch64::page(adrp, site)?;
    Some(page.wrapping_add(u64::from((add >> 10) & 0xfff)))
}

#[cfg(test)]
mod tests;

#[cfg(kani)]
mod proofs {
    use super::*;

    #[kani::proof]
    fn referenced_addresses_follow_the_encodings() {
        let bytes: [u8; 7] = kani::any();
        let site: u64 = kani::any();
        let lea =
            bytes[0] & 0xf8 == 0x48 && bytes[1] == 0x8d && bytes[2] >> 6 == 0 && bytes[2] & 7 == 5;
        let displacement = i128::from(i32::from_le_bytes([bytes[3], bytes[4], bytes[5], bytes[6]]));
        let expected = (i128::from(site) + 7 + displacement).rem_euclid(1 << 64) as u64;
        assert_eq!(rip_relative_lea(&bytes, site), lea.then_some(expected));

        let adrp: u32 = kani::any();
        let add: u32 = kani::any();
        // ADRP: op=1 and bits 28..24 = 10000. ADD (immediate): sf=1, op=0, S=0,
        // bits 28..23 = 100010, sh=0, Rn the ADRP's Rd.
        let pair = adrp >> 31 == 1
            && (adrp >> 24) & 0x1f == 0x10
            && add >> 22 == 0x244
            && adrp & 0x1f != 31
            && (add >> 5) & 0x1f == adrp & 0x1f;
        let immediate = ((adrp >> 29) & 0x3) | ((adrp >> 3) & 0x1f_fffc);
        let pages = if immediate & (1 << 20) != 0 {
            i128::from(immediate) - (1 << 21)
        } else {
            i128::from(immediate)
        };
        let target = i128::from(site & !0xfff) + pages * 4096 + i128::from((add >> 10) & 0xfff);
        let target = target.rem_euclid(1 << 64) as u64;
        assert_eq!(adrp_add(adrp, add, site), pair.then_some(target));
        kani::cover!(pair && pages < 0, "a page below the site");
    }

    /// A case names the value that the offset is added to for its index.
    #[kani::proof]
    fn case_values_name_the_checked_value() {
        let bits: u32 = kani::any();
        kani::assume((1..=64).contains(&bits));
        let (value, offset): (u64, u64) = (kani::any(), kani::any());
        kani::assume(value & mask(bits) == value);
        let index = value.wrapping_add(offset) & mask(bits);
        assert_eq!(case_value(index, offset, bits) as u64, value);
        kani::cover!(
            bits == 32 && offset > 0xffff_0000,
            "a 32-bit negative constant"
        );
    }
}
