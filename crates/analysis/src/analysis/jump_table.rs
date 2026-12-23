use vlk_ir::ir::semantics::mask;
use vlk_ir::ir::{BinOp, Block, Expr, Stmt, StmtKind};
use vlk_loader::loader::Image;
use vlk_program::program::Program;

mod own_address;

#[derive(Debug, Clone)]
pub struct Recovered {
    pub block_start: u64,
    pub index: Expr,
    pub cases: Vec<(i64, u64)>,
    pub default: Option<u64>,
    pub table: (u64, u64),
    /// No bounds check limits the index, so the length is where the entries seem to end
    /// and the jump may take entries past it.
    pub estimated: bool,
}

impl Recovered {
    pub fn targets(&self) -> Vec<u64> {
        let mut targets: Vec<u64> = self.cases.iter().map(|(_, target)| *target).collect();
        targets.extend(self.default);
        targets
    }
}

/// A table with no bounds check has its entries read while they point into `extent`
/// and before any address the code computes.
pub fn recover(
    blocks: &[Block],
    program: &Program,
    extent: std::ops::Range<u64>,
) -> Vec<Recovered> {
    if !blocks.iter().any(|block| {
        matches!(
            block.stmts.last(),
            Some(Stmt {
                kind: StmtKind::BrIndirect { .. },
                ..
            })
        )
    }) {
        return Vec::new();
    }
    let mut recovered = recover_once(blocks, program, &extent, &[]);
    for _ in 0..4 {
        let again = recover_once(blocks, program, &extent, &recovered);
        if again.len() <= recovered.len() {
            break;
        }
        recovered = again;
    }
    recovered
}

fn recover_once(
    blocks: &[Block],
    program: &Program,
    extent: &std::ops::Range<u64>,
    known: &[Recovered],
) -> Vec<Recovered> {
    let image = program.image();
    let resolved = (image.isa == vlk_base::target::Isa::I386)
        .then(|| own_address::resolved(blocks, known))
        .flatten();
    let blocks = resolved.as_deref().unwrap_or(blocks);
    let starts = program
        .facts()
        .addressed
        .get_or_init(|| referenced_addresses(image));
    // On MIPS a table's address plus the index may be set some blocks
    // before the jump through it.
    let read_only = |address: u64| {
        image
            .section_at(address)
            .is_some_and(|section| section.read_only && !section.executable)
    };
    let held = held_constants(blocks, known, image.isa.mips().then_some(&read_only));
    let mut recovered = Vec::new();
    for (index, block) in blocks.iter().enumerate() {
        let Some(Stmt {
            kind: StmtKind::BrIndirect { target, .. },
            ..
        }) = block.stmts.last()
        else {
            continue;
        };
        let checked = index
            .checked_sub(1)
            .and_then(|previous| blocks.get(previous));
        let bound = checked.and_then(bound);
        let limits = Limits {
            extent: extent.clone(),
            tables: starts,
            held: &held[index],
        };
        if let Some(mut entry) = recognize(block, target, image, bound, checked, &limits) {
            entry.block_start = block.start;
            recovered.push(entry);
        }
    }
    recovered
}

pub(crate) fn bound(block: &Block) -> Option<Bound> {
    let Some(last) = block.stmts.last() else {
        return None;
    };
    let StmtKind::Brif {
        cond,
        lhs,
        rhs,
        target,
        ..
    } = &last.kind
    else {
        return Option::None;
    };
    let environment = environment_from(block, &[lhs, rhs], rustc_hash::FxHashMap::default());
    // The limit is a constant, or a register the block loaded one into;
    // `limit < x` and `limit <= x` are the same checks written from the
    // other side.
    let limit_of = |expr: &Expr| match expr {
        Expr::Const(limit) => Some(*limit),
        Expr::Reg { .. } => match resolve(expr, &environment) {
            Expr::Const(limit) => Some(limit),
            _ => None,
        },
        _ => None,
    };
    // A machine without flags sets a register to whether the value is
    // below the limit and branches away when it is zero: `x < limit ? 1 :
    // 0`, compared with zero, is the check `x >= limit`.
    let flagless = match (cond, limit_of(rhs)) {
        (vlk_ir::ir::Cond::Eq, Some(0)) => {
            match strip_constant_masks(&resolve(lhs, &environment)) {
                Expr::Select {
                    cond: vlk_ir::ir::Cond::Cc,
                    lhs: value,
                    rhs: limit,
                    then,
                    els,
                } if constant(then) == Some(1) && constant(els) == Some(0) => {
                    constant(limit).map(|limit| ((**value).clone(), limit))
                }
                _ => None,
            }
        }
        _ => None,
    };
    let (cond, resolved, limit) = match flagless {
        Some((value, limit)) => (vlk_ir::ir::Cond::Cs, value, limit),
        None => {
            let (cond, lhs, limit) = match (cond, limit_of(rhs), limit_of(lhs)) {
                (vlk_ir::ir::Cond::Hi | vlk_ir::ir::Cond::Cs, Some(limit), _) => {
                    (*cond, lhs, limit)
                }
                (vlk_ir::ir::Cond::Cc, None, Some(limit)) => (vlk_ir::ir::Cond::Hi, rhs, limit),
                (vlk_ir::ir::Cond::Ls, None, Some(limit)) => (vlk_ir::ir::Cond::Cs, rhs, limit),
                _ => return Option::None,
            };
            (cond, resolve(lhs, &environment), limit)
        }
    };
    let limit = &limit;
    let cond = &cond;
    let bits = match vlk_ir::ir::semantics::width(&resolved) {
        0 => 64,
        bits => bits.min(64),
    };
    // The bounds check may test `x - k`; folding `k` into the case values
    // lets the switch read `x` with the source's own case values.
    let (switch_base, offset) = without_offset(&resolved, bits);
    let minimum = lowest_case(offset, bits);
    let switch_base = switch_base.clone();
    // A count that does not fit stays a recognized check with no cases, so
    // the table is rejected rather than sized by scanning.
    let inclusive = *cond == vlk_ir::ir::Cond::Hi;
    let count = case_count(inclusive, *limit & mask(bits)).unwrap_or(0);
    Option::Some(Bound {
        count,
        default: Option::Some(*target),
        minimum,
        switch_base,
        bits,
    })
}

pub(crate) struct Bound {
    count: i64,
    default: Option<u64>,
    minimum: i64,
    switch_base: Expr,
    /// The width the check compares at, which the cases name values of.
    bits: u32,
}

/// `expr` as a value and the constant added to it, equal modulo `bits`.
fn without_offset(mut expr: &Expr, bits: u32) -> (&Expr, u64) {
    let mut offset = 0u64;
    while let Expr::Bin { op, lhs, rhs } = expr
        && let Some(value) = constant(rhs)
    {
        offset = match op {
            BinOp::Add => offset.wrapping_add(value),
            BinOp::Sub => offset.wrapping_sub(value),
            BinOp::And if value & mask(bits) == mask(bits) => offset,
            _ => break,
        };
        expr = lhs;
    }
    (expr, offset & mask(bits))
}

/// The value the check at `bits` lets through as entry 0 when it adds `offset`.
fn lowest_case(offset: u64, bits: u32) -> i64 {
    (offset.wrapping_neg() & mask(bits)) as i64
}

/// The number of values an unsigned check lets through to the table, when
/// it fits the signed count the cases use: `value > limit` (inclusive)
/// passes `0..=limit`, `value >= limit` passes `0..limit`.
fn case_count(inclusive: bool, limit: u64) -> Option<i64> {
    let Ok(limit) = i64::try_from(limit) else {
        return None;
    };
    if inclusive {
        limit.checked_add(1)
    } else {
        Some(limit)
    }
}

/// The switch reads a zero-extended value of `bits`, so its cases are such values.
fn case_value(minimum: i64, position: i64, bits: u32) -> i64 {
    (minimum.wrapping_add(position) as u64 & mask(bits)) as i64
}

/// Gives the 32-bit addresses `expr` reads the signed displacement that the
/// rest of the code reaches the same frame slot with.
fn signed_displacements(expr: &mut Expr) {
    if let Expr::Load { addr, .. } = expr
        && let Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
        } = addr.as_mut()
        && matches!(**rhs, Expr::Const(0xffff_ffff))
        && let Expr::Bin {
            op: BinOp::Add,
            rhs: displacement,
            ..
        } = lhs.as_mut()
        && let Expr::Const(value) = displacement.as_mut()
    {
        *value = vlk_ir::ir::semantics::sign_extend(*value, 32) as u64;
    }
    for child in vlk_ir::ir::visit::children_mut(expr) {
        signed_displacements(child);
    }
}

fn low_bits(expr: Expr, bits: u32) -> Expr {
    if largest(&expr) <= mask(bits) {
        expr
    } else {
        Expr::bin(BinOp::And, expr, Expr::Const(mask(bits)))
    }
}

fn entry_address(table: u64, position: u64, entry_bytes: u64) -> Option<u64> {
    let Some(distance) = position.checked_mul(entry_bytes) else {
        return None;
    };
    table.checked_add(distance)
}

fn entry_address32(table: u64, position: u64) -> Option<u64> {
    let Some(at) = entry_address(table, position, 4) else {
        return None;
    };
    (at <= u64::from(u32::MAX) - 3).then_some(at)
}

fn unsigned_offset(entry: u16, scale: i64) -> Option<i64> {
    let Ok(scale) = u32::try_from(scale) else {
        return None;
    };
    i64::from(entry).checked_shl(scale)
}

pub fn apply(blocks: &mut [Block], recovered: &[Recovered]) {
    for entry in recovered {
        let Some(block) = blocks
            .iter_mut()
            .find(|block| block.start == entry.block_start)
        else {
            continue;
        };
        if !matches!(
            block.stmts.last(),
            Some(Stmt {
                kind: StmtKind::BrIndirect { .. },
                ..
            })
        ) {
            continue;
        }
        let at = block.stmts.pop().and_then(|stmt| stmt.origin());
        if let Some(register) = register_holding_index(block, &entry.index) {
            block.stmts.push(Stmt {
                at,
                kind: StmtKind::Switch {
                    index: Expr::reg(register, 64),
                    cases: entry.cases.clone(),
                    default: entry.default,
                    open: false,
                },
            });
            continue;
        }
        // The index reads the registers as the block receives them; one the
        // block writes first is read into a register of its own up front.
        let mut read = rustc_hash::FxHashSet::default();
        vlk_ir::ir::visit::collect_reads(&entry.index, &mut read);
        let overwritten = block.stmts.iter().any(|stmt| {
            vlk_ir::ir::visit::statement_writes(stmt)
                .iter()
                .any(|written| read.contains(written))
        });
        let index = if overwritten {
            block.stmts.insert(
                0,
                Stmt::assign(
                    vlk_ir::ir::RegRef {
                        index: vlk_ir::ir::SWITCH_INDEX,
                        width: 64,
                    },
                    entry.index.clone(),
                ),
            );
            Expr::reg(vlk_ir::ir::SWITCH_INDEX, 64)
        } else {
            entry.index.clone()
        };
        block.stmts.push(Stmt {
            at,
            kind: StmtKind::Switch {
                index,
                cases: entry.cases.clone(),
                default: entry.default,
                open: false,
            },
        });
    }
}

/// Removes table bytes decoded as instructions when no control-flow path
/// reaches them. An unresolved jump may still enter them, so keeps them.
pub(super) fn drop_data(
    blocks: &mut Vec<Block>,
    recovered: &[Recovered],
    landing_pads: &[(u64, Vec<(u64, u64)>)],
) {
    if recovered.is_empty() {
        return;
    }
    let Some(seen) = vlk_ir::ir::cfg::reachable(blocks, landing_pads) else {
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

fn register_holding_index(block: &Block, index: &Expr) -> Option<u16> {
    // Values larger than the index are not resolved, nor values read from
    // them: resolving every one doubles a register's size each time the block
    // doubles it in place. One folding back to the index, as `x - x` folds
    // to zero, is not found, and the switch reads the index itself.
    let largest = crate::passes::copies::expr_size(index);
    let mut environment = rustc_hash::FxHashMap::default();
    let mut larger = rustc_hash::FxHashSet::default();
    let mut found = None;
    for stmt in &block.stmts {
        let StmtKind::Assign { dest, value, .. } = &stmt.kind else {
            if !vlk_ir::ir::visit::statement_writes(stmt).is_empty() {
                found = None;
            }
            continue;
        };
        let mut read = rustc_hash::FxHashSet::default();
        vlk_ir::ir::visit::collect_reads(value, &mut read);
        let resolved = read
            .is_disjoint(&larger)
            .then(|| resolve(value, &environment))
            .filter(|resolved| crate::passes::copies::expr_size(resolved) <= largest);
        if found == Some(dest.index) {
            found = None;
        }
        if dest.width == 64 && resolved.as_ref() == Some(index) && found.is_none() {
            found = Some(dest.index);
        }
        match resolved {
            Some(resolved) => {
                larger.remove(&dest.index);
                environment.insert(dest.index, resolved);
            }
            None => {
                larger.insert(dest.index);
                environment.remove(&dest.index);
            }
        }
    }
    found
}

/// The largest value the index may take, from how it is computed. A
/// register's width alone bounds nothing: the check may lie elsewhere.
fn largest(index: &Expr) -> u64 {
    crate::ssa::ranges::expression(index, &|_, _| Some(crate::ssa::ranges::Fact::TOP))
        .map_or(u64::MAX, |fact| fact.hi)
}

struct Limits<'a> {
    extent: std::ops::Range<u64>,
    tables: &'a rustc_hash::FxHashSet<u64>,
    held: &'a rustc_hash::FxHashMap<u16, Expr>,
}

type Held = rustc_hash::FxHashMap<u16, Expr>;

/// Sets `named` when one of the constants is a table's address.
fn computed(expr: &Expr, table: &dyn Fn(u64) -> bool, budget: &mut u32, named: &mut bool) -> bool {
    if *budget == 0 {
        return false;
    }
    *budget -= 1;
    match expr {
        Expr::Load { .. } => false,
        Expr::Const(value) => {
            *named |= table(*value);
            true
        }
        other => vlk_ir::ir::visit::children(other)
            .into_iter()
            .all(|child| computed(child, table, budget, named)),
    }
}

fn forget(held: &mut Held, register: u16) {
    held.remove(&register);
    held.retain(|_, value| !vlk_ir::ir::visit::reads_register(value, register));
}

fn write_out(held: &mut Held, local: &Held, register: u16) {
    let Some(was) = local.get(&register) else {
        return;
    };
    let one = Held::from_iter([(register, was.clone())]);
    for (other, value) in held.iter_mut() {
        if *other != register && vlk_ir::ir::visit::reads_register(value, register) {
            *value = resolve(value, &one);
        }
    }
}

fn held_after(block: &Block, mut held: Held, table: Option<&dyn Fn(u64) -> bool>) -> Held {
    // What the block itself computed from registers alone, as an index
    // scaled before it is added to a table's address.
    let mut local = Held::default();
    for stmt in &block.stmts {
        match stmt {
            Stmt {
                kind: StmtKind::Assign { dest, value, .. },
                ..
            } => {
                let resolved = resolve(value, &held);
                if table.is_some() {
                    write_out(&mut held, &local, dest.index);
                    let kept = dest.width == 64
                        && !vlk_ir::ir::visit::reads_register(value, dest.index)
                        && computed(value, &|_| false, &mut 16, &mut false);
                    forget(&mut local, dest.index);
                    if kept {
                        local.insert(dest.index, value.clone());
                    }
                }
                match constant(&resolved) {
                    Some(value) if dest.width == 64 => {
                        forget(&mut held, dest.index);
                        held.insert(dest.index, Expr::Const(value));
                    }
                    // The sum of a table's address and an index, set
                    // some blocks before the jump through it.
                    None if dest.width == 64
                        && !vlk_ir::ir::visit::reads_register(&resolved, dest.index)
                        && table.is_some_and(|table| {
                            let mut named = false;
                            computed(&resolved, table, &mut 16, &mut named) && named
                        }) =>
                    {
                        forget(&mut held, dest.index);
                        held.insert(dest.index, resolved);
                    }
                    _ => forget(&mut held, dest.index),
                }
            }
            other => {
                for register in vlk_ir::ir::visit::statement_writes(other) {
                    if table.is_some() {
                        write_out(&mut held, &local, register);
                    }
                    forget(&mut held, register);
                    forget(&mut local, register);
                }
            }
        }
    }
    held
}

/// The registers holding one constant whenever each block starts, as a
/// table's address loaded before a loop that dispatches through it.
fn held_constants(
    blocks: &[Block],
    known: &[Recovered],
    table: Option<&dyn Fn(u64) -> bool>,
) -> Vec<Held> {
    flow(
        blocks,
        known,
        Held::default(),
        |block, held| held_after(block, held, table),
        |one, other| {
            one.iter()
                .filter(|(register, value)| other.get(register) == Some(value))
                .map(|(register, value)| (*register, value.clone()))
                .collect()
        },
    )
    .into_iter()
    .map(Option::unwrap_or_default)
    .collect()
}

/// What holds whenever each block starts, given what holds at the entry. `meet` only takes
/// facts away, so the search ends.
fn flow<S: Clone + PartialEq>(
    blocks: &[Block],
    known: &[Recovered],
    first: S,
    after: impl Fn(&Block, S) -> S,
    meet: impl Fn(&S, &S) -> S,
) -> Vec<Option<S>> {
    if blocks.is_empty() {
        return Vec::new();
    }
    let index = vlk_ir::ir::cfg::index(blocks);
    let tables: rustc_hash::FxHashMap<u64, Vec<usize>> = known
        .iter()
        .map(|table| {
            let targets = table
                .targets()
                .iter()
                .filter_map(|target| index.get(target).copied())
                .collect();
            (table.block_start, targets)
        })
        .collect();
    let successors = vlk_ir::ir::cfg::block_successors(blocks);
    let mut entry: Vec<Option<S>> = vec![None; blocks.len()];
    entry[0] = Some(first);
    let mut pending = vec![0];
    while let Some(at) = pending.pop() {
        let Some(before) = entry[at].clone() else {
            continue;
        };
        let held = after(&blocks[at], before);
        let next = match blocks[at].stmts.last() {
            Some(Stmt {
                kind: StmtKind::BrIndirect { .. },
                ..
            }) => tables.get(&blocks[at].start).map_or(&[][..], Vec::as_slice),
            _ => &successors[at],
        };
        for &successor in next {
            let merged = match &entry[successor] {
                None => held.clone(),
                Some(existing) => meet(existing, &held),
            };
            if entry[successor].as_ref() != Some(&merged) {
                entry[successor] = Some(merged);
                pending.push(successor);
            }
        }
    }
    entry
}

/// The addresses `lea r, [rip + d]`, or `adrp` and the `add` right after it,
/// compute anywhere in the code.
pub(crate) fn referenced_addresses(image: &Image) -> rustc_hash::FxHashSet<u64> {
    let mut out = rustc_hash::FxHashSet::default();
    for section in image.sections.iter().filter(|section| section.executable) {
        let Some(bytes) = image.read_vaddr(section.vaddr, section.size) else {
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
    if adrp & 0x9f00_0000 != 0x9000_0000
        || adrp & 0x1f == 31
        || add & 0xffc0_0000 != 0x9100_0000
        || (add >> 5) & 0x1f != adrp & 0x1f
    {
        return None;
    }
    let page = (((adrp >> 29) & 3) | (((adrp >> 5) & 0x7ffff) << 2)) as u64;
    let page = ((page << 43) as i64 >> 31) as u64;
    Some(
        (site & !0xfff)
            .wrapping_add(page)
            .wrapping_add(u64::from((add >> 10) & 0xfff)),
    )
}

/// The values the registers that `exprs` read hold after `block`, with each
/// assignment resolved through the ones before it. Only assignments those
/// registers depend on are resolved: a register doubled in place stays out
/// of the result unless the expressions read it.
fn environment_from(
    block: &Block,
    exprs: &[&Expr],
    mut environment: rustc_hash::FxHashMap<u16, Expr>,
) -> rustc_hash::FxHashMap<u16, Expr> {
    let mut needed = rustc_hash::FxHashSet::default();
    for expr in exprs {
        vlk_ir::ir::visit::collect_reads(expr, &mut needed);
    }
    let mut used = vec![false; block.stmts.len()];
    for (at, stmt) in block.stmts.iter().enumerate().rev() {
        if let StmtKind::Assign { dest, value, .. } = &stmt.kind
            && needed.remove(&dest.index)
        {
            used[at] = true;
            vlk_ir::ir::visit::collect_reads(value, &mut needed);
        }
    }
    for (stmt, used) in block.stmts.iter().zip(used) {
        if let StmtKind::Assign { dest, value, .. } = &stmt.kind
            && used
        {
            let resolved = resolve(value, &environment);
            environment.insert(dest.index, resolved);
        }
    }
    environment
}

struct Table {
    base: u64,
    start: u64,
    scale: i64,
    entry: Entry,
}

impl Table {
    fn entry_bytes(&self) -> u64 {
        match self.entry {
            Entry::Absolute | Entry::Offset64 => 8,
            Entry::Absolute32 => 4,
            Entry::Offset32 | Entry::Wrapped32 => 4,
            Entry::Byte => 1,
            Entry::Half => 2,
        }
    }

    fn read_case(&self, image: &Image, position: u64) -> Option<u64> {
        let offset = match self.entry {
            Entry::Absolute | Entry::Offset64 => {
                let Some(at) = entry_address(self.start, position, 8) else {
                    return None;
                };
                let Some(vaddr) = image.read_vaddr(at, 8) else {
                    return None;
                };
                image.value(vaddr) as i64
            }
            Entry::Absolute32 => {
                let Some(at) = entry_address32(self.start, position) else {
                    return None;
                };
                let Some(bytes) = image.read_vaddr(at, 4) else {
                    return None;
                };
                image.value(bytes) as i64
            }
            Entry::Offset32 | Entry::Wrapped32 => {
                let Some(at) = entry_address(self.start, position, 4) else {
                    return None;
                };
                let Some(bytes) = image.read_vaddr(at, 4) else {
                    return None;
                };
                i64::from(image.value(bytes) as u32 as i32)
            }
            Entry::Byte | Entry::Half => {
                let size = self.entry_bytes();
                let Some(at) = entry_address(self.start, position, size) else {
                    return None;
                };
                let Some(bytes) = image.read_vaddr(at, size) else {
                    return None;
                };
                let Some(offset) = unsigned_offset(image.value(bytes) as u16, self.scale) else {
                    return None;
                };
                offset
            }
        };
        let case = self.base.wrapping_add(offset as u64);
        let case = if matches!(self.entry, Entry::Wrapped32) {
            case & 0xffff_ffff
        } else {
            case
        };
        image
            .section_at(case)
            .is_some_and(|section| section.executable)
            .then_some(case)
    }

    /// How many entries a table without a bounds check has. It ends before
    /// the first case it jumps to: what lies there is that case's code.
    fn unchecked_count(&self, image: &Image, limits: &Limits) -> usize {
        let entry_bytes = self.entry_bytes();
        let mut first_case = u64::MAX;
        (0..4096u64)
            .take_while(|position| {
                let Some(at) = entry_address(self.start, *position, entry_bytes) else {
                    return false;
                };
                if at >= first_case || (*position != 0 && limits.tables.contains(&at)) {
                    return false;
                }
                let Some(case) = self.read_case(image, *position) else {
                    return false;
                };
                // Nor does a case lie in the entries themselves.
                if !limits.extent.contains(&case) || (self.start..=at).contains(&case) {
                    return false;
                }
                if case > self.start {
                    first_case = first_case.min(case);
                }
                true
            })
            .count()
    }
}

fn recognize(
    block: &Block,
    target: &Expr,
    image: &Image,
    bound: Option<Bound>,
    checked_block: Option<&Block>,
    limits: &Limits,
) -> Option<Recovered> {
    let resolved = flatten(fixed_entries(
        flatten(resolve(
            target,
            &environment_from(block, &[target], limits.held.clone()),
        )),
        image,
    ));
    // MIPS64 code adds a table's page and its offset in two steps.
    let resolved = if image.isa == vlk_base::target::Isa::Mips64 {
        join_sums(resolved)
    } else {
        resolved
    };
    // A 32-bit address wraps at 32 bits, whether or not the code's sum says so.
    let resolved = if vlk_arch::arch::pointer_bytes(image.isa) == 4
        && matches!(resolved, Expr::Bin { op: BinOp::Add, .. })
    {
        Expr::Bin {
            op: BinOp::And,
            lhs: Box::new(resolved),
            rhs: Box::new(Expr::Const(0xffff_ffff)),
        }
    } else {
        resolved
    };
    let pattern = table_pattern(&resolved).or_else(|| scaled_before(&resolved, checked_block));
    let Some((base, start, index, scale, entry)) = pattern else {
        return None;
    };
    let table = Table {
        base,
        start,
        scale,
        entry,
    };
    // A table the program may write holds no cases known here.
    if !image
        .section_at(table.start)
        .is_some_and(|section| section.read_only || section.executable)
    {
        return None;
    }
    let entry_bytes = table.entry_bytes();
    if let Some(value) = constant(&index)
        && value < 4096
    {
        let Some(case) = table.read_case(image, value) else {
            return None;
        };
        let Some(at) = entry_address(table.start, value, entry_bytes) else {
            return None;
        };
        return Some(Recovered {
            block_start: block.start,
            index: Expr::Const(value),
            cases: vec![(value as i64, case)],
            default: None,
            table: (at, entry_bytes),
            estimated: false,
        });
    }
    let (count, default, minimum, switch_base, bits, estimated) = match bound {
        Some(bound) => (
            bound.count,
            bound.default,
            bound.minimum,
            bound.switch_base,
            bound.bits,
            false,
        ),
        // A masked or bounded index takes every value up to its largest unless the table
        // ends sooner: an enum dispatch masks the index without a check.
        None if let largest = largest(&index)
            && largest < 4096 =>
        {
            let unchecked = table.unchecked_count(image, limits);
            let count = (largest as usize + 1).min(unchecked);
            if count < 2 {
                return None;
            }
            (
                count as i64,
                None,
                0,
                index.clone(),
                64,
                unchecked <= largest as usize,
            )
        }
        None => {
            let count = table.unchecked_count(image, limits);
            if count < 2 {
                return None;
            }
            (count as i64, None, 0, index.clone(), 64, true)
        }
    };
    if count <= 0 || count > 4096 {
        return None;
    }
    let mut read = rustc_hash::FxHashSet::default();
    vlk_ir::ir::visit::collect_reads(&switch_base, &mut read);
    let base_still_held = !checked_block
        .into_iter()
        .chain(std::iter::once(block))
        .flat_map(|block| &block.stmts)
        .any(|stmt| {
            vlk_ir::ir::visit::statement_writes(stmt)
                .iter()
                .any(|written| read.contains(written))
        });

    let mut cases = Vec::new();
    for position in 0..count {
        let Some(case) = table.read_case(image, position as u64) else {
            return None;
        };
        cases.push((case_value(minimum, position, bits), case));
    }

    // The value the bounds check tested, while its registers still hold it; otherwise
    // the table's index moved back to the values the cases name.
    let mut index = if minimum == 0 {
        index
    } else if base_still_held {
        low_bits(switch_base, bits)
    } else {
        low_bits(
            Expr::bin(BinOp::Add, index, Expr::Const(minimum as u64)),
            bits,
        )
    };
    signed_displacements(&mut index);
    Some(Recovered {
        block_start: block.start,
        index,
        cases,
        default,
        table: (table.start, count as u64 * entry_bytes),
        estimated,
    })
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Entry {
    Byte,
    /// An unsigned halfword, as `tbh` reads.
    Half,
    Offset32,
    Wrapped32,
    Absolute,
    Absolute32,
    /// A doubleword added to a base, as MIPS64 code adds one to gp.
    Offset64,
}

fn fixed_entries(expr: Expr, image: &Image) -> Expr {
    match expr {
        Expr::Load {
            addr,
            width,
            signed,
        } => {
            let addr = fixed_entries(*addr, image);
            let address = match &addr {
                Expr::Const(address) => Some(*address),
                Expr::Bin {
                    op: BinOp::And,
                    lhs,
                    rhs,
                } => match (lhs.as_ref(), rhs.as_ref()) {
                    (Expr::Const(address), Expr::Const(mask)) => Some(address & mask),
                    _ => None,
                },
                _ => None,
            };
            if width == vlk_arch::arch::pointer_bytes(image.isa)
                && let Some(value) = address.and_then(|address| image.fixed_table_entry(address))
            {
                return Expr::Const(value);
            }
            Expr::Load {
                addr: Box::new(addr),
                width,
                signed,
            }
        }
        Expr::Bin { op, lhs, rhs } => Expr::Bin {
            op,
            lhs: Box::new(fixed_entries(*lhs, image)),
            rhs: Box::new(fixed_entries(*rhs, image)),
        },
        other => other,
    }
}

/// Joins nested 32-bit sums, as code adding a table's address in several
/// instructions leaves them, into one 32-bit sum.
fn flatten(expr: Expr) -> Expr {
    fn terms(expr: Expr, parts: &mut Vec<Expr>, constant: &mut u64) {
        match expr {
            Expr::Bin {
                op: BinOp::Add,
                lhs,
                rhs,
            } => {
                terms(*lhs, parts, constant);
                terms(*rhs, parts, constant);
            }
            Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
            } if matches!(rhs.as_ref(), Expr::Const(0xffff_ffff))
                && matches!(
                    lhs.as_ref(),
                    Expr::Bin {
                        op: BinOp::Add | BinOp::Shl,
                        ..
                    }
                ) =>
            {
                terms(*lhs, parts, constant);
            }
            Expr::Const(value) => *constant = constant.wrapping_add(value),
            Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
            } if matches!(
                (lhs.as_ref(), rhs.as_ref()),
                (Expr::Const(_), Expr::Const(0xffff_ffff))
            ) =>
            {
                if let Expr::Const(value) = *lhs {
                    *constant = constant.wrapping_add(value & 0xffff_ffff);
                }
            }
            other => parts.push(flatten(other)),
        }
    }
    match expr {
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
        } if matches!(rhs.as_ref(), Expr::Const(0xffff_ffff))
            && matches!(lhs.as_ref(), Expr::Bin { op: BinOp::Add, .. }) =>
        {
            let (mut parts, mut constant) = (Vec::new(), 0u64);
            terms(*lhs, &mut parts, &mut constant);
            let constant = constant & 0xffff_ffff;
            let Some(sum) = parts.into_iter().reduce(|sum, part| Expr::Bin {
                op: BinOp::Add,
                lhs: Box::new(sum),
                rhs: Box::new(part),
            }) else {
                return Expr::Const(constant);
            };
            let sum = if constant == 0 {
                sum
            } else {
                Expr::Bin {
                    op: BinOp::Add,
                    lhs: Box::new(sum),
                    rhs: Box::new(Expr::Const(constant)),
                }
            };
            Expr::Bin {
                op: BinOp::And,
                lhs: Box::new(sum),
                rhs,
            }
        }
        Expr::Bin { op, lhs, rhs } => Expr::Bin {
            op,
            lhs: Box::new(flatten(*lhs)),
            rhs: Box::new(flatten(*rhs)),
        },
        Expr::Load {
            addr,
            width,
            signed,
        } => Expr::Load {
            addr: Box::new(flatten(*addr)),
            width,
            signed,
        },
        other => other,
    }
}

/// Joins the constants of nested 64-bit sums: `(x + a) + b` becomes `x + (a + b)`.
fn join_sums(expr: Expr) -> Expr {
    match expr {
        Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
        } => {
            let (lhs, rhs) = (join_sums(*lhs), join_sums(*rhs));
            match (lhs, rhs) {
                (
                    Expr::Bin {
                        op: BinOp::Add,
                        lhs: inner,
                        rhs: first,
                    },
                    Expr::Const(second),
                ) => match *first {
                    Expr::Const(first) => {
                        Expr::bin(BinOp::Add, *inner, Expr::Const(first.wrapping_add(second)))
                    }
                    first => Expr::bin(
                        BinOp::Add,
                        Expr::bin(BinOp::Add, *inner, first),
                        Expr::Const(second),
                    ),
                },
                (lhs, rhs) => Expr::bin(BinOp::Add, lhs, rhs),
            }
        }
        Expr::Bin { op, lhs, rhs } => Expr::bin(op, join_sums(*lhs), join_sums(*rhs)),
        Expr::Load {
            addr,
            width,
            signed,
        } => Expr::Load {
            addr: Box::new(join_sums(*addr)),
            width,
            signed,
        },
        other => other,
    }
}

pub(crate) fn resolve(expr: &Expr, environment: &rustc_hash::FxHashMap<u16, Expr>) -> Expr {
    match expr {
        Expr::Reg { index, .. } => match environment.get(index) {
            Some(value) => value.clone(),
            None => expr.clone(),
        },
        Expr::Bin { op, lhs, rhs } => {
            Expr::bin(*op, resolve(lhs, environment), resolve(rhs, environment))
        }
        Expr::Load {
            addr,
            width,
            signed,
        } => Expr::Load {
            addr: Box::new(resolve(addr, environment)),
            width: *width,
            signed: *signed,
        },
        Expr::SignExtend { value, width } => Expr::SignExtend {
            value: Box::new(resolve(value, environment)),
            width: *width,
        },
        Expr::Select {
            cond,
            lhs,
            rhs,
            then,
            els,
        } => Expr::Select {
            cond: *cond,
            lhs: Box::new(resolve(lhs, environment)),
            rhs: Box::new(resolve(rhs, environment)),
            then: Box::new(resolve(then, environment)),
            els: Box::new(resolve(els, environment)),
        },
        Expr::Apply { op, args } => Expr::Apply {
            op: *op,
            args: args.iter().map(|arg| resolve(arg, environment)).collect(),
        },
        Expr::Const(_) => expr.clone(),
    }
}

fn strip_constant_masks(expr: &Expr) -> &Expr {
    match expr {
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
        } if matches!(rhs.as_ref(), Expr::Const(_)) => strip_constant_masks(lhs),
        _ => expr,
    }
}

pub(crate) fn constant(expr: &Expr) -> Option<u64> {
    match expr {
        Expr::Const(value) => Some(*value),
        _ => None,
    }
}

fn unwrap_mask(expr: &Expr) -> &Expr {
    if let Expr::Bin {
        op: BinOp::And,
        lhs,
        rhs,
    } = expr
        && matches!(
            rhs.as_ref(),
            Expr::Const(0xffff_ffff) | Expr::Const(u64::MAX)
        )
    {
        return unwrap_mask(lhs);
    }
    expr
}

/// Matches `base + (table[index] << scale)`, `base + sext(table[index])`, or
/// `table[index]` of 8- or 4-byte addresses. A 32-bit table whose index the checking
/// block left times four reads that register over four.
fn scaled_before(
    expr: &Expr,
    checked_block: Option<&Block>,
) -> Option<(u64, u64, Expr, i64, Entry)> {
    let Expr::Load {
        addr,
        width: 4,
        signed: false,
    } = strip_constant_masks(expr)
    else {
        return None;
    };
    let Expr::Bin {
        op: BinOp::Add,
        lhs,
        rhs,
    } = unwrap_mask(addr)
    else {
        return None;
    };
    let (table, register) = match (lhs.as_ref(), rhs.as_ref()) {
        (Expr::Const(table), Expr::Reg { index, .. })
        | (Expr::Reg { index, .. }, Expr::Const(table)) => (*table, *index),
        _ => return None,
    };
    let scaled = checked_block?
        .stmts
        .iter()
        .rev()
        .find_map(|stmt| match &stmt.kind {
            StmtKind::Assign { dest, value, .. } if dest.index == register => Some(matches!(
                unwrap_mask(value),
                Expr::Bin { op: BinOp::Shl, rhs, .. } if constant(rhs) == Some(2)
            )),
            _ => None,
        });
    if scaled != Some(true) {
        return None;
    }
    let index = Expr::bin(BinOp::Shr, Expr::reg(register, 32), Expr::Const(2));
    Some((0, table & 0xffff_ffff, index, 0, Entry::Absolute32))
}

fn table_pattern(expr: &Expr) -> Option<(u64, u64, Expr, i64, Entry)> {
    // A 32-bit entry read without a sign is the same under a mask of 32
    // bits.
    let expr = match expr {
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
        } if constant(rhs) == Some(0xffff_ffff)
            && matches!(
                lhs.as_ref(),
                Expr::Load {
                    width: 4,
                    signed: false,
                    ..
                }
            ) =>
        {
            lhs.as_ref()
        }
        expr => expr,
    };
    // RISC-V reads one with its sign, which an address the image holds lacks.
    if let Expr::Load {
        addr,
        width: width @ (4 | 8),
        ..
    } = expr
    {
        let address = match addr.as_ref() {
            Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
            } if *width == 4 && constant(rhs) == Some(0xffff_ffff) => lhs.as_ref(),
            _ => addr,
        };
        let (Some(table), Some(index)) = (table_address(address), index_expression(address)) else {
            return None;
        };
        if *width == 4 && !absolute32_address(address) {
            return None;
        }
        let entry = if *width == 4 {
            Entry::Absolute32
        } else {
            Entry::Absolute
        };
        let table = if *width == 4 && address != addr.as_ref() {
            table & 0xffff_ffff
        } else {
            table
        };
        return Some((0, table, index, 0, entry));
    }
    // (base + load4(table + (index << 2))) & 0xffffffff: an unsigned offset
    // added in 32 bits, where it wraps as a signed one does.
    if let Expr::Bin {
        op: BinOp::And,
        lhs: sum,
        rhs: mask,
    } = expr
        && constant(mask) == Some(0xffff_ffff)
        && let Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
        } = sum.as_ref()
        && let Some((base, value)) = match (constant(lhs), constant(rhs)) {
            (Some(base), None) => Some((base, rhs.as_ref())),
            (None, Some(base)) => Some((base, lhs.as_ref())),
            _ => None,
        }
        && let Expr::Load {
            addr,
            width: 4,
            signed: false,
        } = strip_constant_masks(value)
        && let addr = unwrap_mask(addr)
        && let (Some(table), Some(index)) = (table_address(addr), index_expression(addr))
    {
        return Some((base, table, index, 0, Entry::Wrapped32));
    }
    // A sum masked to 32 bits names the same address while it stays below
    // that; a case beyond it is no code and is refused when it is read.
    let Expr::Bin {
        op: BinOp::Add,
        lhs,
        rhs,
    } = unwrap_mask(expr)
    else {
        return Option::None;
    };

    let (base, value) = match (constant(lhs), constant(rhs)) {
        (Some(base), None) => (base, rhs.as_ref()),
        (None, Some(base)) => (base, lhs.as_ref()),
        _ => return Option::None,
    };
    if let Expr::Bin {
        op: BinOp::Shl,
        lhs,
        rhs,
    } = value
    {
        let peeled = strip_constant_masks(lhs);
        if let (
            Expr::Load {
                addr,
                width,
                signed,
            },
            Some(scale),
        ) = (peeled, constant(rhs))
            && matches!(width, 1 | 2)
            && !*signed
            && let addr = unwrap_mask(addr)
            && let (Some(table), Some(index)) = (table_address(addr), index_expression(addr))
        {
            let entry = if *width == 1 {
                Entry::Byte
            } else {
                Entry::Half
            };
            return Some((base, table, index, scale as i64, entry));
        }
    }

    let entry = match strip_constant_masks(value) {
        Expr::SignExtend { value, width: 4 } => strip_constant_masks(value),
        other => other,
    };
    let signed = matches!(
        strip_constant_masks(value),
        Expr::SignExtend { width: 4, .. }
    ) || matches!(entry, Expr::Load { signed: true, .. });
    if let Expr::Load { addr, width: 4, .. } = entry
        && signed
        && let (Some(table), Some(index)) = (table_address(addr), index_expression(addr))
    {
        return Some((base, table, index, 0, Entry::Offset32));
    }
    if let Expr::Load { addr, width: 8, .. } = entry
        && let (Some(table), Some(index)) = (table_address(addr), index_expression(addr))
    {
        return Some((base, table, index, 0, Entry::Offset64));
    }

    Option::None
}

fn absolute32_address(address: &Expr) -> bool {
    let scaled = match address {
        Expr::Const(_) => return true,
        Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
        } if constant(lhs).is_some() => rhs,
        Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
        } if constant(rhs).is_some() => lhs,
        _ => return false,
    };
    matches!(scaled.as_ref(), Expr::Bin { op: BinOp::Mul, rhs, .. } if constant(rhs) == Some(4))
        || matches!(scaled.as_ref(), Expr::Bin { op: BinOp::Shl, rhs, .. } if constant(rhs) == Some(2))
}

fn table_address(expr: &Expr) -> Option<u64> {
    match expr {
        Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
        } => constant(lhs).or_else(|| constant(rhs)),
        Expr::Const(value) => Some(*value),
        _ => None,
    }
}

fn index_expression(expr: &Expr) -> Option<Expr> {
    match expr {
        Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
        } => {
            if constant(lhs).is_some() {
                Some(unscale((**rhs).clone()))
            } else if constant(rhs).is_some() {
                Some(unscale((**lhs).clone()))
            } else {
                None
            }
        }
        Expr::Const(_) => Some(Expr::Const(0)),
        _ => None,
    }
}

fn unscale(expr: Expr) -> Expr {
    // A 32-bit index zero-extended and scaled in one step: shifted up to
    // the top of the register and back down short of where it started.
    if let Expr::Bin {
        op: BinOp::Shr,
        lhs,
        rhs,
    } = &expr
        && let Expr::Bin {
            op: BinOp::Shl,
            lhs: index,
            rhs: up,
        } = lhs.as_ref()
        && let (Some(up), Some(down)) = (constant(up), constant(rhs))
        && up < 64
        && (1..=3).contains(&up.wrapping_sub(down))
    {
        return Expr::bin(BinOp::And, (**index).clone(), Expr::Const(u64::MAX >> up));
    }
    match expr {
        Expr::Bin {
            op: BinOp::Mul,
            lhs,
            rhs,
        } if matches!(rhs.as_ref(), Expr::Const(4 | 8)) => *lhs,
        Expr::Bin {
            op: BinOp::Shl,
            lhs,
            rhs,
        } => match rhs.as_ref() {
            Expr::Const(scale) if *scale > 0 => *lhs,
            _ => Expr::Bin {
                op: BinOp::Shl,
                lhs,
                rhs,
            },
        },
        other => other,
    }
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

    /// The values passing a check are exactly `0..count`, each mapped back to its switch
    /// value modulo the check's width.
    #[kani::proof]
    fn case_values_name_the_checked_value() {
        let bits: u32 = kani::any();
        kani::assume((1..=64).contains(&bits));
        let limit: u64 = kani::any();
        let offset: u64 = kani::any();
        let value: u64 = kani::any();
        kani::assume(value & mask(bits) == value);
        let subtract: bool = kani::any();
        let inclusive: bool = kani::any();
        let cond = if inclusive {
            vlk_ir::ir::Cond::Hi
        } else {
            vlk_ir::ir::Cond::Cs
        };
        let offset = if subtract {
            offset.wrapping_neg()
        } else {
            offset
        };
        let checked = value.wrapping_add(offset) & mask(bits);
        let minimum = lowest_case(offset, bits);
        let Some(count) = case_count(inclusive, limit & mask(bits)) else {
            assert!(
                limit & mask(bits) > i64::MAX as u64
                    || (inclusive && limit & mask(bits) == i64::MAX as u64)
            );
            return;
        };
        let passes = !vlk_ir::ir::semantics::holds(cond, checked, limit, bits);
        assert_eq!(passes, (checked as i64) < count && checked < 1 << 63);
        if passes {
            assert_eq!(case_value(minimum, checked as i64, bits) as u64, value);
            kani::cover!(
                bits == 32 && offset > 0xffff_0000,
                "a 32-bit negative constant"
            );
            kani::cover!(!inclusive && count > 0, "an exclusive check");
        }
        let position: u64 = kani::any();
        if (position as i64) < count && position < 1 << 63 {
            assert!(!vlk_ir::ir::semantics::holds(cond, position, limit, bits));
        }
    }

    /// A table of 4-byte addresses read through a 32-bit address `(c + 4p)
    /// mod 2^32`: the entry is read exactly where that address puts it when
    /// all four bytes fit below 2^32, and not read otherwise.
    #[kani::proof]
    fn absolute32_entries_follow_32_bit_addresses() {
        let constant: u64 = kani::any();
        let position: u64 = kani::any();
        kani::assume(position < 4096);
        let address = (u128::from(constant & 0xffff_ffff) + u128::from(position) * 4) as u64;
        let wrapped = constant.wrapping_add(position * 4) & 0xffff_ffff;
        match entry_address32(constant & 0xffff_ffff, position) {
            Some(at) => {
                assert_eq!(at, wrapped);
                assert!(at + 3 <= u64::from(u32::MAX));
            }
            None => assert!(address + 3 > u64::from(u32::MAX)),
        }
        kani::cover!(
            constant > u64::from(u32::MAX)
                && entry_address32(constant & 0xffff_ffff, position).is_some(),
            "a sign-extended table address"
        );
    }

    #[kani::proof]
    fn table_entries_stay_in_the_address_space() {
        let table: u64 = kani::any();
        let position: u64 = kani::any();
        let entry_bytes: u64 = kani::any();
        let exact = u128::from(table) + u128::from(position) * u128::from(entry_bytes);
        match entry_address(table, position, entry_bytes) {
            Some(at) => assert_eq!(u128::from(at), exact),
            None => {
                assert!(exact > u128::from(u64::MAX));
            }
        }
        let entry: u16 = kani::any();
        let scale: i64 = kani::any();
        match unsigned_offset(entry, scale) {
            Some(offset) => {
                assert!((0..64).contains(&scale));
                assert_eq!(offset as u64, (u64::from(entry)).wrapping_shl(scale as u32));
                kani::cover!(scale > 48 && entry > 1, "high bits leave the value");
            }
            None => {
                assert!(!(0..64).contains(&scale));
            }
        }
    }
}
