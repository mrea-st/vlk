use rustc_hash::FxHashSet;
use vlk_arch::arch::RegisterIndex;
use vlk_types::types::Registers;

use crate::ir::{BinOp, Call, Expr, Select, Stmt, StmtKind};

/// The ordered terms of a sum, splitting subtraction only of constants, each with whether
/// it is subtracted.
pub fn sum_terms<'e>(expr: &'e Expr, negative: bool, out: &mut Vec<(&'e Expr, bool)>) {
    address_terms(expr, negative, 8, out);
}

/// [`sum_terms`] of an address of `pointer` bytes. Addresses of 32 bits add up modulo
/// 2^32, so a wrap to 32 bits inside one changes nothing.
pub fn address_terms<'e>(
    expr: &'e Expr,
    negative: bool,
    pointer: u8,
    out: &mut Vec<(&'e Expr, bool)>,
) {
    match unmasked(expr, u32::from(pointer) * 8) {
        Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
            ..
        } => {
            address_terms(lhs, negative, pointer, out);
            address_terms(rhs, negative, pointer, out);
        }
        Expr::Bin {
            op: BinOp::Sub,
            lhs,
            rhs,
            ..
        } if matches!(rhs.as_ref(), Expr::Const(..)) => {
            address_terms(lhs, negative, pointer, out);
            address_terms(rhs, !negative, pointer, out);
        }
        other => out.push((other, negative)),
    }
}

/// `index * scale`, also as a shift, as its index and scale; anything else is itself once.
pub fn scaled(term: &Expr) -> (&Expr, u64) {
    let Expr::Bin { op, lhs, rhs, .. } = term else {
        return (term, 1);
    };
    match (op, lhs.as_ref(), rhs.as_ref()) {
        (BinOp::Shl, index, Expr::Const(shift, _)) if *shift < 64 => (index, 1 << shift),
        (BinOp::Mul, Expr::Const(scale, _), index) | (BinOp::Mul, index, Expr::Const(scale, _)) => {
            (index, *scale)
        }
        _ => (term, 1),
    }
}

#[inline]
pub fn children(expr: &Expr) -> impl IntoIterator<Item = &Expr> {
    // `expr` itself stands in the places not used.
    let (operands, count, args): ([&Expr; 4], usize, &[Expr]) = match expr {
        Expr::Bin { lhs, rhs, .. } => ([lhs, rhs, expr, expr], 2, &[]),
        Expr::Select(select) => {
            let Select {
                lhs,
                rhs,
                then,
                els,
                ..
            } = &**select;
            ([lhs, rhs, then, els], 4, &[])
        }
        Expr::Load { addr: value, .. } | Expr::SignExtend { value, .. } => {
            ([value, expr, expr, expr], 1, &[])
        }
        Expr::Apply { args, .. } => ([expr, expr, expr, expr], 0, args),
        Expr::Reg { .. } | Expr::Const(..) => ([expr, expr, expr, expr], 0, &[]),
    };
    operands.into_iter().take(count).chain(args)
}

/// Calls `see` with each of the [`children`] of `expr`, without a list of them: for a walk
/// that visits every one.
#[inline]
pub fn for_each_child<'a>(expr: &'a Expr, mut see: impl FnMut(&'a Expr)) {
    match expr {
        Expr::Bin { lhs, rhs, .. } => {
            see(lhs);
            see(rhs);
        }
        Expr::Load { addr: value, .. } | Expr::SignExtend { value, .. } => see(value),
        Expr::Select(_) | Expr::Apply { .. } => children(expr).into_iter().for_each(see),
        Expr::Reg { .. } | Expr::Const(..) => {}
    }
}

/// Whether `expr` nests more than `levels` operations and operands in one another.
pub fn deeper_than(expr: &Expr, levels: usize) -> bool {
    levels == 0
        || children(expr)
            .into_iter()
            .any(|child| deeper_than(child, levels - 1))
}

/// Whether `expr` has more than `nodes` nodes.
pub fn larger_than(expr: &Expr, nodes: usize) -> bool {
    fn left(expr: &Expr, nodes: usize) -> Option<usize> {
        children(expr)
            .into_iter()
            .try_fold(nodes.checked_sub(1)?, |nodes, child| left(child, nodes))
    }
    left(expr, nodes).is_none()
}

/// The address and the width in bytes of each load in `expr`, a load before
/// those in its own address.
pub fn loads(expr: &Expr) -> Vec<(&Expr, u8)> {
    let mut found = Vec::new();
    collect_loads(expr, &mut found);
    found
}

fn collect_loads<'a>(expr: &'a Expr, found: &mut Vec<(&'a Expr, u8)>) {
    if let Expr::Load { addr, width, .. } = expr {
        found.push((addr, *width));
    }
    for_each_child(expr, |child| collect_loads(child, found));
}

/// The [`loads`] of what `stmt` evaluates; where it stores is none.
pub fn statement_loads(stmt: &Stmt) -> Vec<(&Expr, u8)> {
    let mut found = Vec::new();
    let operands = stmt.operands().into_iter();
    operands.for_each(|operand| collect_loads(operand, &mut found));
    found
}

/// `expr` without the masks around it that keep its low 32 bits.
pub fn low_word(expr: &Expr) -> &Expr {
    unmasked(expr, 32)
}

/// The value `expr` is, or is cut from by masks to the width of a register.
pub fn untruncated(expr: &Expr) -> &Expr {
    match expr {
        Expr::Bin {
            op: super::BinOp::And,
            lhs,
            rhs,
            ..
        } if matches!(
            rhs.as_ref(),
            Expr::Const(0xff | 0xffff | 0xffff_ffff | u64::MAX, _)
        ) =>
        {
            untruncated(lhs)
        }
        _ => expr,
    }
}

/// `expr` without the masks around it that keep its low `bits`.
pub fn unmasked(expr: &Expr, bits: u32) -> &Expr {
    let kept = super::semantics::mask(bits);
    match expr {
        Expr::Bin {
            op: super::BinOp::And,
            lhs,
            rhs,
            ..
        } if rhs.known_bits().is_some_and(|mask| mask & kept == kept) => unmasked(lhs, bits),
        _ => expr,
    }
}

/// The low and high word of `low | high << 32`, whichever stands first.
pub fn halves(expr: &Expr) -> Option<(&Expr, &Expr)> {
    let Expr::Bin {
        op: super::BinOp::Or,
        lhs,
        rhs,
        ..
    } = expr
    else {
        return None;
    };
    fn high(expr: &Expr) -> Option<&Expr> {
        match expr {
            Expr::Bin {
                op: super::BinOp::Shl,
                lhs,
                rhs,
                ..
            } if matches!(rhs.as_ref(), Expr::Const(32, _)) => Some(lhs),
            _ => None,
        }
    }
    match (high(rhs), high(lhs)) {
        (Some(high), _) => Some((lhs, high)),
        (None, Some(high)) => Some((rhs, high)),
        _ => None,
    }
}

pub fn count_register(expr: &Expr, register: RegisterIndex) -> usize {
    match expr {
        Expr::Reg { index, .. } => usize::from(*index == register),
        _ => {
            let mut count = 0;
            for_each_child(expr, |child| count += count_register(child, register));
            count
        }
    }
}

/// Renames register indices without changing read widths or simplifying expressions.
pub fn rename_registers(
    expr: &mut Expr,
    renamed: &rustc_hash::FxHashMap<RegisterIndex, RegisterIndex>,
) {
    if let Expr::Reg { index, .. } = expr
        && let Some(joined) = renamed.get(index)
    {
        *index = *joined;
    }
    for child in crate::ir::visit::children_mut(expr) {
        rename_registers(child, renamed);
    }
}

pub fn children_mut(expr: &mut Expr) -> impl IntoIterator<Item = &mut Expr> {
    let (operands, args): ([Option<&mut Expr>; 4], &mut [Expr]) = match expr {
        Expr::Bin { lhs, rhs, .. } => ([Some(lhs), Some(rhs), None, None], &mut []),
        Expr::Select(select) => {
            let Select {
                lhs,
                rhs,
                then,
                els,
                ..
            } = &mut **select;
            ([Some(lhs), Some(rhs), Some(then), Some(els)], &mut [])
        }
        Expr::Load { addr: value, .. } | Expr::SignExtend { value, .. } => {
            ([Some(value), None, None, None], &mut [])
        }
        Expr::Apply { args, .. } => ([None, None, None, None], args),
        Expr::Reg { .. } | Expr::Const(..) => ([None, None, None, None], &mut []),
    };
    operands.into_iter().flatten().chain(args)
}

pub fn collect_reads(expr: &Expr, out: &mut rustc_hash::FxHashSet<RegisterIndex>) {
    for_each_expr_read(expr, &mut |register| {
        out.insert(register);
    });
}

/// Calls `read` with each register `expr` reads, once for each time it
/// names the register.
pub fn for_each_expr_read(expr: &Expr, read: &mut impl FnMut(RegisterIndex)) {
    match expr {
        Expr::Reg { index, .. } => read(*index),
        _ => for_each_child(expr, |child| for_each_expr_read(child, read)),
    }
}

/// Whether `expr` reads `register`.
pub fn reads_register(expr: &Expr, register: RegisterIndex) -> bool {
    count_register(expr, register) != 0
}

/// Whether `expr` reads a register that is `wanted`.
pub fn reads_any(expr: &Expr, wanted: impl Fn(RegisterIndex) -> bool) -> bool {
    let mut found = false;
    for_each_expr_read(expr, &mut |register| found |= wanted(register));
    found
}

/// The bits of `register` that `value` keeps, and what it puts into the others.
pub fn partial_write(value: &Expr, register: RegisterIndex) -> Option<(u64, &Expr)> {
    let Expr::Bin {
        op: BinOp::Or,
        lhs,
        rhs,
        ..
    } = value
    else {
        return None;
    };
    match lhs.as_ref() {
        Expr::Bin {
            op: BinOp::And,
            lhs: kept,
            rhs: mask,
            ..
        } if matches!(kept.as_ref(), Expr::Reg { index, .. } if *index == register) => {
            match mask.as_ref() {
                Expr::Const(mask, _) => Some((*mask, rhs)),
                _ => None,
            }
        }
        _ => None,
    }
}

pub fn replace_reads(stmt: &mut Stmt, values: &[(RegisterIndex, Expr)]) {
    for operand in stmt.operands_mut() {
        *operand = substitute_values(operand.clone(), values);
    }
}

/// The low `width` bits of `value`, as a register that holds it is read.
fn read_at(value: &Expr, width: u8) -> Expr {
    match value {
        Expr::Reg { index, width: held } => Expr::reg(*index, width.min(*held)),
        _ => value.clone().low(width),
    }
}

#[must_use]
pub fn substitute_values(expr: Expr, values: &[(RegisterIndex, Expr)]) -> Expr {
    match expr {
        Expr::Reg { index, width } => match values.iter().find(|(reg, _)| *reg == index) {
            Some((_, value)) => read_at(value, width),
            None => Expr::Reg { index, width },
        },
        known @ Expr::Const(..) => known,
        Expr::Bin {
            op,
            width,
            lhs,
            rhs,
        } => Expr::op(
            op,
            width,
            substitute_values(*lhs, values),
            substitute_values(*rhs, values),
        ),
        Expr::Load {
            addr,
            width,
            signed,
        } => Expr::Load {
            addr: Box::new(substitute_values(*addr, values)),
            width,
            signed,
        },
        Expr::SignExtend { value, width } => Expr::SignExtend {
            value: Box::new(substitute_values(*value, values)),
            width,
        },
        Expr::Select(select) => {
            let Select {
                cond,
                width,
                lhs,
                rhs,
                then,
                els,
            } = *select;
            Expr::select(
                cond,
                width,
                substitute_values(lhs, values),
                substitute_values(rhs, values),
                substitute_values(then, values),
                substitute_values(els, values),
            )
        }
        Expr::Apply { op, args } => Expr::Apply {
            op,
            args: args
                .into_iter()
                .map(|arg| substitute_values(arg, values))
                .collect(),
        },
    }
}

#[must_use]
pub fn statement_reads(stmt: &Stmt) -> FxHashSet<RegisterIndex> {
    let mut reads = FxHashSet::default();
    collect_statement_reads(stmt, &mut reads);
    reads
}

/// The registers `stmt` sets to values of its own, with the bits it sets.
pub fn statement_destinations(stmt: &Stmt) -> impl Iterator<Item = super::RegRef> {
    let (outputs, dest): (&[super::RegRef], _) = match &stmt.kind {
        StmtKind::Machine { outputs, .. } => (outputs, None),
        StmtKind::Assign { dest, .. } => (&[], Some(*dest)),
        _ => (&[], None),
    };
    outputs
        .iter()
        .copied()
        .chain(dest)
        .chain(stmt.call_outputs().iter().map(|output| output.dest))
}

pub fn statement_destinations_mut(stmt: &mut Stmt) -> Vec<&mut super::RegRef> {
    match &mut stmt.kind {
        StmtKind::Machine { outputs, .. } => outputs.iter_mut().collect(),
        StmtKind::Assign { dest, .. } => vec![dest],
        StmtKind::Call(call) => call
            .outputs
            .iter_mut()
            .map(|output| &mut output.dest)
            .collect(),
        _ => Vec::new(),
    }
}

/// The registers a statement writes.
#[derive(Clone, Debug, Default)]
pub struct Writes {
    pub machine: Registers,
    /// The only other one, where there is no more than one.
    other: Option<RegisterIndex>,
    /// The others where there are more, ascending and each once.
    others: Vec<RegisterIndex>,
}

impl Writes {
    pub fn contains(&self, register: &RegisterIndex) -> bool {
        self.machine.contains(*register) || self.others().any(|other| other == *register)
    }

    /// Those that are no registers of the machine, ascending and each once.
    pub fn others(&self) -> impl Iterator<Item = RegisterIndex> {
        self.other.into_iter().chain(self.others.iter().copied())
    }

    /// Those of the machine that are in `machine`, and the others, ascending and each once.
    pub fn among(&self, machine: Registers) -> impl Iterator<Item = RegisterIndex> {
        self.machine
            .intersection(machine)
            .iter()
            .chain(self.others())
    }

    /// All of them, ascending and each once.
    pub fn iter(&self) -> impl Iterator<Item = RegisterIndex> {
        self.machine.iter().chain(self.others())
    }
}

impl IntoIterator for Writes {
    type Item = RegisterIndex;
    type IntoIter = std::iter::Chain<
        std::iter::Chain<
            <Registers as IntoIterator>::IntoIter,
            std::option::IntoIter<RegisterIndex>,
        >,
        std::vec::IntoIter<RegisterIndex>,
    >;

    fn into_iter(self) -> Self::IntoIter {
        self.machine.iter().chain(self.other).chain(self.others)
    }
}

/// The registers `stmt` writes.
pub fn statement_writes(stmt: &Stmt) -> Writes {
    let mut writes = Writes::default();
    if let StmtKind::Call(call) = &stmt.kind {
        writes.machine = unnamed_clobbers(call);
    }
    for_each_named_write(stmt, |register| {
        if register < Registers::LIMIT {
            writes.machine.insert(register);
        } else if writes.others.is_empty() && writes.other.is_none_or(|other| other == register) {
            writes.other = Some(register);
        } else {
            writes.others.extend(writes.other.take());
            writes.others.push(register);
        }
    });
    writes.others.sort_unstable();
    writes.others.dedup();
    writes
}

/// The registers `call` leaves changed and names no output for.
fn unnamed_clobbers(call: &Call) -> Registers {
    let mut clobbered = call.clobbered();
    for output in &call.outputs {
        clobbered.remove(output.register);
    }
    clobbered
}

/// Calls `write` with each register `stmt` writes; one it writes in two
/// ways comes twice.
pub fn for_each_write(stmt: &Stmt, mut write: impl FnMut(RegisterIndex)) {
    for_each_named_write(stmt, &mut write);
    if let StmtKind::Call(call) = &stmt.kind {
        unnamed_clobbers(call).iter().for_each(write);
    }
}

/// [`for_each_write`] without what a call leaves changed and names no output for.
pub fn for_each_named_write(stmt: &Stmt, mut write: impl FnMut(RegisterIndex)) {
    match &stmt.kind {
        StmtKind::Machine { outputs, .. } => outputs.iter().for_each(|dest| write(dest.index)),
        StmtKind::Assign { dest, .. } => write(dest.index),
        StmtKind::Call(call) => {
            for output in &call.outputs {
                write(output.dest.index);
            }
        }
        // An unmodeled instruction may leave changed the registers it names,
        // or any machine register when they are not known.
        StmtKind::Unsupported { writes: named, .. } => match named {
            Some(named) => named.iter().copied().for_each(write),
            None => vlk_arch::arch::machine_registers().for_each(write),
        },
        _ => {}
    }
}

/// Whether `stmt` writes `register`: what [`statement_writes`] holds, asked
/// of one register without building the set.
pub fn statement_writes_register(stmt: &Stmt, register: RegisterIndex) -> bool {
    match &stmt.kind {
        StmtKind::Machine { outputs, .. } => outputs.iter().any(|dest| dest.index == register),
        StmtKind::Assign { dest, .. } => dest.index == register,
        StmtKind::Call(call) => {
            let Call {
                outputs,
                convention,
                clobbers,
                ..
            } = &**call;
            outputs.iter().any(|output| output.dest.index == register)
                || (!outputs.iter().any(|output| output.register == register)
                    && convention.clobbers_register(*clobbers, register))
        }
        StmtKind::Unsupported { writes: named, .. } => match named {
            Some(named) => named.contains(&register),
            None => vlk_arch::arch::machine_registers().contains(&register),
        },
        _ => false,
    }
}

/// Whether the unmodelled instruction of `stmt` may use what `register` holds: it may, unless
/// it says what it uses. None for any other statement.
pub fn unsupported_reads(stmt: &Stmt, register: RegisterIndex) -> Option<bool> {
    let StmtKind::Unsupported { reads, .. } = &stmt.kind else {
        return None;
    };
    Some(reads.as_ref().is_none_or(|reads| reads.contains(&register)))
}

/// The registers some statement of `stmts` writes or reads.
pub fn statements_registers<'a>(
    stmts: impl IntoIterator<Item = &'a Stmt>,
) -> FxHashSet<RegisterIndex> {
    let mut registers = FxHashSet::default();
    for stmt in stmts {
        for_each_write(stmt, |register| {
            registers.insert(register);
        });
        collect_statement_reads(stmt, &mut registers);
    }
    registers
}

pub fn statement_registers(stmt: &Stmt) -> (Writes, FxHashSet<RegisterIndex>) {
    let writes = statement_writes(stmt);
    let mut reads = FxHashSet::default();
    collect_statement_reads(stmt, &mut reads);
    (writes, reads)
}

/// The x86-64 slots past the ymm registers (the upper zmm bits, zmm16 to
/// zmm31 and the mask registers) that `stmts` name, leaving out what calls
/// and unmodeled instructions may change.
pub fn named_wide_x86_registers<'a>(
    stmts: impl Iterator<Item = &'a Stmt>,
) -> std::collections::BTreeSet<RegisterIndex> {
    let wide = vlk_arch::arch::x86::ZMM_UPPER..vlk_arch::arch::x86::ST0;
    let mut named = std::collections::BTreeSet::new();
    for stmt in stmts {
        if !matches!(
            &stmt.kind,
            StmtKind::Call(_) | StmtKind::Unsupported { writes: None, .. }
        ) {
            for_each_write(stmt, |register| {
                if wide.contains(&register) {
                    named.insert(register);
                }
            });
        }
        for_each_read(stmt, |register| {
            if wide.contains(&register) {
                named.insert(register);
            }
        });
    }
    named
}

pub fn collect_statement_reads(stmt: &Stmt, reads: &mut rustc_hash::FxHashSet<RegisterIndex>) {
    for_each_operand_read(stmt, &mut |register| {
        reads.insert(register);
    });
    if let StmtKind::Call(_) = &stmt.kind {
        reads.extend(stmt.unnamed_call_reads());
        reads.extend(
            stmt.preserved_output_sources()
                .map(|(_, register)| register),
        );
    }
}

/// Calls `read` with each register [`collect_statement_reads`] gathers for
/// `stmt`; one the statement reads in more than one way comes more than once.
pub fn for_each_read(stmt: &Stmt, mut read: impl FnMut(RegisterIndex)) {
    for_each_operand_read(stmt, &mut read);
    if let StmtKind::Call(_) = &stmt.kind {
        for register in stmt.unnamed_call_reads() {
            read(register);
        }
        for (_, register) in stmt.preserved_output_sources() {
            read(register);
        }
    }
}

/// Whether `stmt` reads `register`: what [`statement_reads`] holds, asked of
/// one register without building the set.
pub fn statement_reads_register(stmt: &Stmt, register: RegisterIndex) -> bool {
    let mut found = false;
    for_each_read(stmt, |read| found |= read == register);
    found
}

/// The registers the expressions of `stmt` read, without what a call reads
/// unnamed.
fn for_each_operand_read(stmt: &Stmt, read: &mut impl FnMut(RegisterIndex)) {
    let operands = stmt.operands().into_iter();
    operands.for_each(|operand| for_each_expr_read(operand, read));
}

/// The temporaries no statement and no annotation of the function names,
/// nor any with a fixed role, in ascending order.
pub fn unused_temporaries(ir: &super::FunctionIr) -> Vec<RegisterIndex> {
    let mut used = FxHashSet::default();
    used.extend(super::FLAG_OPERANDS);
    used.extend(super::FLAG_CARRIED);
    used.extend([
        super::EXCHANGE,
        super::SWITCH_INDEX,
        super::EXCEPTION,
        super::SELECTOR,
    ]);
    used.extend(ir.declaration.params.iter().map(|param| param.index));
    used.extend(ir.types.signed_params.iter().copied());
    used.extend(ir.types.pointer_values.iter().copied());
    used.extend(ir.types.value_types.keys().copied());
    used.extend(ir.code.variable_registers.keys().copied());
    used.extend(ir.code.variable_registers.values().copied());
    used.extend(ir.types.accesses.iter().map(|access| access.register));
    used.extend(
        ir.types
            .structures
            .iter()
            .flat_map(|structure| structure.elements.iter().copied()),
    );
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        let (writes, reads) = statement_registers(stmt);
        used.extend(writes);
        used.extend(reads);
        used.extend(stmt.call_outputs().iter().map(|output| output.register));
    }
    (super::TEMP_BASE..super::VARIABLE_BASE)
        .filter(|register| !used.contains(register))
        .collect()
}

pub fn assignment(stmt: &Stmt) -> Option<(crate::ir::RegRef, &Expr)> {
    match &stmt.kind {
        StmtKind::Assign { dest, value, .. } => Some((*dest, value)),
        _ => None,
    }
}

pub fn reads_memory(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Load { .. }
            | Expr::Apply {
                op: crate::ir::Operation::String(_),
                ..
            }
    ) || children(expr).into_iter().any(reads_memory)
}

/// Whether a division in `expr` may fault: its divisor is not known to be other than zero,
/// or its quotient may not fit.
pub fn faults(expr: &Expr) -> bool {
    let divides = match expr {
        Expr::Bin {
            op: op @ (BinOp::DivS | BinOp::DivU | BinOp::ModS | BinOp::ModU),
            width,
            rhs,
            ..
        } => match rhs.as_ref() {
            Expr::Const(divisor, _) => {
                let mask = crate::ir::semantics::mask(u32::from(*width));
                divisor & mask == 0 || op.reads_sign() && divisor & mask == mask
            }
            _ => true,
        },
        Expr::Apply {
            op: crate::ir::Operation::WideDivide { .. },
            ..
        } => true,
        _ => false,
    };
    divides || children(expr).into_iter().any(faults)
}

/// The registers `expr` uses other than as the address of a load.
pub fn collect_used(expr: &Expr, out: &mut FxHashSet<RegisterIndex>) {
    match expr {
        Expr::Load { addr, .. } => match addr.as_ref() {
            Expr::Reg { .. } => {}
            Expr::Bin {
                op: BinOp::Add,
                lhs,
                rhs,
                ..
            } if matches!(lhs.as_ref(), Expr::Reg { .. })
                && matches!(rhs.as_ref(), Expr::Const(..)) => {}
            other => collect_used(other, out),
        },
        Expr::Reg { index, .. } => {
            out.insert(*index);
        }
        other => {
            for_each_child(other, |child| collect_used(child, out));
        }
    }
}

/// The part of `expr` its low `bits` come from: without a mask that keeps them,
/// and without the bits above that a partial register write keeps.
pub fn low_bits(expr: &Expr, bits: u32) -> &Expr {
    let above = |part: &Expr| {
        matches!(part, Expr::Bin { op: BinOp::And, rhs, .. }
            if rhs.known_bits()
                .is_some_and(|mask| mask & super::semantics::mask(bits) == 0))
    };
    match unmasked(expr, bits) {
        Expr::Bin {
            op: BinOp::Or,
            lhs,
            rhs,
            ..
        } if above(lhs) => low_bits(rhs, bits),
        low => low,
    }
}

#[cfg(test)]
mod tests;
