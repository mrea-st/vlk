use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::BTreeMap;
use vlk_arch::arch::RegisterIndex;

use crate::registers::RegisterMap;
use crate::types::signs::SignEvidence;
use crate::types::widths::Narrow;
use vlk_ir::ir::visit::{
    for_each_expr_read, low_word, scaled, statement_writes_register, sum_terms,
};
use vlk_ir::ir::{BinOp, Call, Expr, FunctionIr, Operation, Select, Stmt, StmtKind};
use vlk_types::types::{CType, Precision};

/// Keep layout inference untyped; choose byte pointers only for the final expressions.
#[derive(Clone, Copy)]
pub enum MixedAccess {
    Untyped,
    Bytes,
}

pub fn types(ir: &FunctionIr) -> BTreeMap<RegisterIndex, CType> {
    variable_types(
        ir,
        &crate::types::widths::registers_read_narrow(ir),
        ir.held_result(),
        MixedAccess::Untyped,
    )
}

/// A float when float operations compute or read it, a pointer when it addresses
/// memory and is only offset, and otherwise an integer as wide as its reads.
pub fn variable_types(
    ir: &FunctionIr,
    narrow: &FxHashSet<RegisterIndex>,
    float_return: Option<Precision>,
    mixed: MixedAccess,
) -> BTreeMap<RegisterIndex, CType> {
    types_of(ir, narrow, float_return, mixed, vlk_ir::ir::is_temp)
}

/// The types of those of `registers`, which hold what they held on entry, that the code uses
/// as pointers or reads no more than 32 bits of.
pub fn entry_types(
    ir: &FunctionIr,
    narrow: &FxHashSet<RegisterIndex>,
    registers: &[RegisterIndex],
) -> BTreeMap<RegisterIndex, CType> {
    if registers.is_empty() {
        return BTreeMap::new();
    }
    let mut types = types_of(ir, narrow, None, MixedAccess::Bytes, |index| {
        registers.contains(&index)
    });
    types.retain(|_, ty| ty.integer().is_none_or(|(bits, _)| bits <= 32));
    types
}

pub(crate) fn types_of(
    ir: &FunctionIr,
    narrow: &FxHashSet<RegisterIndex>,
    float_return: Option<Precision>,
    mixed: MixedAccess,
    typed: impl Fn(RegisterIndex) -> bool,
) -> BTreeMap<RegisterIndex, CType> {
    // Reads of 32 bits are reads of a whole pointer where pointers have no more.
    let whole_word = vlk_arch::arch::pointer_bytes(ir.isa) == 4;
    let mut uses = Uses {
        indexes: whole_word,
        ..Uses::default()
    };
    for param in &ir.declaration.params {
        if let Some(precision) = param.ty.precision() {
            uses.float(param.index, precision);
        }
    }
    let mut pointer_copies = Vec::new();
    let mut integer_copies = FxHashSet::default();
    let literal_offsets = literal_offsets(ir);
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        match &stmt.kind {
            StmtKind::Assign {
                dest,
                value:
                    Expr::Bin {
                        op: BinOp::Add | BinOp::Sub | BinOp::Mul,
                        ..
                    },
                ..
            } if dest.width >= 32 => {
                uses.of(dest.index).wrapping = true;
            }
            StmtKind::Ret { value, .. }
                if ir
                    .declaration
                    .ret_type
                    .integer()
                    .is_some_and(|(_, signed)| signed) =>
            {
                if let Some(index) = copied(value) {
                    uses.of(index).signed = true;
                }
            }
            StmtKind::Call(call) if let Some(args) = &call.args => {
                for argument in args {
                    if let Some(index) = copied(argument) {
                        uses.of(index).signed = true;
                    }
                }
            }
            _ => {}
        }
        match stmt {
            Stmt {
                kind:
                    StmtKind::Assign {
                        dest,
                        value: Expr::Reg { width: 64, .. },
                        ..
                    },
                ..
            } if dest.width == 64 => {}
            Stmt {
                kind: StmtKind::Store { value, .. },
                ..
            } => integer_reads(value, &mut integer_copies),
            Stmt {
                kind:
                    StmtKind::Machine {
                        instruction,
                        inputs,
                        ..
                    },
                ..
            } if matches!(instruction.access(), vlk_ir::ir::MachineAccess::Known(_)) => {
                for value in inputs.iter().skip(1) {
                    integer_reads(value, &mut integer_copies);
                }
            }
            Stmt {
                kind: StmtKind::Ret { .. },
                ..
            } if ir.declaration.ret_type.is_pointer() => {}
            Stmt {
                kind:
                    StmtKind::Ret {
                        value: Expr::Reg { width: 64, .. },
                        ..
                    },
                ..
            } if ir
                .declaration
                .ret_type
                .integer()
                .is_some_and(|(bits, _)| bits == 64) => {}
            other => {
                for value in other.operands() {
                    integer_reads(value, &mut integer_copies);
                }
            }
        }
        match &stmt.kind {
            StmtKind::Assign { dest, value, .. } => {
                uses.of(dest.index).seen = true;
                for_each_expr_read(value, &mut |source| {
                    uses.dependencies.push((dest.index, source));
                });
                if dest.width == 64
                    && let Expr::Reg { index, width: 64 } = value
                {
                    pointer_copies.push((dest.index, *index));
                }
                if let Expr::Load { addr, .. } = value
                    && let Some(base) = base(addr)
                {
                    uses.loaded.push((dest.index, base));
                }
                let from = base(value).unwrap_or(RegisterIndex::MAX);
                uses.of(dest.index).derived.push(from);
                if let Expr::Apply { op, .. } = vlk_ir::ir::visit::low_word(value)
                    && let Some(precision) = op.result_precision()
                {
                    uses.float(dest.index, precision);
                }
                if let Some(source) = copied(value) {
                    uses.copies.push((dest.index, source));
                }
                if let Some(Select { then, els, .. }) = value.as_select() {
                    for branch in [then, els] {
                        if let Some(source) = copied(branch) {
                            uses.copies.push((dest.index, source));
                        }
                    }
                }
                if let Expr::Apply { op, .. } = value
                    && op.result_precision().is_none()
                    && op.argument_precision().is_none()
                {
                    uses.of(dest.index).bits = true;
                }
            }
            StmtKind::Store { addr, width, .. } => uses.address(addr, *width),
            StmtKind::Ret { value, .. } => {
                if let (Some(precision), Some(source)) = (float_return, copied(value)) {
                    uses.float(source, precision);
                }
            }
            // `va_arg` gives a value of the C type it names, not raw bits.
            StmtKind::Machine {
                instruction: vlk_ir::ir::MachineInstruction::VaArg(arg),
                outputs,
                ..
            } => {
                for output in outputs {
                    uses.of(output.index).seen = true;
                    if arg.float {
                        uses.float(output.index, Precision::Double);
                    } else {
                        uses.of(output.index).named = Some(arg.signed);
                    }
                }
            }
            StmtKind::Machine {
                instruction: vlk_ir::ir::MachineInstruction::Allocate,
                outputs,
                ..
            } => uses.of(outputs[0].index).seen = true,
            StmtKind::Machine { outputs, .. } => {
                if let Some((addr, accessed)) = stmt.machine_memory() {
                    uses.address(addr, accessed.element);
                }
                for output in outputs {
                    uses.of(output.index).seen = true;
                    uses.of(output.index).bits = true;
                    uses.of(output.index).arithmetic = true;
                    uses.of(output.index).float = Some(None);
                }
            }
            StmtKind::Call(call) => {
                for output in stmt.call_outputs() {
                    uses.of(output.dest.index).seen = true;
                }
                let callee = (call.target.filter(|_| call.through.is_none()))
                    .and_then(|target| ir.callee(target)?.float_bits.as_ref());
                let floats = callee.map_or(&[][..], |floats| &floats.arguments);
                for (argument, precision) in call.args.iter().flatten().zip(floats) {
                    if let (Some(source), Some(precision)) = (copied(argument), precision) {
                        uses.float(source, precision.held(ir.isa, ir.float_abi));
                    }
                }
            }
            _ => {}
        }
        for value in stmt.operands() {
            uses.walk(value, false);
        }
    }
    let dependencies = std::mem::take(&mut uses.dependencies);
    uses.spread(dependencies.iter().rev(), |used| &mut used.address_value);
    uses.spread_floats();
    uses.preserve_upper_bits();
    // Small literal offsets remain integers: pointer arithmetic requires
    // an actual object even when adding the image base would reach one.
    for index in &literal_offsets {
        let used = uses.of(*index);
        if !used.addresses.is_empty() {
            used.arithmetic = true;
            used.bits = true;
        }
    }
    uses.spread_accesses(&pointer_copies, &integer_copies);
    // What a float variable is loaded from holds floats.
    for (dest, base) in std::mem::take(&mut uses.loaded) {
        if let Some(Some(precision)) = uses.of(dest).float {
            uses.of(base).float_element = Some(precision);
        }
    }
    let signs = SignEvidence::of_variables(ir);
    for &index in &signs.signed {
        uses.of(index).signed = true;
    }
    for (&index, ty) in &ir.types.value_types {
        if ty.integer().is_some_and(|(_, signed)| signed) {
            uses.of(index).signed = true;
        }
    }
    let copies = std::mem::take(&mut uses.copies);
    uses.spread(copies.iter().rev(), |used| &mut used.signed);
    let named = named_signs(
        ir,
        (uses.registers.iter())
            .filter_map(|(index, used)| Some((index, used.named?)))
            .collect(),
    );
    let partial = |index: RegisterIndex| !whole_word && narrow.contains(&index);
    let mut types = BTreeMap::new();
    let mut ints = FxHashSet::default();
    for (index, used) in uses.registers.iter() {
        if !used.seen || !typed(index) {
            continue;
        }
        let ty = if let Some(Some(precision)) = used.float {
            CType::Named(precision.name().to_owned())
        } else if !used.addresses.is_empty() && !used.arithmetic && !partial(index) {
            match ir
                .types
                .structures
                .iter()
                .find(|structure| structure.elements.contains(&index))
            {
                Some(structure) => {
                    CType::pointer_to(CType::Named(format!("struct {}", structure.name)))
                }
                None => match ir.types.value_types.get(&index) {
                    Some(given)
                        if given.pointee_struct().is_some()
                            || points_to_reads(
                                given,
                                &used.addresses,
                                used.float_element,
                                vlk_arch::arch::pointer_bytes(ir.isa),
                            ) =>
                    {
                        given.clone()
                    }
                    _ => CType::Pointer(Box::new(element(ir, index, used, mixed))),
                },
            }
        } else if ir.types.pointer_values.contains(&index) && !used.arithmetic && !partial(index) {
            match ir.types.value_types.get(&index) {
                Some(given)
                    if given.is_pointer()
                        && (given.pointee_struct().is_some()
                            || !(used.derived)
                                .contains(&vlk_arch::arch::stack_pointer(ir.isa))) =>
                {
                    given.clone()
                }
                _ => CType::pointer_to(CType::Void),
            }
        } else {
            ints.insert(index);
            continue;
        };
        let ty = if ty.is_pointer() && !ir.types.definitions.is_empty() {
            derived_structure(ir, index).unwrap_or(ty)
        } else {
            ty
        };
        types.insert(index, ty);
    }
    for (index, ty) in compared_pointers(ir, &ints, &types) {
        ints.remove(&index);
        types.insert(index, ty);
    }
    let whole = |index: RegisterIndex| {
        let used = uses.registers.get(index);
        used.is_some_and(|used| !used.arithmetic && !used.wrapping)
            && !partial(index)
            && ints.contains(&index)
    };
    for index in given_addresses(ir, whole) {
        ints.remove(&index);
        types.insert(index, CType::pointer_to(CType::Void));
    }
    let pointers: FxHashSet<RegisterIndex> = types
        .iter()
        .filter(|(_, ty)| ty.is_pointer())
        .map(|(index, _)| *index)
        .chain(
            ir.declaration
                .params
                .iter()
                .filter(|param| param.ty.is_pointer())
                .map(|param| param.index),
        )
        .chain([vlk_arch::arch::stack_pointer(ir.isa)])
        .collect();
    let narrowed = crate::types::widths::narrow_variables(ir, &ints, narrow, &pointers);
    for index in ints {
        let used = uses.of(index);
        let wrapping_unsigned = used.wrapping && !used.signed && !used.address_value;
        let signed = !used.bits && signs.mostly_signed(index) && !wrapping_unsigned;
        let ty = match narrowed.get(&index) {
            // A byte or a half word no signed operation reads is taken for
            // one without a sign, as is one a reader extends with zeros.
            Some(Narrow::Read { bits, extended }) => CType::Int {
                bytes: (bits / 8) as u8,
                signed: signed && ((!extended && *bits == 32) || signs.signed.contains(&index)),
            },
            Some(Narrow::Held { bits, signed }) => CType::Int {
                bytes: (bits / 8) as u8,
                signed: *signed,
            },
            None => CType::Int { bytes: 8, signed },
        };
        let ty = match (ty, named.get(&index)) {
            (CType::Int { bytes, .. }, Some(&signed)) => CType::Int { bytes, signed },
            (ty, _) => ty,
        };
        let ty = match ir.types.value_types.get(&index) {
            Some(given) => compatible_type(
                ty,
                given,
                narrow.contains(&index),
                if used.arithmetic {
                    PointerUse::Arithmetic
                } else {
                    PointerUse::Access
                },
            ),
            None => ty,
        };
        types.insert(index, ty);
    }
    if !ir.types.members.is_empty() {
        for index in crate::types::scales::register_scales(ir).keys() {
            types.insert(*index, CType::I64);
        }
    }
    types
}

/// The signs of the integers `va_arg` reads, `named`, and of the variables
/// that are only ever copies of one.
fn named_signs(
    ir: &FunctionIr,
    mut named: FxHashMap<RegisterIndex, bool>,
) -> FxHashMap<RegisterIndex, bool> {
    if named.is_empty() {
        return named;
    }
    let mut sources: FxHashMap<RegisterIndex, Vec<Option<RegisterIndex>>> = FxHashMap::default();
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        let source = match &stmt.kind {
            StmtKind::Assign { value, .. } => copied(value),
            _ => None,
        };
        for register in vlk_ir::ir::visit::statement_writes(stmt) {
            sources.entry(register).or_default().push(source);
        }
    }
    loop {
        let signs: Vec<(RegisterIndex, bool)> = sources
            .iter()
            .filter(|(index, _)| !named.contains_key(index))
            .filter_map(|(index, sources)| {
                let mut signs = sources
                    .iter()
                    .map(|source| source.and_then(|source| named.get(&source).copied()));
                let first = signs.next()??;
                signs
                    .all(|sign| sign == Some(first))
                    .then_some((*index, first))
            })
            .collect();
        if signs.is_empty() {
            return named;
        }
        named.extend(signs);
    }
}

/// The integers set only to an address and read only to compare for
/// equality with pointers of one type, such as the end a loop's pointer
/// stops at, as pointers of that type.
fn compared_pointers(
    ir: &FunctionIr,
    ints: &FxHashSet<RegisterIndex>,
    types: &BTreeMap<RegisterIndex, CType>,
) -> Vec<(RegisterIndex, CType)> {
    #[derive(Default)]
    struct Found {
        reads: usize,
        compared: usize,
        ty: Option<Option<CType>>,
        addresses: bool,
        other_writes: bool,
    }
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let type_of = |index: RegisterIndex| {
        types
            .get(&index)
            .or_else(|| {
                ir.declaration
                    .params
                    .iter()
                    .find(|param| param.index == index)
                    .map(|param| &param.ty)
            })
            .filter(|ty| ty.is_pointer())
    };
    let address = |expr: &Expr| {
        let register = |expr: &Expr| matches!(expr, Expr::Reg { index, .. } if *index == sp || type_of(*index).is_some());
        match expr {
            Expr::Bin {
                op: BinOp::Add,
                lhs,
                rhs,
                ..
            } => register(lhs) || register(rhs),
            other => register(other),
        }
    };
    type Compare<'a> =
        dyn Fn(vlk_ir::ir::Cond, &Expr, &Expr, &mut FxHashMap<RegisterIndex, Found>) + 'a;
    let mut found: FxHashMap<RegisterIndex, Found> = FxHashMap::default();
    let compare = |cond: vlk_ir::ir::Cond,
                   lhs: &Expr,
                   rhs: &Expr,
                   found: &mut FxHashMap<RegisterIndex, Found>| {
        if !matches!(cond, vlk_ir::ir::Cond::Eq | vlk_ir::ir::Cond::Ne) {
            return;
        }
        for (this, other) in [(lhs, rhs), (rhs, lhs)] {
            if let (Expr::Reg { index, .. }, Expr::Reg { index: with, .. }) = (this, other)
                && ints.contains(index)
                && let Some(ty) = type_of(*with)
            {
                let entry = found.entry(*index).or_default();
                entry.compared += 1;
                entry.ty = match entry.ty.take() {
                    None => Some(Some(ty.clone())),
                    Some(Some(seen)) if seen == *ty => Some(Some(seen)),
                    Some(_) => Some(None),
                };
            }
        }
    };
    fn choices(expr: &Expr, found: &mut FxHashMap<RegisterIndex, Found>, compare: &Compare<'_>) {
        if let Some(Select { cond, lhs, rhs, .. }) = expr.as_select() {
            compare(*cond, lhs, rhs, found);
        }
        for child in vlk_ir::ir::visit::children(expr) {
            choices(child, found, compare);
        }
    }
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        if let StmtKind::Brif { cond, lhs, rhs, .. } = &stmt.kind {
            compare(*cond, lhs, rhs, &mut found);
        }
        for operand in stmt.operands() {
            choices(operand, &mut found, &compare);
        }
    }
    if found.is_empty() {
        return Vec::new();
    }
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        if let StmtKind::Assign { dest, value, .. } = &stmt.kind {
            if let Some(entry) = found.get_mut(&dest.index) {
                if address(value) {
                    entry.addresses = true;
                } else {
                    entry.other_writes = true;
                }
            }
        } else {
            for (index, entry) in &mut found {
                entry.other_writes |= statement_writes_register(stmt, *index);
            }
        }
        for operand in stmt.operands() {
            for_each_expr_read(operand, &mut |index| {
                if let Some(entry) = found.get_mut(&index) {
                    entry.reads += 1;
                }
            });
        }
    }
    found
        .into_iter()
        .filter_map(|(index, found)| match found {
            Found {
                reads,
                compared,
                ty: Some(Some(ty)),
                addresses: true,
                other_writes: false,
            } if ints.contains(&index) && reads == compared => Some((index, ty)),
            _ => None,
        })
        .collect()
}

fn derived_structure(ir: &FunctionIr, index: RegisterIndex) -> Option<CType> {
    let mut assignments = ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter(|stmt| vlk_ir::ir::visit::statement_writes_register(stmt, index));
    let Some(Stmt {
        kind: StmtKind::Assign { dest, value, .. },
        ..
    }) = assignments.next()
    else {
        return None;
    };
    let pointer = vlk_arch::arch::pointer_bytes(ir.isa);
    if dest.width < 8 * pointer || assignments.next().is_some() {
        return None;
    }
    let source = base(value)?;
    let param = ir
        .declaration
        .params
        .iter()
        .find(|param| param.index == source)?;
    let name = param.ty.pointee_struct()?;
    let definition = ir
        .types
        .definitions
        .iter()
        .find(|definition| definition.name.strip_prefix("struct ") == Some(name))?;
    if ir
        .types
        .definitions
        .iter()
        .filter(|other| other.name == definition.name)
        .count()
        != 1
        || !crate::types::layouts::usable(ir, definition, name)
    {
        return None;
    }
    let Expr::Bin {
        op: BinOp::Add,
        lhs,
        rhs,
        ..
    } = unwrapped(value, pointer)
    else {
        return None;
    };
    let offset = if whole_register(lhs, pointer) == Some(source) {
        rhs
    } else if whole_register(rhs, pointer) == Some(source) {
        lhs
    } else {
        return None;
    };
    is_multiple_of_size(offset, definition.size).then(|| param.ty.clone())
}

fn is_multiple_of_size(expr: &Expr, size: u64) -> bool {
    match expr {
        Expr::Const(offset, _) => (*offset as i64).unsigned_abs().is_multiple_of(size),
        Expr::Bin {
            op: BinOp::Add | BinOp::Sub,
            lhs,
            rhs,
            ..
        } => is_multiple_of_size(lhs, size) && is_multiple_of_size(rhs, size),
        _ => {
            let (_, scale) = scaled(expr);
            scale != 1 && scale.is_multiple_of(size)
        }
    }
}

/// Whether the code only adds to what `register` holds, or takes it whole.
pub(crate) fn only_offset(ir: &FunctionIr, register: RegisterIndex) -> bool {
    fn whole(expr: &Expr, register: RegisterIndex, bits: u8, as_value: bool) -> bool {
        match expr {
            Expr::Reg { index, width } => *index != register || (as_value && *width == bits),
            Expr::Bin {
                op: BinOp::Add | BinOp::Sub,
                lhs,
                rhs,
                ..
            } => whole(lhs, register, bits, true) && whole(rhs, register, bits, true),
            Expr::Load { addr, .. } => whole(addr, register, bits, true),
            other => vlk_ir::ir::visit::children(other)
                .into_iter()
                .all(|child| whole(child, register, bits, false)),
        }
    }
    let bits = vlk_arch::arch::pointer_bits(ir.isa);
    ir.code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .flat_map(Stmt::operands)
        .all(|operand| whole(operand, register, bits, true))
}

pub fn literal_offsets(ir: &FunctionIr) -> FxHashSet<RegisterIndex> {
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let pointer = vlk_arch::arch::pointer_bytes(ir.isa);
    let statements = || ir.code.blocks.iter().flat_map(|block| &block.stmts);
    let mut known: FxHashSet<RegisterIndex> = statements()
        .filter_map(|stmt| match &stmt.kind {
            StmtKind::Assign {
                dest,
                value: Expr::Const(value, _),
                ..
            } if (-0xfff..0x1000).contains(&(*value as i64)) => Some(dest.index),
            _ => None,
        })
        .collect();
    if known.is_empty()
        || statements()
            .any(|stmt| matches!(&stmt.kind, StmtKind::Assign { dest, .. } if dest.index == sp))
    {
        return known;
    }
    let frame =
        |addr: &Expr| vlk_ir::ir::frame::frame_slot(addr, 0, sp).is_some_and(|offset| offset < 0);
    let mut slots = FxHashSet::default();
    loop {
        let before = known.len() + slots.len();
        for stmt in statements() {
            match &stmt.kind {
                StmtKind::Store {
                    addr, value, width, ..
                } if *width == pointer
                    && frame(addr)
                    && whole_register(value, pointer)
                        .is_some_and(|index| known.contains(&index)) =>
                {
                    slots.insert(addr.clone());
                }
                StmtKind::Assign {
                    dest,
                    value: Expr::Load { addr, width, .. },
                    ..
                } if *width == pointer && slots.contains(addr.as_ref()) => {
                    known.insert(dest.index);
                }
                StmtKind::Assign {
                    dest,
                    value: Expr::Reg { index, .. },
                    ..
                } if known.contains(index) => {
                    known.insert(dest.index);
                }
                _ => {}
            }
        }
        if known.len() + slots.len() == before {
            return known;
        }
    }
}

/// A recovered structure's field that holds pointers gets a pointer type: one whose
/// loads the code reads through, passes for a pointer parameter or keeps in pointer
/// variables, and to which it stores only pointers. One holding pointers of several
/// types is `void *`.
pub fn pointer_fields(ir: &mut FunctionIr, types: &BTreeMap<RegisterIndex, CType>) {
    let held = field_pointers(ir, types);
    let pointer = vlk_arch::arch::pointer_bytes(ir.isa);
    for structure in &mut ir.types.structures {
        // A structure shared over several functions has the members they all show.
        if ir.types.shared_structures.contains(&structure.name) {
            continue;
        }
        let name = structure.name.clone();
        settle_pointer_fields(structure, pointer, |offset| {
            held.get(&(name.clone(), offset)).cloned().flatten()
        });
    }
}

/// Gives a variable whose every value is the whole value of a pointer field of a shared
/// structure, directly or through copies, or null, the type of those fields, unless
/// `types` already gives it a more specific pointer type; whether any variable took one. A register reused for
/// unrelated values is one variable for each web of them only once they are split, so
/// this types the variables of split code.
pub fn field_value_types(ir: &mut FunctionIr, types: &BTreeMap<RegisterIndex, CType>) -> bool {
    if ir.types.shared_structures.is_empty() {
        return false;
    }
    let mut held_values = {
        let field = field_of(ir, types);
        held_fields(ir, &|addr| {
            let (name, offset) = field(addr)?;
            let mut structures = ir.types.structures.iter();
            let shared = structures.find(|structure| structure.name == name)?;
            if !ir.types.shared_structures.contains(&name) {
                return None;
            }
            let (_, ty) = shared.fields.iter().find(|(at, _)| *at == offset)?;
            ty.is_pointer().then(|| ty.clone())
        })
    };
    held_values.retain(|(index, _)| {
        !types
            .get(index)
            .is_some_and(|ty| ty.is_pointer() && !vlk_prototypes::prototypes::void_pointer(ty))
    });
    let mut changed = false;
    for (index, ty) in held_values {
        if !ir.types.pointer_values.contains(&index) {
            ir.types.pointer_values.push(index);
        }
        changed |= ir.types.value_types.insert(index, ty.clone()) != Some(ty);
    }
    changed
}

/// What the code shows of the fields of recovered structures that may hold
/// pointers, by tag and offset: the pointer types they hold, or None for one used
/// some other way.
pub type FieldPointers = FxHashMap<(String, u64), Option<Vec<CType>>>;

/// What `ir` shows of the fields that may hold pointers, with `types` giving the
/// types of its registers.
pub fn field_pointers(ir: &FunctionIr, types: &BTreeMap<RegisterIndex, CType>) -> FieldPointers {
    let pointer = vlk_arch::arch::pointer_bytes(ir.isa);
    let type_of = type_of(ir, types);
    let field = field_of(ir, types);
    let mut held: FxHashMap<(String, u64), Option<Vec<CType>>> = FxHashMap::default();
    let loaded = loaded_fields(ir, &field);
    let field_value = |term: &Expr| match whole_register(term, pointer) {
        Some(index) => loaded.get(&index).cloned().flatten(),
        None => pointer_load(term, pointer).and_then(&field),
    };
    let mut note = |key: (String, u64), ty: Option<CType>| {
        let entry = held.entry(key).or_insert_with(|| Some(Vec::new()));
        match (entry.as_mut(), ty) {
            (Some(seen), Some(ty)) if ty.is_pointer() => seen.push(ty),
            _ => *entry = None,
        }
    };
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        for value in stmt.operands() {
            field_reads(value, &field_value, &mut note);
        }
        match &stmt.kind {
            StmtKind::Store {
                addr, value, width, ..
            } => {
                if let Some((key, ty)) = read_through(addr, *width, &field_value) {
                    note(key, Some(ty));
                }
                if let Some(key) = field(addr) {
                    if *width != pointer {
                        note(key, None);
                    } else if let Some(index) = whole_register(value, pointer) {
                        note(key, type_of(index));
                    } else if !matches!(value, Expr::Const(0, _))
                        // Neither a null pointer, which is any pointer, nor
                        // one stepped from the field's own value.
                        && !stepped(value, pointer, &|load| field(load).as_ref() == Some(&key))
                    {
                        let address = value.is_address()
                            || base(value) == Some(vlk_arch::arch::stack_pointer(ir.isa));
                        note(
                            key,
                            stepped_pointer(value, pointer, &type_of)
                                .or_else(|| address.then(|| CType::pointer_to(CType::Void))),
                        );
                    }
                }
            }
            StmtKind::Assign { dest, value, .. } => {
                if let Some(addr) = pointer_load(value, pointer)
                    && dest.width >= 8 * pointer
                    && let Some(key) = field(addr)
                    && let Some(ty) = type_of(dest.index).filter(CType::is_pointer)
                {
                    note(key, Some(ty));
                }
            }
            StmtKind::Call(call)
                if let Call {
                    target: Some(target),
                    args: Some(args),
                    ..
                } = &**call =>
            {
                let Some(signature) = ir.callee_signature(*target) else {
                    continue;
                };
                for (arg, (_, ty)) in args.iter().zip(&signature.params) {
                    if let Some(addr) = pointer_load(arg, pointer)
                        && ty.is_pointer()
                        && let Some(key) = field(addr)
                    {
                        note(key, Some(ty.clone()));
                    }
                }
            }
            StmtKind::Machine { inputs, .. } => {
                if let Some(key) = inputs.first().and_then(&field) {
                    note(key, None);
                }
            }
            _ => {}
        }
    }
    held
}

/// The type of register `index`, with `types` giving those of the variables.
fn type_of<'a>(
    ir: &'a FunctionIr,
    types: &'a BTreeMap<RegisterIndex, CType>,
) -> impl Fn(RegisterIndex) -> Option<CType> + 'a {
    move |index| {
        types.get(&index).cloned().or_else(|| {
            ir.declaration
                .params
                .iter()
                .find(|param| param.index == index)
                .map(|param| param.ty.clone())
        })
    }
}

/// The recovered structure field an address names, by tag and offset.
fn field_of<'a>(
    ir: &'a FunctionIr,
    types: &'a BTreeMap<RegisterIndex, CType>,
) -> impl Fn(&Expr) -> Option<(String, u64)> + 'a {
    let pointer = vlk_arch::arch::pointer_bytes(ir.isa);
    let type_of = type_of(ir, types);
    // The pointers to recovered structures frame slots hold, by slot address.
    let slots = crate::types::declared_pointers::slot_pointers(ir);
    move |addr| {
        let addr = unwrapped(addr, pointer);
        let (base, offset) = match addr {
            Expr::Bin {
                op: BinOp::Add,
                lhs,
                rhs,
                ..
            } => match (lhs.as_ref(), rhs.as_ref()) {
                (base, Expr::Const(offset, _)) => (base, *offset),
                _ => (addr, 0),
            },
            _ => (addr, 0),
        };
        match whole_register(base, pointer) {
            Some(index) => type_of(index).and_then(|ty| ty.pointee_struct().map(str::to_owned)),
            None => pointer_load(base, pointer)
                .and_then(|addr| slots.get(addr))
                .and_then(|ty| ty.pointee_struct().map(str::to_owned)),
        }
        .map(|name| (name, offset))
    }
}

/// The registers that only ever hold a field's whole value, with that field.
fn loaded_fields(
    ir: &FunctionIr,
    field: &impl Fn(&Expr) -> Option<(String, u64)>,
) -> FxHashMap<RegisterIndex, Option<(String, u64)>> {
    let pointer = vlk_arch::arch::pointer_bytes(ir.isa);
    // A parameter holds its entry value too.
    let mut loaded: FxHashMap<RegisterIndex, Option<(String, u64)>> = ir
        .declaration
        .params
        .iter()
        .map(|param| (param.index, None))
        .collect();
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        let key = match &stmt.kind {
            StmtKind::Assign { dest, value, .. } if dest.width >= 8 * pointer => {
                pointer_load(value, pointer).and_then(field)
            }
            _ => None,
        };
        for register in vlk_ir::ir::visit::statement_writes(stmt) {
            let entry = loaded.entry(register).or_insert_with(|| key.clone());
            if *entry != key {
                *entry = None;
            }
        }
    }
    loaded
}

/// The type of the fields each register holds the whole value of, through copies, where
/// every value it holds is null or that of a field `field` gives this type.
fn held_fields(
    ir: &FunctionIr,
    field: &impl Fn(&Expr) -> Option<CType>,
) -> Vec<(RegisterIndex, CType)> {
    enum Value {
        Field(CType),
        Copy(RegisterIndex),
        Null,
    }
    let pointer = vlk_arch::arch::pointer_bytes(ir.isa);
    let mut values: FxHashMap<RegisterIndex, Vec<Value>> = FxHashMap::default();
    // A parameter holds its entry value too.
    let mut others: FxHashSet<RegisterIndex> = ir
        .declaration
        .params
        .iter()
        .map(|param| param.index)
        .collect();
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        let value = match &stmt.kind {
            StmtKind::Assign { dest, value, .. } if dest.width >= 8 * pointer => {
                if matches!(value, Expr::Const(0, _)) {
                    Some(Value::Null)
                } else if let Some(index) = whole_register(value, pointer) {
                    Some(Value::Copy(index))
                } else {
                    pointer_load(value, pointer)
                        .and_then(field)
                        .map(Value::Field)
                }
                .map(|value| (dest.index, value))
            }
            _ => None,
        };
        match value {
            Some((register, value)) => values.entry(register).or_default().push(value),
            None => vlk_ir::ir::visit::for_each_write(stmt, |register| {
                others.insert(register);
            }),
        }
    }
    values.retain(|register, _| !others.contains(register));
    // None while only nulls are known to reach a register, then the one type, then
    // Some(None) once two types or anything else do.
    let mut held: FxHashMap<RegisterIndex, Option<Option<CType>>> =
        values.keys().map(|register| (*register, None)).collect();
    let mut changed = true;
    while changed {
        changed = false;
        for (register, sources) in &values {
            let mut found = held[register].clone();
            for source in sources {
                let ty = match source {
                    Value::Field(ty) => Some(Some(ty.clone())),
                    Value::Copy(from) => held.get(from).cloned().unwrap_or(Some(None)),
                    Value::Null => None,
                };
                found = match (found, ty) {
                    (found, None) => found,
                    (None, ty) => ty,
                    (Some(Some(seen)), Some(Some(ty))) if seen == ty => Some(Some(seen)),
                    _ => Some(None),
                };
            }
            if held[register] != found {
                held.insert(*register, found);
                changed = true;
            }
        }
    }
    held.into_iter()
        .filter_map(|(register, ty)| Some((register, ty??)))
        .collect()
}

/// Gives each field of `structure` as wide as a pointer and outside a union the pointer
/// type of what `seen` says it holds, where it says it holds only pointers.
fn settle_pointer_fields(
    structure: &mut vlk_types::types::Structure,
    pointer: u8,
    seen: impl Fn(u64) -> Option<Vec<CType>>,
) {
    for field in pointer_wide_fields(structure, pointer) {
        let (offset, ty) = &mut structure.fields[field];
        let Some(seen) = seen(*offset) else {
            continue;
        };
        *ty = match held(&seen, |seen| vlk_prototypes::prototypes::void_pointer(seen)) {
            Held::Nothing => continue,
            Held::Any => CType::pointer_to(CType::Void),
            Held::To(one) => one.clone(),
        };
    }
}

/// The places of the fields as wide as a pointer, but for members of a union: fields that
/// share their cell with others.
pub fn pointer_wide_fields(structure: &vlk_types::types::Structure, pointer: u8) -> Vec<usize> {
    let cells = vlk_types::types::unions::Cells::of(&structure.fields, pointer);
    let shared: FxHashSet<u64> = cells
        .iter()
        .filter(|(_, _, fields)| fields.len() > 1)
        .flat_map(|(_, _, fields)| fields.iter().map(|(offset, _)| *offset))
        .collect();
    let wide = |(offset, ty): &(u64, CType)| {
        ty.integer().map(|(bits, _)| bits) == Some(8 * u32::from(pointer))
            && !shared.contains(offset)
    };
    (structure.fields.iter().enumerate())
        .filter(|(_, field)| wide(field))
        .map(|(at, _)| at)
        .collect()
}

/// The pointers a field holds.
#[derive(PartialEq, Eq, Hash)]
pub enum Held<T> {
    Nothing,
    Any,
    To(T),
}

/// What a field holds that was `seen` to hold these: where some say only that it `is_any`
/// pointer, the others say to what.
pub fn held<T: PartialEq>(
    seen: impl IntoIterator<Item = T>,
    is_any: impl Fn(&T) -> bool,
) -> Held<T> {
    let mut held = Held::Nothing;
    let mut to = None;
    for one in seen {
        if is_any(&one) {
            held = Held::Any;
        } else if to.as_ref().is_some_and(|to| *to != one) {
            return Held::Any;
        } else {
            to = Some(one);
        }
    }
    to.map_or(held, Held::To)
}

/// Notes the fields whose value `expr` reads through: the pointer to an access of the
/// width read at it, or at an index of that width, or to bytes.
fn field_reads(
    expr: &Expr,
    field: &dyn Fn(&Expr) -> Option<(String, u64)>,
    note: &mut dyn FnMut((String, u64), Option<CType>),
) {
    if let Expr::Load { addr, width, .. } = expr
        && let Some((key, ty)) = read_through(addr, *width, field)
    {
        note(key, Some(ty));
    }
    for child in vlk_ir::ir::visit::children(expr) {
        field_reads(child, field, note);
    }
}

/// The field whose value `addr` indexes `width` bytes wide, and the pointer type that
/// makes the field: the value plus an index scaled by the width, or any index for a
/// byte. `field` gives the field a term holds the value of.
fn read_through(
    addr: &Expr,
    width: u8,
    field: &dyn Fn(&Expr) -> Option<(String, u64)>,
) -> Option<((String, u64), CType)> {
    let mut terms = Vec::new();
    vlk_ir::ir::visit::sum_terms(addr, false, &mut terms);
    let mut found = None;
    let mut rest = Vec::new();
    for (term, negative) in &terms {
        match field(term) {
            Some(key) if !negative => {
                if found.replace(key).is_some() {
                    return None;
                }
            }
            _ => rest.push(*term),
        }
    }
    let key = found?;
    let element = u64::from(width);
    // A value read at its start may point at the first field of a structure.
    let fits = !rest.is_empty() && rest.iter().all(|term| match term {
        _ if width == 1 => !matches!(term, Expr::Const(..)),
        Expr::Bin {
            op: BinOp::Mul,
            rhs,
            ..
        } => matches!(rhs.as_ref(), Expr::Const(scale, _) if scale.is_multiple_of(element)),
        Expr::Bin {
            op: BinOp::Shl,
            rhs,
            ..
        } => matches!(rhs.as_ref(), Expr::Const(shift, _) if *shift < 32 && (1u64 << shift).is_multiple_of(element)),
        _ => false,
    });
    fits.then(|| (key, CType::pointer_to(CType::int(width, false))))
}

/// Whether `value` is the value one of `loads` reads, stepped by a constant.
fn stepped(value: &Expr, pointer: u8, loads: &dyn Fn(&Expr) -> bool) -> bool {
    match unwrapped(value, pointer) {
        Expr::Bin {
            op: BinOp::Add | BinOp::Sub,
            lhs,
            rhs,
            ..
        } if matches!(rhs.as_ref(), Expr::Const(..)) => stepped(lhs, pointer, loads),
        value => pointer_load(value, pointer).is_some_and(loads),
    }
}

/// The type of the pointer variable `value` steps by a constant.
fn stepped_pointer(
    value: &Expr,
    pointer: u8,
    type_of: &dyn Fn(RegisterIndex) -> Option<CType>,
) -> Option<CType> {
    match unwrapped(value, pointer) {
        Expr::Bin {
            op: BinOp::Add | BinOp::Sub,
            lhs,
            rhs,
            ..
        } if matches!(rhs.as_ref(), Expr::Const(..)) => stepped_pointer(lhs, pointer, type_of),
        value => whole_register(value, pointer)
            .and_then(type_of)
            .filter(CType::is_pointer),
    }
}

/// The register `expr` reads a whole pointer of `pointer` bytes from.
fn whole_register(expr: &Expr, pointer: u8) -> Option<RegisterIndex> {
    match unwrapped(expr, pointer) {
        Expr::Reg { index, width } if *width >= 8 * pointer => Some(*index),
        _ => None,
    }
}

/// The address `expr` loads a pointer of `pointer` bytes from.
fn pointer_load(expr: &Expr, pointer: u8) -> Option<&Expr> {
    match unwrapped(expr, pointer) {
        Expr::Load { addr, width, .. } if *width == pointer => Some(addr),
        _ => None,
    }
}

fn integer_reads(expr: &Expr, reads: &mut FxHashSet<RegisterIndex>) {
    match expr {
        Expr::Load { .. } => {}
        Expr::Reg { index, .. } => {
            reads.insert(*index);
        }
        other => {
            for child in vlk_ir::ir::visit::children(other) {
                integer_reads(child, reads);
            }
        }
    }
}

#[derive(Clone, Copy)]
enum PointerUse {
    Arithmetic,
    Access,
}

fn compatible_type(used: CType, given: &CType, narrow: bool, arithmetic: PointerUse) -> CType {
    let arithmetic = matches!(arithmetic, PointerUse::Arithmetic);
    if used.is_sse_float() || used.pointee_struct().is_some() {
        return used;
    }
    if given.pointee_struct().is_some() && !narrow {
        return given.clone();
    }
    if given.is_pointer() {
        let vague = vlk_prototypes::prototypes::void_pointer(given) && used.is_pointer();
        return if narrow || arithmetic || vague {
            used
        } else {
            given.clone()
        };
    }
    match given.integer() {
        Some((bits, _)) if !used.is_pointer() && (bits <= 32) == narrow => given.clone(),
        _ => used,
    }
}

/// The `wanted` variables that are only given addresses of what the image holds, or null.
fn given_addresses(ir: &FunctionIr, wanted: impl Fn(RegisterIndex) -> bool) -> Vec<RegisterIndex> {
    let stmts = || ir.code.blocks.iter().flat_map(|block| &block.stmts);
    let mut given: Vec<RegisterIndex> = stmts()
        .filter_map(|stmt| match &stmt.kind {
            StmtKind::Assign { dest, value } if value.is_address() && wanted(dest.index) => {
                Some(dest.index)
            }
            _ => None,
        })
        .collect();
    given.sort_unstable();
    given.dedup();
    for stmt in stmts() {
        if given.is_empty() {
            break;
        }
        match &stmt.kind {
            StmtKind::Assign { value, .. }
                if value.is_address() || matches!(value, Expr::Const(0, _)) => {}
            _ => given.retain(|register| !statement_writes_register(stmt, *register)),
        }
    }
    given
}

/// Whether `given` points to a number that every access through it, each of one of `widths`
/// and to a float of precision `float` where that is known, reads or writes whole.
fn points_to_reads(given: &CType, widths: &[u8], float: Option<Precision>, pointer: u8) -> bool {
    let CType::Pointer(target) = given else {
        return false;
    };
    let size = given.pointee_size(pointer);
    widths.iter().all(|width| size == Some(*width))
        && target.precision() == float
        && (float.is_some() || (target.integer().is_some() && !target.is_bool()))
}

fn element(ir: &FunctionIr, index: RegisterIndex, used: &Use, mixed: MixedAccess) -> CType {
    let width = used.addresses[0];
    if (used.addresses.iter()).any(|other| *other != width) {
        return match mixed {
            MixedAccess::Untyped => CType::Void,
            MixedAccess::Bytes => CType::int(1, false),
        };
    }
    let mut from_params = (used.derived.iter())
        .filter(|source| **source != index)
        .map(|source| {
            ir.declaration.params.iter().find(|param| {
                param.index == *source
                    && param.ty.pointee_size(vlk_arch::arch::pointer_bytes(ir.isa)) == Some(width)
            })
        });
    if let Some(Some(param)) = from_params.next()
        && from_params.all(|other| other.is_some_and(|other| other.ty == param.ty))
        && let CType::Pointer(target) = &param.ty
    {
        return target.as_ref().clone();
    }
    match used.float_element {
        Some(Precision::Double) if width == 8 => CType::Named("double".to_owned()),
        Some(Precision::Single) if width == 4 => CType::Named("float".to_owned()),
        // Elements every load extends with the sign are signed.
        _ => CType::Int {
            bytes: width,
            signed: width < 8 && used.extended == Some(true),
        },
    }
}

/// How the code sets and reads one register.
#[derive(Default)]
struct Use {
    seen: bool,
    /// The precision of the floats it holds, none where that differs.
    float: Option<Option<Precision>>,
    /// The width of each access through it.
    addresses: Vec<u8>,
    arithmetic: bool,
    /// It holds lanes or bit counts, which have no sign.
    bits: bool,
    wrapping: bool,
    address_value: bool,
    /// Its signed value must reach an output unchanged.
    signed: bool,
    upper_read: bool,
    float_element: Option<Precision>,
    /// The pointer each assignment offsets, `RegisterIndex::MAX` for any other value.
    derived: Vec<RegisterIndex>,
    /// Whether each load through it extends what it reads with the sign.
    extended: Option<bool>,
    /// `va_arg` reads an integer into it, with the sign of the type it names.
    named: Option<bool>,
}

#[derive(Default)]
struct Uses {
    /// Whether what is as wide as an address may be an index as well.
    indexes: bool,
    registers: RegisterMap<Use>,
    /// Each register that is assigned a value with one the value reads.
    dependencies: Vec<(RegisterIndex, RegisterIndex)>,
    copies: Vec<(RegisterIndex, RegisterIndex)>,
    loaded: Vec<(RegisterIndex, RegisterIndex)>,
}

impl Uses {
    fn of(&mut self, index: RegisterIndex) -> &mut Use {
        self.registers.or_default(index)
    }

    /// Gives what `told` tells of the first register of each of `pairs` to the second too.
    fn spread<'a>(
        &mut self,
        pairs: impl Iterator<Item = &'a (RegisterIndex, RegisterIndex)> + Clone,
        told: fn(&mut Use) -> &mut bool,
    ) {
        loop {
            let mut changed = false;
            for &(dest, source) in pairs.clone() {
                if *told(self.of(dest)) {
                    changed |= !std::mem::replace(told(self.of(source)), true);
                }
            }
            if !changed {
                break;
            }
        }
    }

    fn spread_accesses(
        &mut self,
        copies: &[(RegisterIndex, RegisterIndex)],
        integer_copies: &FxHashSet<RegisterIndex>,
    ) {
        loop {
            let mut changed = false;
            for &(dest, source) in copies {
                for (from, to) in [(source, dest), (dest, source)] {
                    if from == to || integer_copies.contains(&to) {
                        continue;
                    }
                    let widths = std::mem::take(&mut self.of(from).addresses);
                    let known = &mut self.of(to).addresses;
                    for width in &widths {
                        if !known.contains(width) {
                            known.push(*width);
                            changed = true;
                        }
                    }
                    self.of(from).addresses = widths;
                }
            }
            if !changed {
                break;
            }
        }
    }

    fn float(&mut self, index: RegisterIndex, precision: Precision) {
        let entry = self.of(index).float.get_or_insert(Some(precision));
        if *entry != Some(precision) {
            *entry = None;
        }
    }

    fn spread_floats(&mut self) {
        let copies = std::mem::take(&mut self.copies);
        loop {
            let mut changed = false;
            for &(dest, source) in &copies {
                for (from, to) in [(source, dest), (dest, source)] {
                    if let Some(Some(precision)) = self.of(from).float
                        && self.of(to).float.is_none()
                    {
                        self.of(to).float = Some(Some(precision));
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }
        self.copies = copies;
    }

    fn preserve_upper_bits(&mut self) {
        let copies = std::mem::take(&mut self.copies);
        let back: Vec<_> = copies.iter().map(|(to, from)| (*from, *to)).collect();
        self.spread(copies.iter().chain(&back), |used| &mut used.upper_read);
        self.copies = copies;
        for used in self.registers.values_mut() {
            if used.upper_read && used.float == Some(Some(Precision::Single)) {
                used.float = Some(None);
            }
        }
    }

    fn address(&mut self, addr: &Expr, width: u8) {
        for_each_expr_read(addr, &mut |index| self.of(index).address_value = true);
        if let Some(base) = base(addr)
            && !(self.indexes && starts_far(addr))
        {
            self.of(base).addresses.push(width);
        }
    }

    /// Notes how `expr` uses what it reads, all of which is `wrapping` where a sum or a
    /// product around it is.
    fn walk(&mut self, expr: &Expr, mut wrapping: bool) {
        match expr {
            Expr::Reg { index, .. } => {
                let used = self.of(*index);
                used.seen = true;
                used.wrapping |= wrapping;
            }
            Expr::Load {
                addr,
                width,
                signed,
            } => {
                self.address(addr, *width);
                if let Some(base) = base(addr) {
                    *self.of(base).extended.get_or_insert(true) &= signed;
                }
            }
            Expr::Bin { op, lhs, rhs, .. } => {
                wrapping |= matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul);
                let upper = match (op, rhs.as_ref()) {
                    (BinOp::Shr | BinOp::Sar, Expr::Const(shift, _)) => (32..64).contains(shift),
                    (BinOp::And, Expr::Const(mask, _)) => *mask >> 32 != 0,
                    _ => false,
                };
                if upper && let Some(index) = copied(lhs) {
                    self.of(index).upper_read = true;
                }
                if !matches!(op, BinOp::Add | BinOp::Sub) {
                    for side in [lhs, rhs] {
                        if let Some(index) = copied(side) {
                            self.of(index).arithmetic = true;
                        }
                    }
                }
            }
            Expr::SignExtend { value, .. } => {
                if let Some(index) = copied(value) {
                    self.of(index).arithmetic = true;
                }
            }
            Expr::Apply { op, args } => {
                for arg in args {
                    if let (Some(precision), Expr::Load { addr, .. }) =
                        (op.argument_precision(), arg)
                        && let Some(base) = base(addr)
                    {
                        self.of(base).float_element = Some(precision);
                    }
                    let Some(index) = copied(arg) else {
                        continue;
                    };
                    self.of(index).arithmetic = true;
                    match op.argument_precision() {
                        Some(precision) => self.float(index, precision),
                        None if !matches!(op, Operation::IntToFloat { .. }) => {
                            self.of(index).bits = true;
                        }
                        None => {}
                    }
                }
            }
            _ => {}
        }
        for child in vlk_ir::ir::visit::children(expr) {
            self.walk(child, wrapping);
        }
    }
}

/// The register `expr` copies, all of it or its low word.
pub(crate) fn copied(expr: &Expr) -> Option<RegisterIndex> {
    match low_word(expr) {
        Expr::Reg { index, .. } => Some(*index),
        _ => None,
    }
}

pub fn base(addr: &Expr) -> Option<RegisterIndex> {
    // An address wrapped to 32 bits, as a 32-bit target computes it.
    let addr = low_word(addr);
    let mut found = Vec::new();
    sum_terms(addr, false, &mut found);
    found.retain(|(_, negative)| !negative);
    // A 32-bit target keeps its addresses in 32-bit registers.
    let mut registers = found.iter().filter_map(|(term, _)| match term {
        Expr::Reg {
            index,
            width: 32 | 64,
        } => Some(*index),
        _ => None,
    });
    let register = registers.next()?;
    let rest_are_offsets = found.iter().all(|(term, _)| match term {
        Expr::Reg { index, .. } => *index == register,
        Expr::Const(..) => !term.is_address(),
        Expr::Bin {
            op: BinOp::Mul | BinOp::Shl,
            ..
        } => true,
        _ => false,
    });
    (registers.next().is_none() && rest_are_offsets).then_some(register)
}

/// Whether the constant in the sum `addr` may be where a table is rather than a distance in
/// an object: no small number.
pub(crate) fn starts_far(addr: &Expr) -> bool {
    let mut terms = Vec::new();
    sum_terms(low_word(addr), false, &mut terms);
    terms.iter().any(|(term, _)| {
        term.place()
            .is_some_and(|place| (place as i32).unsigned_abs() >= 0x1_0000)
    })
}

/// `expr` without the mask that wraps an address to 32 bits where a pointer
/// has `pointer` bytes, four of them.
pub(crate) fn unwrapped(expr: &Expr, pointer: u8) -> &Expr {
    if pointer == 4 {
        vlk_ir::ir::visit::low_word(expr)
    } else {
        expr
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use vlk_ir::ir::{Operation, Origin, VARIABLE_BASE};

    #[test]
    fn what_is_added_to_a_place_in_the_image_is_no_pointer() {
        let sum = |constant| Expr::bin(BinOp::Add, Expr::reg(1, 64), constant);
        assert_eq!(base(&sum(Expr::number(0x58))), Some(1));
        assert_eq!(base(&sum(Expr::address(0x58))), None);
    }

    #[test]
    fn a_word_that_addresses_memory_is_a_pointer_unless_it_is_an_index() {
        let value = VARIABLE_BASE;
        let typed = |isa, place| {
            let word = Expr::reg(value, 32);
            let addr = Expr::bin(BinOp::Add, word, Expr::Const(place, Origin::Unknown)).low(32);
            let ir = FunctionIr::single_block(isa, vec![Stmt::ret(Expr::load(addr, 4))]);
            let narrow = crate::types::widths::registers_read_narrow(&ir);
            let types = variable_types(&ir, &narrow, None, MixedAccess::Untyped);
            types[&value].to_string()
        };
        use vlk_base::target::Isa;
        assert_eq!(typed(Isa::Arm32, 8), "uint32_t *");
        assert_eq!(typed(Isa::Arm32, 0x1_0114), "int32_t");
        assert_eq!(typed(Isa::AArch64, 8), "int32_t");
    }

    /// A value read as a float in its low half and as bits above it holds
    /// more than a float.
    #[test]
    fn a_value_with_upper_bits_read_is_no_float() {
        let value = VARIABLE_BASE;
        let float = Expr::apply(
            Operation::FloatAdd(Precision::Single),
            vec![Expr::reg(value, 64), Expr::reg(value, 64)],
        );
        for upper in [
            Expr::bin(BinOp::Shr, Expr::reg(value, 64), Expr::number(32)),
            Expr::bin(
                BinOp::And,
                Expr::reg(value, 64),
                Expr::number(0xffff_ffff_0000_0000),
            ),
        ] {
            let ir = FunctionIr::single_block(
                vlk_base::target::Isa::Arm32,
                vec![Stmt::ret(Expr::bin(BinOp::Or, float.clone(), upper))],
            );
            let types = variable_types(&ir, &FxHashSet::default(), None, MixedAccess::Untyped);
            assert_ne!(
                types.get(&value).map(ToString::to_string).as_deref(),
                Some("float")
            );
        }
        let ir = FunctionIr::single_block(vlk_base::target::Isa::Arm32, vec![Stmt::ret(float)]);
        let types = variable_types(&ir, &FxHashSet::default(), None, MixedAccess::Untyped);
        assert_eq!(types[&value].to_string(), "float");
    }

    /// An integer `va_arg` reads has the sign of the type it names, even
    /// where only operations without a sign use it.
    #[test]
    fn an_argument_va_arg_reads_has_the_sign_of_its_type() {
        let value = VARIABLE_BASE;
        for signed in [true, false] {
            let ir = FunctionIr::single_block(
                vlk_base::target::Isa::Mips32,
                vec![
                    Stmt::machine(
                        vlk_ir::ir::MachineInstruction::VaArg(vlk_ir::ir::va_list::Arg {
                            layout: vlk_ir::ir::va_list::Layout::Pointer {
                                word: 4,
                                pairs_aligned: true,
                            },
                            float: false,
                            width: 4,
                            signed,
                        }),
                        vec![Expr::reg(4, 32)],
                        vec![vlk_ir::ir::RegRef::new(value, 32)],
                    ),
                    Stmt::ret(Expr::bin(
                        BinOp::Add,
                        Expr::reg(value, 32),
                        Expr::reg(5, 32),
                    )),
                ],
            );
            let types = variable_types(&ir, &FxHashSet::default(), None, MixedAccess::Untyped);
            assert_eq!(
                types[&value].integer().map(|(_, sign)| sign),
                Some(signed),
                "{}",
                types[&value]
            );
        }
    }

    /// Variables that only ever hold what one `va_arg` reads have its sign,
    /// and one also set to something else does not take it.
    #[test]
    fn a_copy_of_an_argument_va_arg_reads_has_its_sign() {
        let (read, copy, second, mixed) = (
            VARIABLE_BASE,
            VARIABLE_BASE + 1,
            VARIABLE_BASE + 2,
            VARIABLE_BASE + 3,
        );
        let assign = |index, value| Stmt::assign(vlk_ir::ir::RegRef::new(index, 32), value);
        let sum = [copy, second, mixed]
            .into_iter()
            .map(|index| Expr::reg(index, 32))
            .reduce(|a, b| Expr::bin(BinOp::Add, a, b))
            .unwrap();
        let ir = FunctionIr::single_block(
            vlk_base::target::Isa::Mips32,
            vec![
                Stmt::machine(
                    vlk_ir::ir::MachineInstruction::VaArg(vlk_ir::ir::va_list::Arg {
                        layout: vlk_ir::ir::va_list::Layout::Pointer {
                            word: 4,
                            pairs_aligned: true,
                        },
                        float: false,
                        width: 4,
                        signed: true,
                    }),
                    vec![Expr::reg(4, 32)],
                    vec![vlk_ir::ir::RegRef::new(read, 32)],
                ),
                assign(copy, Expr::reg(read, 32)),
                assign(second, Expr::reg(copy, 32)),
                assign(mixed, Expr::reg(read, 32)),
                assign(mixed, Expr::reg(5, 32)),
                Stmt::ret(sum),
            ],
        );
        let types = variable_types(&ir, &FxHashSet::default(), None, MixedAccess::Untyped);
        let sign = |index: RegisterIndex| types[&index].integer().map(|(_, sign)| sign);
        assert_eq!(sign(copy), Some(true));
        assert_eq!(sign(second), Some(true));
        assert_eq!(sign(mixed), Some(false));
    }

    #[test]
    fn an_address_only_compared_with_a_pointer_takes_its_type() {
        // v1 = p + 16; if (p != v1) ...; with v1 read elsewhere too or not.
        let (p, end) = (7, VARIABLE_BASE);
        let typed = |also: Vec<Stmt>| {
            let mut stmts = vec![
                Stmt::assign(
                    vlk_ir::ir::RegRef::new(end, 64),
                    Expr::bin(BinOp::Add, Expr::reg(p, 64), Expr::number(16)),
                ),
                Stmt::brif(
                    vlk_ir::ir::Cond::Ne,
                    Expr::reg(p, 64),
                    Expr::reg(end, 64),
                    0,
                ),
            ];
            stmts.extend(also);
            let mut ir = FunctionIr::single_block(vlk_base::target::Isa::X86_64, stmts);
            ir.declaration.params = vec![vlk_types::types::Param::new(
                p,
                "p",
                CType::pointer_to(CType::I32),
            )];
            variable_types(&ir, &FxHashSet::default(), None, MixedAccess::Untyped)[&end].clone()
        };
        assert_eq!(typed(Vec::new()), CType::pointer_to(CType::I32));
        let counted = Stmt::ret(Expr::bin(BinOp::Shr, Expr::reg(end, 64), Expr::number(2)));
        assert!(!typed(vec![counted]).is_pointer());
    }

    #[test]
    fn a_field_stored_pointers_of_one_type_takes_that_type() {
        // Stores of v1 and v2 to a0->f_0, an 8-byte field of a structure.
        let (v1, v2) = (VARIABLE_BASE, VARIABLE_BASE + 1);
        let int = || CType::pointer_to(CType::I32);
        type Row = (&'static str, Vec<(RegisterIndex, CType)>, CType);
        let rows: [Row; 5] = [
            ("one pointer type", vec![(v1, int())], int()),
            ("the same type twice", vec![(v1, int()), (v2, int())], int()),
            (
                "a pointer to anything beside a pointer to int",
                vec![(v1, CType::pointer_to(CType::Void)), (v2, int())],
                int(),
            ),
            (
                "two pointer types",
                vec![(v1, int()), (v2, CType::pointer_to(CType::int(1, false)))],
                CType::pointer_to(CType::Void),
            ),
            (
                "a pointer and an integer",
                vec![(v1, int()), (v2, CType::U64)],
                CType::U64,
            ),
        ];
        for (name, stored, expected) in rows {
            let mut ir = FunctionIr::single_block(
                vlk_base::target::Isa::X86_64,
                stored
                    .iter()
                    .map(|(variable, _)| Stmt::store(Expr::reg(7, 64), Expr::reg(*variable, 64), 8))
                    .collect(),
            );
            ir.declaration.params.push(vlk_types::types::Param::new(
                7,
                "a0",
                CType::pointer_to(CType::Named("struct S".into())),
            ));
            ir.types.structures.push(vlk_types::types::Structure {
                name: "S".into(),
                fields: vec![(0, CType::U64)],
                size: None,
                elements: Vec::new(),
                names: Default::default(),
            });
            pointer_fields(&mut ir, &stored.into_iter().collect());
            assert_eq!(ir.types.structures[0].fields, [(0, expected)], "{name}");
        }
    }

    #[test]
    fn a_variable_given_only_addresses_is_a_pointer() {
        let variable = VARIABLE_BASE;
        let ty = |values: Vec<Expr>, read: Expr| {
            let register = vlk_ir::ir::RegRef::new(variable, 64);
            let mut stmts: Vec<Stmt> = values
                .into_iter()
                .map(|value| Stmt::assign(register, value))
                .collect();
            stmts.push(Stmt::ret(read));
            let ir = FunctionIr::single_block(vlk_base::target::Isa::X86_64, stmts);
            variable_types(&ir, &FxHashSet::default(), None, MixedAccess::Bytes)
                .remove(&variable)
                .is_some_and(|ty| ty.is_pointer())
        };
        let read = || Expr::reg(variable, 64);
        let address = || Expr::address(0x1000);
        assert!(ty(vec![address(), Expr::number(0), address()], read()));
        assert!(!ty(vec![address(), Expr::number(2)], read()));
        assert!(!ty(vec![Expr::number(0)], read()));
        let low = Expr::bin(BinOp::And, read(), Expr::number(1));
        assert!(!ty(vec![address()], low));
    }

    #[test]
    fn a_field_stored_only_addresses_is_a_pointer() {
        let frame = Expr::bin(BinOp::Add, Expr::reg(4, 64), Expr::number(8));
        let void = CType::pointer_to(CType::Void);
        for (stored, expected) in [
            (vec![Expr::address(0x1000)], void.clone()),
            (vec![Expr::address(0x1000), frame, Expr::number(0)], void),
            (vec![Expr::address(0x1000), Expr::number(3)], CType::U64),
        ] {
            let stores = stored
                .into_iter()
                .map(|value| Stmt::store(Expr::reg(7, 64), value, 8));
            let mut ir = FunctionIr::single_block(vlk_base::target::Isa::X86_64, stores.collect());
            ir.declaration.params.push(vlk_types::types::Param::new(
                7,
                "a0",
                CType::pointer_to(CType::Named("struct S".into())),
            ));
            ir.types.structures.push(vlk_types::types::Structure {
                name: "S".into(),
                fields: vec![(0, CType::U64)],
                size: None,
                elements: Vec::new(),
                names: Default::default(),
            });
            pointer_fields(&mut ir, &BTreeMap::new());
            assert_eq!(ir.types.structures[0].fields, [(0, expected)]);
        }
    }

    /// A variable holding only a shared structure's pointer field takes the field's
    /// type; a register that also holds a call's result is two webs of values, which
    /// share no type until they are split into variables of their own.
    #[test]
    fn only_a_web_holding_a_shared_pointer_field_takes_its_type() {
        let field = || Expr::load(Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::number(8)), 8);
        let load = |index| Stmt::assign(vlk_ir::ir::RegRef::new(index, 64), field());
        let call = Stmt::from(Call {
            target: Some(0x1000),
            args: Some(Vec::new()),
            floats_named: true,
            outputs: vec![vlk_ir::ir::CallOutput {
                register: 0,
                dest: vlk_ir::ir::RegRef::new(0, 64),
            }],
            ..Call::new(
                vlk_types::types::CallKind::Invoke,
                vlk_types::types::Convention::SysV,
            )
        });
        let variable = VARIABLE_BASE;
        let mut ir = FunctionIr::single_block(
            vlk_base::target::Isa::X86_64,
            vec![load(0), load(variable), call],
        );
        ir.declaration.params.push(vlk_types::types::Param::new(
            7,
            "a0",
            CType::pointer_to(CType::Named("struct S".into())),
        ));
        let pointer = CType::pointer_to(CType::U32);
        ir.types.structures.push(vlk_types::types::Structure {
            name: "S".into(),
            fields: vec![(8, pointer.clone())],
            size: None,
            elements: Vec::new(),
            names: Default::default(),
        });
        ir.types.shared_structures.insert("S".into());
        assert!(field_value_types(&mut ir, &BTreeMap::new()));
        assert_eq!(ir.types.value_types.get(&variable), Some(&pointer));
        assert_eq!(ir.types.value_types.get(&0), None);
        assert!(!field_value_types(&mut ir, &BTreeMap::new()));
    }

    #[test]
    fn a_pointer_keeps_the_type_it_is_given_where_the_accesses_read_what_that_points_to() {
        let variable = VARIABLE_BASE;
        let read = |given: CType, width| {
            let mut ir = FunctionIr::single_block(
                vlk_base::target::Isa::X86_64,
                vec![Stmt::ret(Expr::load(Expr::reg(variable, 64), width))],
            );
            ir.types
                .value_types
                .insert(variable, CType::pointer_to(given));
            variable_types(&ir, &FxHashSet::default(), None, MixedAccess::Bytes).remove(&variable)
        };
        let int = CType::Named("int".into());
        assert_eq!(read(int.clone(), 4), Some(CType::pointer_to(int.clone())));
        assert_eq!(read(int, 8), Some(CType::pointer_to(CType::U64)));
        let float = CType::Named("float".into());
        assert_eq!(read(float, 4), Some(CType::pointer_to(CType::U32)));
    }

    #[test]
    fn a_web_takes_the_type_that_the_fields_of_two_structures_have() {
        let variable = VARIABLE_BASE;
        for (second, expected) in [(CType::U32, Some(CType::U32)), (CType::U64, None)] {
            let load = |param| {
                let value = Expr::load(Expr::reg(param, 64), 8);
                Stmt::assign(vlk_ir::ir::RegRef::new(variable, 64), value)
            };
            let mut ir =
                FunctionIr::single_block(vlk_base::target::Isa::X86_64, vec![load(7), load(6)]);
            for (register, name, field) in [(7, "S", CType::U32), (6, "T", second)] {
                let ty = CType::pointer_to(CType::Named(format!("struct {name}")));
                let param = vlk_types::types::Param::new(register, name, ty);
                ir.declaration.params.push(param);
                ir.types.structures.push(vlk_types::types::Structure {
                    name: name.into(),
                    fields: vec![(0, CType::pointer_to(field))],
                    size: None,
                    elements: Vec::new(),
                    names: Default::default(),
                });
                ir.types.shared_structures.insert(name.into());
            }
            field_value_types(&mut ir, &BTreeMap::new());
            let given = ir.types.value_types.get(&variable).cloned();
            assert_eq!(given, expected.map(CType::pointer_to));
        }
    }

    #[test]
    fn a_web_holding_a_pointer_field_null_and_its_copies_takes_the_field_type() {
        let assign = |index, value| Stmt::assign(vlk_ir::ir::RegRef::new(index, 64), value);
        let field = Expr::load(Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::number(8)), 8);
        let (first, second, other) = (VARIABLE_BASE, VARIABLE_BASE + 1, VARIABLE_BASE + 2);
        let mut ir = FunctionIr::single_block(
            vlk_base::target::Isa::X86_64,
            vec![
                assign(first, field),
                assign(second, Expr::reg(first, 64)),
                assign(first, Expr::number(0)),
                assign(first, Expr::reg(second, 64)),
                assign(other, Expr::reg(first, 64)),
                assign(other, Expr::number(1)),
            ],
        );
        ir.declaration.params.push(vlk_types::types::Param::new(
            7,
            "a0",
            CType::pointer_to(CType::Named("struct S".into())),
        ));
        let pointer = CType::pointer_to(CType::U32);
        ir.types.structures.push(vlk_types::types::Structure {
            name: "S".into(),
            fields: vec![(8, pointer.clone())],
            size: None,
            elements: Vec::new(),
            names: Default::default(),
        });
        ir.types.shared_structures.insert("S".into());
        assert!(field_value_types(&mut ir, &BTreeMap::new()));
        assert_eq!(ir.types.value_types.get(&first), Some(&pointer));
        assert_eq!(ir.types.value_types.get(&second), Some(&pointer));
        assert_eq!(ir.types.value_types.get(&other), None);
    }
}
