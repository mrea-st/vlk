//! The types of the slots of a function's frame, from what is stored in and read
//! from each.

use std::collections::BTreeMap;
use vlk_arch::arch::RegisterIndex;

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::pointer_bytes;
use vlk_ir::ir::frame::{Frame, State};
use vlk_ir::ir::visit::{children, low_word, sum_terms};
use vlk_ir::ir::{BinOp, Call, Cond, Expr, FunctionIr, MachineInstruction, Select, StmtKind};
use vlk_types::types::{CType, Precision};

use crate::passes::frame_objects::frame_operands;

/// The bytes a slot of the type takes, for the types told apart here, where a pointer
/// takes `pointer` of them.
pub fn slot_width(ty: &CType, pointer: u8) -> Option<u8> {
    match ty {
        CType::Pointer(_) => Some(pointer),
        CType::Named(name) if name == "double" => Some(8),
        CType::Named(name) if name == "float" => Some(4),
        _ => None,
    }
}

fn float_type(precision: Precision) -> CType {
    CType::Named(precision.name().to_owned())
}

/// What the slots of a frame hold, by how far each is from the stack pointer on
/// entry.
#[derive(Debug, Default)]
pub struct SlotTypes {
    pub types: FxHashMap<i64, CType>,
    /// Whether a signed operation reads a slot, for those any operation tells of.
    pub signs: FxHashMap<i64, bool>,
    /// The slot whose address a slot of no known type holds.
    pub points_to: FxHashMap<i64, i64>,
}

/// From the variables stored in or loaded from each slot where they agree, else a float
/// when a float operation reads it, a pointer when an address adds offsets to it.
/// Pointers that disagree on what they point at point at `void`. `parameters` gives the
/// types of a function's parameters where nothing is known of its calls.
pub fn slot_types<'p>(
    ir: &'p FunctionIr,
    frame: &Frame,
    variables: &BTreeMap<RegisterIndex, CType>,
    parameters: &dyn Fn(u64) -> Option<&'p [CType]>,
) -> SlotTypes {
    let pointer = pointer_bytes(ir.isa);
    let typed = |index: RegisterIndex| -> Option<CType> {
        let param = || {
            ir.declaration
                .params
                .iter()
                .find(|param| param.index == index)
        };
        let ty = variables.get(&index).or_else(|| Some(&param()?.ty))?;
        slot_width(ty, pointer).map(|_| ty.clone())
    };
    let mut evidence = Evidence::default();
    let mut points_to: FxHashMap<i64, Option<i64>> = FxHashMap::default();
    let mut constant_slots = FxHashSet::default();
    let literal_offsets = crate::types::variables::literal_offsets(ir);
    frame.visit(&ir.code.blocks, |state, _, stmt| {
        let mut walk = Walk {
            state,
            found: &mut evidence,
            pointer,
        };
            match &stmt.kind {
                StmtKind::Store {
                    addr, value, width, ..
                } => {
                    if let Some(slot) = walk.local(addr) {
                        let address = *width == pointer && value.is_address();
                        *walk.found.addresses.entry(slot).or_insert(true) &= address;
                        if *width == pointer
                            && (matches!(value, Expr::Const(..))
                                || matches!(value, Expr::Reg { index, .. } if literal_offsets.contains(index)))
                        {
                            constant_slots.insert(slot);
                        }
                        match value {
                            Expr::Reg { index, .. } => walk
                                .found
                                .copies
                                .push((Place::Slot(slot), Place::Register(*index, *width))),
                            Expr::Const(bits, _) if *width == 4 && just_below_zero(*bits) => {
                                walk.found.negative.insert(slot);
                            }
                            _ => {
                                if let Some(source) = walk.loaded_whole(value, *width) {
                                    walk.found
                                        .copies
                                        .push((Place::Slot(slot), Place::Slot(source)));
                                }
                            }
                        }
                        let ty = match value {
                            Expr::Reg { index, .. } => typed(*index),
                            Expr::Apply { op, .. } => op.result_precision().map(float_type),
                            _ => None,
                        };
                        if let Some(ty) = ty.filter(|ty| slot_width(ty, pointer) == Some(*width)) {
                            walk.found.strong.push((slot, ty));
                        }
                        if let Some(target) = walk.local(value) {
                            points_to.entry(slot).or_insert(Some(target));
                            if points_to[&slot] != Some(target) {
                                points_to.insert(slot, None);
                            }
                        }
                    }
                    walk.address(addr, CType::int(*width, false));
                }
                StmtKind::Assign { dest, value, .. } => {
                    if let Expr::Load { addr, width, .. } = value
                        && let Some(slot) = walk.local(addr)
                    {
                        walk.found
                            .copies
                            .push((Place::Register(dest.index, *width), Place::Slot(slot)));
                        match typed(dest.index) {
                            Some(ty) => walk.found.strong.push((slot, ty)),
                            // A value loaded into a variable no type is known
                            // for is used as an integer.
                            None if *width == pointer && dest.width >= 8 * pointer => {
                                walk.found.strong.push((slot, CType::int(pointer, false)))
                            }
                            None => {}
                        }
                        if !typed(dest.index).is_some_and(|ty| ty.is_pointer()) {
                            walk.found.integer_uses.insert(slot);
                        }
                    }
                }
                StmtKind::Brif { cond, lhs, rhs, .. } => walk.compare(*cond, &[lhs, rhs]),
                StmtKind::Call(call) if let Call {
                    target: Some(target),
                    through: None,
                    args: Some(args),
                    ..
                } = &**call => {
                    let parameters: Option<Vec<&CType>> = ir
                        .callee_signature(*target)
                        .map(|signature| signature.params.iter().map(|(_, ty)| ty).collect())
                        .or_else(|| Some(ir.callee(*target)?.arguments.as_ref()?.iter().collect()))
                        .or_else(|| Some(parameters(*target)?.iter().collect()));
                    if let Some(parameters) = parameters
                        && parameters.len() <= args.len()
                    {
                        let fixed = parameters.len();
                        for (arg, ty) in args.iter().zip(parameters) {
                            if ty.is_pointer()
                                && let Expr::Load { addr, width, .. } = arg
                                && *width == pointer
                                && let Some(slot) = walk.local(addr)
                            {
                                walk.found.weak.push((slot, ty.clone()));
                            } else if !ty.is_pointer() {
                                walk.integer_use(arg);
                            }
                        }
                        for arg in args.iter().skip(fixed) {
                            walk.integer_use(arg);
                        }
                    } else {
                        for arg in args {
                            walk.integer_use(arg);
                        }
                    }
                }
                StmtKind::Call(call) if let Call {
                    through: Some(_),
                    args: Some(args),
                    ..
                } = &**call => {
                    for arg in args {
                        walk.integer_use(arg);
                    }
                }
                StmtKind::Ret { value, .. } if !ir.declaration.ret_type.is_pointer() => walk.integer_use(value),
                _ => {}
            }
            match &stmt.kind {
                StmtKind::Store { addr, value, .. } => {
                    walk.visit_address(addr);
                    walk.visit(value);
                }
                StmtKind::Machine {
                    instruction: MachineInstruction::Atomic { width, .. },
                    inputs,
                    ..
                } => {
                    if let Some((addr, values)) = inputs.split_first() {
                        walk.address(addr, CType::int(*width, false));
                        walk.visit_address(addr);
                        for value in values {
                            walk.visit(value);
                        }
                    }
                }
                _ => {
                    for value in frame_operands(stmt) {
                        walk.visit(value);
                    }
                }
            }
    });
    let settle = |seen: Vec<(i64, CType)>| {
        let mut found: FxHashMap<i64, Option<CType>> = FxHashMap::default();
        for (slot, ty) in seen {
            match found.get_mut(&slot) {
                None => {
                    found.insert(slot, Some(ty));
                }
                Some(Some(known)) if *known == ty => {}
                // `char` is the byte type, so a byte pointer is the char
                // pointer it was stored from.
                Some(Some(known)) if char_pointer(known) && byte_pointer(&ty) => {}
                Some(Some(known)) if byte_pointer(known) && char_pointer(&ty) => {
                    *known = ty;
                }
                Some(Some(CType::Pointer(_))) if matches!(ty, CType::Pointer(_)) => {
                    found.insert(slot, Some(CType::pointer_to(CType::Void)));
                }
                Some(entry) => *entry = None,
            }
        }
        found
    };
    let strong = settle(evidence.strong);
    let weak = settle(evidence.weak);
    let mut types: FxHashMap<i64, CType> = weak
        .into_iter()
        .filter_map(|(slot, ty)| ty.map(|ty| (slot, ty)))
        .collect();
    for (slot, ty) in strong {
        match ty {
            Some(ty)
                if ty
                    .integer()
                    .is_some_and(|(bits, _)| bits == 8 * u32::from(pointer))
                    && types.get(&slot).is_some_and(CType::is_pointer)
                    && !evidence.integer_uses.contains(&slot)
                    && !evidence.offsets.contains(&slot)
                    && !constant_slots.contains(&slot) => {}
            Some(ty) => {
                types.insert(slot, ty);
            }
            None => {
                types.remove(&slot);
            }
        }
    }
    // A slot whose loads the code dereferences as one structure is a pointer to it,
    // whatever else the loaded value takes part in.
    for (slot, ty) in &ir.types.slot_types {
        types.insert(*slot, ty.clone());
    }
    constant_slots.retain(|slot| evidence.offsets.contains(slot));
    types.retain(|slot, ty| !constant_slots.contains(slot) || !ty.is_pointer());
    for (slot, _) in evidence.addresses.iter().filter(|(_, only)| **only) {
        if !evidence.integer_uses.contains(slot) && !evidence.offsets.contains(slot) {
            types
                .entry(*slot)
                .or_insert_with(|| CType::pointer_to(CType::Void));
        }
    }
    let mut signs: FxHashMap<i64, bool> = FxHashMap::default();
    for (slot, signed) in evidence.signs {
        *signs.entry(slot).or_insert(signed) |= signed;
    }
    for slot in signed_through_copies(&signs, &evidence.copies) {
        signs.entry(slot).or_insert(true);
    }
    // No read tells the sign of a slot the function only writes, so the
    // constant is taken for the number it is closest to.
    for slot in evidence.negative.difference(&evidence.read) {
        signs.entry(*slot).or_insert(true);
    }
    let points_to = points_to
        .into_iter()
        .filter_map(|(slot, target)| target.map(|target| (slot, target)))
        .filter(|(slot, _)| !types.contains_key(slot) && !constant_slots.contains(slot))
        .collect();
    SlotTypes {
        types,
        signs,
        points_to,
    }
}

/// Whether 32 bits are in the range, down to -32768, where a constant is far
/// more often a small negative number than an address or a mask.
fn just_below_zero(bits: u64) -> bool {
    (-(1 << 15)..0).contains(&(bits as u32 as i32))
}

/// The slots whose value a copy takes to a slot that a signed operation reads.
/// One that only unsigned operations read keeps its sign, and so does what is
/// copied to it. A read that extends with zeros tells nothing: that is how a
/// 32-bit register is loaded.
fn signed_through_copies(signs: &FxHashMap<i64, bool>, copies: &[(Place, Place)]) -> Vec<i64> {
    let mut sources: FxHashMap<Place, Vec<Place>> = FxHashMap::default();
    for (copy, source) in copies {
        sources.entry(*copy).or_default().push(*source);
    }
    let mut open: Vec<Place> = signs
        .iter()
        .filter(|(_, signed)| **signed)
        .map(|(slot, _)| Place::Slot(*slot))
        .collect();
    let mut seen: FxHashSet<Place> = open.iter().copied().collect();
    let mut found = Vec::new();
    while let Some(place) = open.pop() {
        for source in sources.get(&place).into_iter().flatten() {
            if matches!(source, Place::Slot(slot) if signs.get(slot) == Some(&false)) {
                continue;
            }
            if seen.insert(*source) {
                open.push(*source);
                if let Place::Slot(slot) = source {
                    found.push(*slot);
                }
            }
        }
    }
    found
}

/// Where a copied value is: a slot, or a register with the bytes that are copied.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum Place {
    Slot(i64),
    Register(RegisterIndex, u8),
}

pub fn char_pointer(ty: &CType) -> bool {
    matches!(ty, CType::Pointer(target) if target.is_plain_char())
}

pub fn byte_pointer(ty: &CType) -> bool {
    matches!(ty, CType::Pointer(target) if matches!(target.as_ref(), CType::Int { bytes: 1, .. }))
}

#[derive(Default)]
struct Evidence {
    strong: Vec<(i64, CType)>,
    weak: Vec<(i64, CType)>,
    /// The slots signed (`true`) and unsigned operations read.
    signs: Vec<(i64, bool)>,
    /// Each place a value is copied to, with the place it comes from.
    copies: Vec<(Place, Place)>,
    /// The slots a constant just below zero is stored to.
    negative: FxHashSet<i64>,
    /// The slots the function reads in any way.
    read: FxHashSet<i64>,
    integer_uses: FxHashSet<i64>,
    /// Whether each slot stored to is only given addresses of what the image holds.
    addresses: FxHashMap<i64, bool>,
    /// Offset arithmetic outside a memory address reads a spilled pointer as an integer.
    offsets: FxHashSet<i64>,
}

struct Walk<'w> {
    state: &'w State,
    found: &'w mut Evidence,
    /// The bytes of a pointer.
    pointer: u8,
}

impl Walk<'_> {
    fn local(&self, addr: &Expr) -> Option<i64> {
        self.state.stack(addr).filter(|slot| *slot < 0)
    }

    fn loaded(&self, expr: &Expr) -> Option<i64> {
        match low_word(expr) {
            Expr::Load { addr, .. } => self.local(addr),
            Expr::SignExtend { value, .. } => self.loaded(value),
            _ => None,
        }
    }

    /// The slot a value is read from when it is all of `width` bytes there.
    fn loaded_whole(&self, value: &Expr, width: u8) -> Option<i64> {
        match value {
            Expr::Load {
                addr, width: read, ..
            } if *read == width => self.local(addr),
            _ => None,
        }
    }

    fn sign(&mut self, signed: bool, operands: &[&Expr]) {
        for operand in operands {
            if let Some(slot) = self.loaded(operand) {
                self.found.signs.push((slot, signed));
                self.found.integer_uses.insert(slot);
            } else if !matches!(operand, Expr::Load { .. }) {
                let children: Vec<_> = children(operand).into_iter().collect();
                self.sign(signed, &children);
            }
        }
    }

    fn integer_use(&mut self, expr: &Expr) {
        if let Some(slot) = self.loaded(expr) {
            self.found.integer_uses.insert(slot);
            return;
        }
        if !matches!(expr, Expr::Load { .. }) {
            for child in children(expr) {
                self.integer_use(child);
            }
        }
    }

    fn compare(&mut self, cond: Cond, operands: &[&Expr]) {
        match cond {
            Cond::Lt | Cond::Le | Cond::Gt | Cond::Ge => self.sign(true, operands),
            Cond::Cc | Cond::Cs | Cond::Hi | Cond::Ls => self.sign(false, operands),
            Cond::Eq | Cond::Ne
                if !operands
                    .iter()
                    .any(|operand| matches!(operand, Expr::Const(0, _))) =>
            {
                for operand in operands {
                    self.integer_use(operand);
                }
            }
            _ => {}
        }
    }

    fn visit(&mut self, expr: &Expr) {
        self.visit_in_address(expr, false);
    }

    fn visit_address(&mut self, expr: &Expr) {
        self.visit_in_address(expr, true);
    }

    fn visit_in_address(&mut self, expr: &Expr, address: bool) {
        match expr {
            Expr::Load { addr, width, .. } => {
                self.found.read.extend(self.state.stack(addr));
                self.address(addr, CType::int(*width, false));
                self.visit_in_address(addr, true);
                return;
            }
            Expr::Apply { op, args } => {
                for arg in args {
                    // A float read from memory: the slot holds one, or the
                    // pointer it goes through points at one.
                    if let (Some(precision), Expr::Load { addr, width, .. }) =
                        (op.argument_precision(), arg)
                        && u32::from(*width) * 8 == u32::from(precision.bits())
                    {
                        self.found.read.extend(self.state.stack(addr));
                        match self.loaded(arg) {
                            Some(slot) => self.found.weak.push((slot, float_type(precision))),
                            None => self.address(addr, float_type(precision)),
                        }
                        self.visit_in_address(addr, true);
                    } else {
                        self.visit_in_address(arg, address);
                    }
                }
                return;
            }
            Expr::Bin { op, lhs, rhs, .. } => match op {
                BinOp::Add | BinOp::Sub => {
                    for operand in [lhs, rhs] {
                        if !address && let Some(slot) = self.loaded(operand) {
                            self.found.offsets.insert(slot);
                        }
                    }
                }
                BinOp::DivS | BinOp::ModS => self.sign(true, &[lhs, rhs]),
                BinOp::DivU | BinOp::ModU => self.sign(false, &[lhs, rhs]),
                BinOp::Sar => self.sign(true, &[lhs]),
                BinOp::Shr => self.sign(false, &[lhs]),
                _ => {
                    self.integer_use(lhs);
                    self.integer_use(rhs);
                }
            },
            Expr::SignExtend { value, .. } => self.sign(true, &[value]),
            Expr::Select(select) => {
                let Select { cond, lhs, rhs, .. } = &**select;
                self.compare(*cond, &[lhs, rhs])
            }
            _ => {}
        }
        for child in children(expr) {
            self.visit_in_address(child, address);
        }
    }

    /// A slot is the base only when every other term is an offset. Another
    /// register or load could be the base, leaving the slot an index.
    fn address(&mut self, addr: &Expr, element: CType) {
        let mut terms = Vec::new();
        sum_terms(low_word(addr), false, &mut terms);
        let mut bases = Vec::new();
        for (term, _) in terms {
            match term {
                Expr::Load { width, .. }
                    if *width == self.pointer
                        && let Some(slot) = self.loaded(term) =>
                {
                    bases.push(slot);
                }
                Expr::Const(..)
                | Expr::Bin {
                    op: BinOp::Mul | BinOp::Shl,
                    ..
                } => {}
                _ => return,
            }
        }
        if let [slot] = bases.as_slice() {
            self.found.weak.push((*slot, CType::pointer_to(element)));
        }
    }
}

#[cfg(test)]
mod tests;
