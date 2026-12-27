//! The types of the variables that hold pointers the debug information declares.

use std::collections::BTreeMap;
use vlk_arch::arch::RegisterIndex;

use rustc_hash::{FxHashMap, FxHashSet};

use vlk_arch::arch::{pointer_bits, pointer_bytes};
use vlk_ir::ir::frame::Frame;
use vlk_ir::ir::visit::address_terms;
use vlk_ir::ir::{Expr, FunctionIr, Stmt, StmtKind};
use vlk_types::types::{CType, Member};

/// The frame slots -O0 code keeps whole values in between their uses: every store
/// that reaches such a slot writes all of its eight bytes, and no frame address leaves
/// the function's view. A callee writes no slot the caller reads after the call: below
/// the stack pointer is its own frame, and the stack arguments above it are its own
/// as well.
pub(crate) struct FrameSlots {
    /// Each address of such a slot with its offset from the stack pointer on entry,
    /// where the address names that slot wherever it is used.
    pub(crate) places: FxHashMap<Expr, i64>,
    /// The values stored to each slot.
    pub(crate) stored: BTreeMap<i64, Vec<Expr>>,
    /// The register each slot that only ever holds the value of one holds: every
    /// store writes it, or a whole load of a slot holding it. Stores of a register
    /// the function writes only count when there is one, as later ones could store
    /// another value of it.
    pub(crate) held: BTreeMap<i64, RegisterIndex>,
    /// The addresses naming each slot, and the slots that hold each register.
    addresses: FxHashMap<i64, Vec<Expr>>,
    holding: FxHashMap<RegisterIndex, Vec<i64>>,
    /// The width of a pointer in bytes.
    pointer: u8,
}

impl FrameSlots {
    pub(crate) fn of(ir: &FunctionIr) -> Self {
        let pointer = pointer_bytes(ir.isa);
        let mut slots = FrameSlots {
            places: FxHashMap::default(),
            stored: BTreeMap::new(),
            held: BTreeMap::new(),
            addresses: FxHashMap::default(),
            holding: FxHashMap::default(),
            pointer,
        };
        // Each slot told of here holds a pointer that was stored whole.
        let stores =
            |stmt: &Stmt| matches!(&stmt.kind, StmtKind::Store { width, .. } if *width == pointer);
        let mut stmts = ir.code.blocks.iter().flat_map(|block| &block.stmts);
        if !stmts.any(stores) {
            return slots;
        }
        // The writes to the frame as the bytes they cover, with the value of
        // each whole store of a pointer's width.
        let mut places: FxHashMap<Expr, Option<i64>> = FxHashMap::default();
        let mut writes: Vec<(i64, i64, Option<Expr>)> = Vec::new();
        let mut escapes = false;
        Frame::of(ir).visit(&ir.code.blocks, |state, _, stmt| {
            escapes |= state.escaped();
            let mut addresses: Vec<&Expr> = vlk_ir::ir::visit::statement_loads(stmt)
                .into_iter()
                .map(|(addr, _)| addr)
                .collect();
            if let StmtKind::Store {
                addr, value, width, ..
            } = &stmt.kind
            {
                addresses.push(addr);
                if let Some(start) = state.stack(addr) {
                    writes.push((
                        start,
                        start.saturating_add(i64::from(*width)),
                        (*width == pointer).then(|| value.clone()),
                    ));
                }
            }
            for addr in addresses {
                let offset = state.stack(addr);
                let place = places.entry(addr.clone()).or_insert(offset);
                if *place != offset {
                    *place = None;
                }
            }
        });
        // Other code may write to a slot it has the address of.
        if escapes {
            return slots;
        }
        for (start, end, value) in &writes {
            if let Some(value) = value
                && start.checked_add(i64::from(pointer)) == Some(*end)
            {
                slots.stored.entry(*start).or_default().push(value.clone());
            }
        }
        slots.stored.retain(|slot, _| {
            writes.iter().all(|(start, end, value)| {
                *end <= *slot
                    || *start >= slot.saturating_add(i64::from(pointer))
                    || (value.is_some()
                        && start == slot
                        && *end == slot.saturating_add(i64::from(pointer)))
            })
        });
        slots.places = places
            .into_iter()
            .filter_map(|(addr, place)| {
                place
                    .filter(|slot| slots.stored.contains_key(slot))
                    .map(|slot| (addr, slot))
            })
            .collect();
        let mut written = FxHashSet::default();
        for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
            vlk_ir::ir::visit::for_each_write(stmt, |register| {
                written.insert(register);
            });
        }
        loop {
            let mut changed = false;
            for (slot, values) in &slots.stored {
                if slots.held.contains_key(slot) {
                    continue;
                }
                let mut registers = values.iter().map(|value| match value {
                    Expr::Reg { index, width }
                        if *width == pointer * 8
                            && (values.len() == 1 || !written.contains(index)) =>
                    {
                        Some(*index)
                    }
                    Expr::Load { addr, width, .. } if *width == pointer => slots
                        .places
                        .get(&**addr)
                        .and_then(|from| slots.held.get(from).copied()),
                    _ => None,
                });
                let Some(Some(register)) = registers.next() else {
                    continue;
                };
                if registers.all(|other| other == Some(register)) {
                    slots.held.insert(*slot, register);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        for (addr, slot) in &slots.places {
            slots.addresses.entry(*slot).or_default().push(addr.clone());
        }
        for (slot, register) in &slots.held {
            slots.holding.entry(*register).or_default().push(*slot);
        }
        slots
    }

    /// The slot `value` loads whole.
    pub(crate) fn loaded(&self, value: &Expr) -> Option<i64> {
        match value {
            Expr::Load { addr, width, .. } if *width == self.pointer => {
                self.places.get(&**addr).copied()
            }
            _ => None,
        }
    }

    /// The addresses naming `slot`.
    pub(crate) fn addresses(&self, slot: i64) -> FxHashSet<&Expr> {
        self.addresses.get(&slot).into_iter().flatten().collect()
    }

    /// The addresses of the slots that only ever hold one of `registers`.
    pub(crate) fn holding(&self, registers: &FxHashSet<RegisterIndex>) -> FxHashSet<&Expr> {
        registers
            .iter()
            .filter_map(|register| self.holding.get(register))
            .flatten()
            .filter_map(|slot| self.addresses.get(slot))
            .flatten()
            .collect()
    }
}

/// Whether `width` bits of a register hold a whole pointer where pointers have `bits`:
/// that many, or all 64 of a register that an address is widened to.
pub(crate) fn holds_pointer(width: u8, bits: u8) -> bool {
    width == 64 || width == bits
}

/// The frame slots the debug information declares as pointers to a structure it
/// defines, with their types.
pub(crate) fn declared_slots(ir: &FunctionIr) -> BTreeMap<i64, CType> {
    declared_pointer_slots(ir)
        .into_iter()
        .filter(|(_, ty)| {
            ty.pointee_struct().is_some_and(|name| {
                ir.types
                    .definitions
                    .iter()
                    .any(|definition| definition.name == format!("struct {name}"))
            })
        })
        .collect()
}

/// The frame slots the debug information declares as pointers to a structure.
pub(crate) fn declared_pointer_slots(ir: &FunctionIr) -> BTreeMap<i64, CType> {
    let pointer = u64::from(pointer_bytes(ir.isa));
    let mut slots: BTreeMap<i64, Option<CType>> = BTreeMap::new();
    for local in &ir.frame.debug_locals {
        if local.size == pointer && local.ty.pointee_struct().is_some() {
            let slot = slots
                .entry(local.slot)
                .or_insert_with(|| Some(local.ty.clone()));
            if slot.as_ref() != Some(&local.ty) {
                *slot = None;
            }
        }
    }
    slots
        .into_iter()
        .filter_map(|(slot, ty)| Some((slot, ty?)))
        .collect()
}

/// The loads of a whole stack parameter that the function never writes, each with the
/// place of the parameter.
pub(crate) fn parameter_loads(ir: &FunctionIr) -> FxHashMap<&Expr, usize> {
    if ir.declaration.stack_params.is_empty() {
        return FxHashMap::default();
    }
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let offset = |addr| vlk_ir::ir::memory::sp_offset(addr, sp);
    let mut loads = Vec::new();
    let mut writes = Vec::new();
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        loads.extend(vlk_ir::ir::visit::statement_loads(stmt));
        if let StmtKind::Store { addr, width, .. } = &stmt.kind
            && let Some(start) = offset(addr)
        {
            writes.push((start, start.saturating_add(i64::from(*width))));
        }
    }
    loads
        .into_iter()
        .filter_map(|(addr, width)| {
            let start = offset(addr)?;
            let end = start.saturating_add(i64::from(width));
            let at = ir
                .declaration
                .stack_params
                .iter()
                .position(|param| param.offset == start && param.size == u64::from(width))?;
            writes
                .iter()
                .all(|(from, to)| *to <= start || end <= *from)
                .then_some((addr, at))
        })
        .collect()
}

/// Gives the variables of split code the types that declared slots and members give the
/// pointers they hold: a web of values split off a typed variable is a variable without
/// a type.
pub(crate) fn declare_split_variables(ir: &mut FunctionIr) {
    for (variable, ty) in declared_variables(ir, &declared_slots(ir)) {
        let typed = ir.types.value_types.get(&variable);
        if typed.is_none_or(|ty| ty.pointee_struct().is_none()) {
            ir.types.value_types.insert(variable, ty);
        }
    }
}

/// The bytes that adding `term` to a pointer moves it by are a multiple of `size`.
fn whole_elements(term: &Expr, size: u64) -> bool {
    match term {
        _ if size == 1 => true,
        Expr::Const(value, _) => value.is_multiple_of(size),
        _ => vlk_ir::ir::visit::scaled(term).1.is_multiple_of(size),
    }
}

/// What `value` adds to `variable`, a pointer of `bits`, where it is that variable moved.
fn moved_by(value: &Expr, variable: RegisterIndex, bits: u8) -> Option<Vec<&Expr>> {
    let mut terms = Vec::new();
    address_terms(value, false, bits / 8, &mut terms);
    let base = terms.iter().position(|(term, negative)| {
        !negative
            && matches!(term, Expr::Reg { index, width }
                if *index == variable && holds_pointer(*width, bits))
    })?;
    terms.swap_remove(base);
    Some(terms.into_iter().map(|(term, _)| term).collect())
}

/// Gives a variable the type of the declared members that hold it, a pointer to a scalar,
/// where every definition loads one of that type, moves the variable by whole elements or
/// sets it to null, unless `types` already gives it a more specific pointer type; whether
/// any variable took one.
pub(crate) fn declare_scalar_pointers(
    ir: &mut FunctionIr,
    types: &BTreeMap<RegisterIndex, CType>,
) -> bool {
    if ir.types.members.is_empty() {
        return false;
    }
    let bits = pointer_bits(ir.isa);
    let slots = declared_slots(ir);
    let pointers = DeclaredPointers::of(ir, &slots);
    let mut moves: Vec<(RegisterIndex, Vec<&Expr>)> = Vec::new();
    // None for a variable whose definitions differ.
    let mut held: BTreeMap<RegisterIndex, Option<CType>> = BTreeMap::new();
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        match &stmt.kind {
            StmtKind::Assign {
                value: Expr::Const(0, _),
                ..
            } => {}
            StmtKind::Assign { dest, value, .. } => {
                if holds_pointer(dest.width, bits)
                    && let Some(terms) = moved_by(value, dest.index, bits)
                {
                    moves.push((dest.index, terms));
                    continue;
                }
                let ty = match HeldAt::by(value, bits) {
                    Some(HeldAt::Memory(addr)) if holds_pointer(dest.width, bits) => pointers
                        .member(addr, DeclaredMembers::scalar_pointer)
                        .flatten(),
                    _ => None,
                };
                let known = held.entry(dest.index).or_insert_with(|| ty.clone());
                if *known != ty {
                    *known = None;
                }
            }
            _ => vlk_ir::ir::visit::for_each_write(stmt, |register| {
                held.insert(register, None);
            }),
        }
    }
    for (variable, terms) in moves {
        if let Some(ty) = held.get_mut(&variable)
            && let Some(size) = ty.as_ref().and_then(|ty| ty.pointee_size(bits / 8))
            && !terms
                .iter()
                .all(|term| whole_elements(term, u64::from(size)))
        {
            *ty = None;
        }
    }
    let typed = |variable: &RegisterIndex| {
        types
            .get(variable)
            .is_some_and(|ty| ty.is_pointer() && !vlk_prototypes::prototypes::void_pointer(ty))
    };
    held.retain(|variable, ty| {
        *variable >= vlk_ir::ir::VARIABLE_BASE && ty.is_some() && !typed(variable)
    });
    let mut changed = false;
    for (variable, ty) in held {
        let Some(ty) = ty else {
            continue;
        };
        if !ir.types.pointer_values.contains(&variable) {
            ir.types.pointer_values.push(variable);
        }
        changed |= ir.types.value_types.insert(variable, ty.clone()) != Some(ty);
    }
    changed
}

/// The type of a pointer, or None for one that two types reach.
type PointerType = Option<CType>;

/// The types of the pointers that variables, declared slots and declared members hold.
struct DeclaredPointers<'ir> {
    ir: &'ir FunctionIr,
    slots: &'ir BTreeMap<i64, CType>,
    frame: FrameSlots,
    parameters: FxHashMap<&'ir Expr, usize>,
    members: DeclaredMembers<'ir>,
    variables: FxHashMap<RegisterIndex, PointerType>,
}

impl<'ir> DeclaredPointers<'ir> {
    /// Those `slots` and the declarations of `ir` give. A type a variable already has
    /// from a declaration stays.
    fn of(ir: &'ir FunctionIr, slots: &'ir BTreeMap<i64, CType>) -> Self {
        let members = DeclaredMembers::of(ir);
        DeclaredPointers {
            ir,
            slots,
            frame: FrameSlots::of(ir),
            parameters: parameter_loads(ir),
            variables: ir
                .types
                .value_types
                .iter()
                .filter(|(_, ty)| members.defines(ty))
                .map(|(variable, ty)| (*variable, Some(ty.clone())))
                .collect(),
            members,
        }
    }

    /// Gives each variable of `links` the type of what holds the same pointer, until no
    /// type reaches further.
    fn settle(&mut self, links: &[(RegisterIndex, HeldAt<'_>)]) {
        loop {
            let mut changed = false;
            for (variable, place) in links {
                let Some(ty) = self.at(place) else {
                    continue;
                };
                match self.variables.get(variable) {
                    Some(known) if *known == ty || known.is_none() => {}
                    known => {
                        let joined = if known.is_none() { ty } else { None };
                        self.variables.insert(*variable, joined);
                        changed = true;
                    }
                }
            }
            if !changed {
                return;
            }
        }
    }

    fn at(&self, place: &HeldAt<'_>) -> Option<PointerType> {
        match place {
            HeldAt::Register(register) => self.register(*register),
            HeldAt::Memory(addr) => self.memory(addr),
            HeldAt::Address(addr) => self.member(addr, DeclaredMembers::address),
        }
    }

    fn register(&self, register: RegisterIndex) -> Option<PointerType> {
        self.variables.get(&register).cloned().or_else(|| {
            self.ir
                .declaration
                .params
                .iter()
                .find(|param| param.index == register && self.members.defines(&param.ty))
                .map(|param| Some(param.ty.clone()))
        })
    }

    /// The pointer held at `addr`, a declared slot, a stack parameter or a member.
    fn memory(&self, addr: &Expr) -> Option<PointerType> {
        if let Some(at) = self.parameters.get(addr) {
            let ty = &self.ir.declaration.stack_params[*at].ty;
            return self.members.defines(ty).then(|| Some(ty.clone()));
        }
        match self.frame.places.get(addr) {
            Some(slot) => self.slots.get(slot).cloned().map(Some),
            None => self.member(addr, DeclaredMembers::pointer),
        }
    }

    /// What `find` gives for the structure and the offset in it that `addr` names, by a
    /// pointer of known type and a constant.
    fn member(
        &self,
        addr: &Expr,
        find: impl Fn(&DeclaredMembers<'ir>, &str, i64) -> Option<CType>,
    ) -> Option<PointerType> {
        let pointer = pointer_bytes(self.ir.isa);
        let mut terms = Vec::new();
        address_terms(addr, false, pointer, &mut terms);
        let (base, offset) = match terms.as_slice() {
            [(base, false)] => (*base, 0),
            [(base, false), (Expr::Const(offset, _), false)] => {
                (*base, i64::try_from(*offset).ok()?)
            }
            _ => return None,
        };
        let base = match base {
            Expr::Reg { index, width } if holds_pointer(*width, pointer * 8) => {
                self.register(*index)
            }
            Expr::Load { addr, width, .. } if *width == pointer => self.memory(addr),
            _ => None,
        }?;
        let Some(base) = base else {
            return Some(None);
        };
        find(&self.members, base.pointee_struct()?, offset).map(Some)
    }
}

/// The members of each structure the debug information gives, with those of a union
/// that share bytes with one before them.
struct DeclaredMembers<'ir> {
    structures: FxHashMap<&'ir str, Vec<&'ir Member>>,
    /// The structures and unions each holds by value.
    embedded: &'ir [Member],
    defined: FxHashSet<&'ir str>,
    pointer: u8,
}

impl<'ir> DeclaredMembers<'ir> {
    fn of(ir: &'ir FunctionIr) -> Self {
        let mut structures: FxHashMap<&str, Vec<&Member>> = FxHashMap::default();
        for member in ir.types.members.iter().chain(&ir.types.union_members) {
            structures
                .entry(&member.structure)
                .or_default()
                .push(member);
        }
        DeclaredMembers {
            structures,
            embedded: &ir.types.embedded_members,
            defined: ir
                .types
                .definitions
                .iter()
                .filter_map(|definition| definition.name.strip_prefix("struct "))
                .collect(),
            pointer: pointer_bits(ir.isa) / 8,
        }
    }

    /// Whether `ty` points at a structure the debug information defines.
    fn defines(&self, ty: &CType) -> bool {
        ty.pointee_struct()
            .is_some_and(|name| self.defined.contains(name))
    }

    /// Whether no member of `structure` shares bytes with `member` but those `within` it.
    fn alone(&self, member: &Member, within: impl Fn(&Member) -> bool) -> bool {
        let end = |member: &Member| i128::from(member.offset) + i128::from(member.width);
        self.structures[member.structure.as_str()]
            .iter()
            .all(|other| {
                within(other)
                    || other.offset != member.offset
                        && (end(other) <= i128::from(member.offset)
                            || end(member) <= i128::from(other.offset))
            })
    }

    /// The type of the member of `structure` at `offset`, where it points at a structure
    /// the debug information defines and shares its bytes with no other member.
    fn pointer(&self, structure: &str, offset: i64) -> Option<CType> {
        let member = *self
            .structures
            .get(structure)?
            .iter()
            .find(|member| member.offset == offset)?;
        (self.defines(&member.ty) && self.alone(member, |other| std::ptr::eq(other, member)))
            .then(|| member.ty.clone())
    }

    /// The type of the member of `structure` at `offset`, where it points at a scalar and
    /// shares its bytes with no other member.
    fn scalar_pointer(&self, structure: &str, offset: i64) -> Option<CType> {
        let member = *self
            .structures
            .get(structure)?
            .iter()
            .find(|member| member.offset == offset)?;
        (member
            .ty
            .pointee_size(self.pointer)
            .is_some_and(|size| size != 0)
            && self.alone(member, |other| std::ptr::eq(other, member)))
        .then(|| member.ty.clone())
    }

    /// The type of the address of the structure that `structure` holds by value at
    /// `offset`, where it is the only one there and shares its bytes with no other member.
    fn address(&self, structure: &str, offset: i64) -> Option<CType> {
        let mut held = self
            .embedded
            .iter()
            .filter(|member| member.structure == structure && member.offset == offset);
        let member = held.next()?;
        let ty = CType::pointer_to(member.ty.clone());
        (held.next().is_none()
            && self.structures.contains_key(structure)
            && self.defines(&ty)
            && self.alone(member, |other| {
                other
                    .name
                    .strip_prefix(&member.name)
                    .is_some_and(|path| path.starts_with('.'))
            }))
        .then_some(ty)
    }
}

/// Where the pointer a variable holds is held as well.
enum HeldAt<'ir> {
    Register(RegisterIndex),
    /// In memory, at this address.
    Memory(&'ir Expr),
    /// As the address of a structure another holds.
    Address(&'ir Expr),
}

impl<'ir> HeldAt<'ir> {
    /// Where the pointer `bits` wide that `value` reads is.
    fn by(value: &'ir Expr, bits: u8) -> Option<Self> {
        match value {
            Expr::Load { addr, width, .. } if *width * 8 == bits => Some(HeldAt::Memory(addr)),
            Expr::Reg { index, width } if holds_pointer(*width, bits) => {
                Some(HeldAt::Register(*index))
            }
            Expr::Bin { .. } => Some(HeldAt::Address(value)),
            _ => None,
        }
    }
}

/// The variables holding the pointer a declared slot or member holds: those stored to
/// it whole, those loaded from it whole, and their whole copies, each with the slot's
/// or the member's type. So are those holding the address of a structure that another
/// holds by value. A variable of several definitions takes a type only where each of them
/// gives it that type or null, as it may hold another thing after each. The structure a
/// member is in is known from the type of a parameter, or of another such variable. One
/// that two types reach has neither.
pub(crate) fn declared_variables(
    ir: &FunctionIr,
    slots: &BTreeMap<i64, CType>,
) -> FxHashMap<RegisterIndex, CType> {
    if slots.is_empty() && ir.types.members.is_empty() {
        return FxHashMap::default();
    }
    let bits = pointer_bits(ir.isa);
    let mut pointers = DeclaredPointers::of(ir, slots);
    let typed = pointers.variables.clone();
    let definitions = vlk_ir::ir::def_use::Definitions::new(&ir.code.blocks);
    let source = |(block, position): (usize, usize)| {
        let StmtKind::Assign { dest, value, .. } = &ir.code.blocks[block].stmts[position].kind
        else {
            return None;
        };
        holds_pointer(dest.width, bits)
            .then(|| HeldAt::by(value, bits))
            .flatten()
    };
    let null = |(block, position): (usize, usize)| {
        matches!(
            &ir.code.blocks[block].stmts[position].kind,
            StmtKind::Assign {
                value: Expr::Const(0, _),
                ..
            }
        )
    };
    let open = |variable: RegisterIndex| {
        let definitions = definitions.of(variable);
        variable >= vlk_ir::ir::VARIABLE_BASE
            && !typed.contains_key(&variable)
            && (definitions.len() == 1
                || definitions
                    .iter()
                    .all(|at| null(*at) || source(*at).is_some()))
    };
    let mut links: Vec<(RegisterIndex, HeldAt<'_>)> = Vec::new();
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        match &stmt.kind {
            StmtKind::Assign { dest, value, .. } if holds_pointer(dest.width, bits) => {
                if let Some(place) = HeldAt::by(value, bits) {
                    if let HeldAt::Register(from) = place
                        && open(from)
                    {
                        links.push((from, HeldAt::Register(dest.index)));
                    }
                    if open(dest.index) {
                        links.push((dest.index, place));
                    }
                }
            }
            StmtKind::Store {
                addr,
                value: Expr::Reg { index, width },
                width: stored,
                ..
            } if holds_pointer(*width, bits) && *stored * 8 == bits && open(*index) => {
                links.push((*index, HeldAt::Memory(addr)));
            }
            _ => {}
        }
    }
    loop {
        pointers.settle(&links);
        let unsettled: FxHashSet<RegisterIndex> = links
            .iter()
            .map(|(variable, _)| *variable)
            .filter(|variable| {
                let definitions = definitions.of(*variable);
                definitions.len() > 1
                    && matches!(pointers.variables.get(variable), Some(Some(_)))
                    && !definitions.iter().all(|at| {
                        null(*at)
                            || source(*at).is_some_and(|place| {
                                pointers.at(&place) == pointers.register(*variable)
                            })
                    })
            })
            .collect();
        if unsettled.is_empty() {
            break;
        }
        // What their types gave other variables goes with them.
        links.retain(|(variable, _)| !unsettled.contains(variable));
        pointers.variables.clone_from(&typed);
    }
    pointers
        .variables
        .into_iter()
        .filter_map(|(variable, ty)| Some((variable, ty?)))
        .collect()
}

/// The type of each frame slot that holds a pointer to a recovered structure, by the
/// address naming the slot.
pub(crate) fn slot_pointers(ir: &FunctionIr) -> FxHashMap<Expr, CType> {
    if ir.types.slot_types.is_empty() {
        return FxHashMap::default();
    }
    let frame = FrameSlots::of(ir);
    frame
        .places
        .iter()
        .filter_map(|(addr, slot)| Some((addr.clone(), ir.types.slot_types.get(slot)?.clone())))
        .collect()
}
