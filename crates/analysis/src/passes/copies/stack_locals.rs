use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;

use vlk_ir::ir::cfg::{Cfg, Forward, Place, common, forward, opaque, visit};
use vlk_ir::ir::def_use::Definitions;
use vlk_ir::ir::frame::{Address, VolatileSlots};
use vlk_ir::ir::memory::{MayWrite, may_write};
use vlk_ir::ir::visit::{collect_reads, statement_reads_register, statement_writes_register};
use vlk_ir::ir::{Expr, FunctionIr, RegRef, Stmt, StmtKind, VARIABLE_BASE};
use vlk_types::types::CType;

use crate::passes::memory::Moves;

/// Uses an integer stack variable in place of the register copied into it,
/// only when every read sees the same complete value in the slot. The
/// registers in `declared` stay: the printed declarations give their values.
pub fn fold_stack_locals(ir: &mut FunctionIr, declared: &FxHashSet<RegisterIndex>) -> bool {
    crate::observer::checked("passes::copies::fold_stack_locals", ir, |ir| {
        unchecked(ir, declared)
    })
}

/// A register set once and stored whole to a stack variable.
struct Local {
    dest: RegRef,
    set: Place,
    store: Place,
    /// The load of the variable.
    load: Expr,
}

/// The locals whose variable holds what their register does.
struct Held<'a> {
    locals: &'a [Local],
    stores: FxHashMap<Place, usize>,
}

impl Forward for Held<'_> {
    type State = FxHashSet<usize>;

    fn step(&mut self, held: &mut FxHashSet<usize>, at: Place, stmt: &Stmt) {
        held.retain(|local| {
            let local = &self.locals[*local];
            !changes(stmt, local.dest.index, &local.load)
        });
        held.extend(self.stores.get(&at));
    }

    fn join(&self, held: &mut FxHashSet<usize>, other: &FxHashSet<usize>, _: usize) -> bool {
        common(held, other)
    }
}

/// Whether [`fold_stack_locals`] has a variable to try.
pub(super) fn any(ir: &FunctionIr, declared: &FxHashSet<RegisterIndex>) -> bool {
    !locals(ir, declared).is_empty()
}

fn unchecked(ir: &mut FunctionIr, declared: &FxHashSet<RegisterIndex>) -> bool {
    let locals = locals(ir, declared);
    if locals.is_empty() {
        return false;
    }
    let moves = Moves::of(ir);
    let stores = locals
        .iter()
        .enumerate()
        .map(|(local, Local { store, .. })| (*store, local))
        .collect();
    let mut held = Held {
        locals: &locals,
        stores,
    };
    let entries = forward(
        &mut held,
        &ir.code.blocks,
        &Cfg::of(ir),
        [(0, FxHashSet::default())],
    );
    let mut readers: Vec<Vec<Place>> = vec![Vec::new(); locals.len()];
    let mut differs: FxHashSet<usize> = FxHashSet::default();
    let of: FxHashMap<RegisterIndex, usize> = locals
        .iter()
        .enumerate()
        .map(|(local, Local { dest, .. })| (dest.index, local))
        .collect();
    let read = |stmt: &Stmt| -> Vec<usize> {
        vlk_ir::ir::visit::statement_reads(stmt)
            .iter()
            .filter_map(|register| of.get(register).copied())
            .collect()
    };
    visit(&mut held, &ir.code.blocks, &entries, |held, place, stmt| {
        for local in read(stmt) {
            if locals[local].store == place {
                continue;
            }
            readers[local].push(place);
            if !held.contains(&local) {
                differs.insert(local);
            }
        }
    });
    // Code no path reaches has no known variables.
    for (block, entry) in ir.code.blocks.iter().zip(&entries) {
        if entry.is_none() {
            differs.extend(block.stmts.iter().flat_map(&read));
        }
    }
    let mut gone: FxHashSet<Place> = FxHashSet::default();
    // What the values moved to their stores read, which `readers` does not tell.
    let mut moved: FxHashSet<RegisterIndex> = FxHashSet::default();
    for (number, local) in locals.iter().enumerate() {
        if !differs.contains(&number)
            && !moved.contains(&local.dest.index)
            && fold(ir, local, &readers[number], &moves)
        {
            gone.insert(local.set);
            if let StmtKind::Store { value, .. } = &at(ir, local.store).kind {
                collect_reads(value, &mut moved);
            }
        }
    }
    crate::passes::dce::remove(ir, |place| gone.contains(&place));
    !gone.is_empty()
}

fn at(ir: &FunctionIr, place: Place) -> &Stmt {
    &ir.code.blocks[place.block].stmts[place.position]
}

/// Stores the value of `local` where its register was stored, and loads it in `readers`.
/// Changes nothing where a statement cannot take the one or the other.
fn fold(ir: &mut FunctionIr, local: &Local, readers: &[Place], moves: &Moves) -> bool {
    let StmtKind::Assign { value, .. } = &at(ir, local.set).kind else {
        return false;
    };
    let value = super::truncated(value, local.dest.width);
    let mut sources = FxHashSet::default();
    collect_reads(&value, &mut sources);
    let between =
        &ir.code.blocks[local.set.block].stmts[local.set.position + 1..local.store.position];
    if between.iter().any(|stmt| {
        !moves.past(&value, stmt)
            || sources
                .iter()
                .any(|source| statement_writes_register(stmt, *source))
    }) {
        return false;
    }
    let mut replaced = Vec::with_capacity(readers.len());
    for &reader in readers {
        let mut stmt = at(ir, reader).clone();
        if !super::substitute(&mut stmt, local.dest, &local.load) {
            return false;
        }
        replaced.push((reader, stmt));
    }
    for (Place { block, position }, stmt) in replaced {
        ir.code.blocks[block].stmts[position] = stmt;
    }
    let Place { block, position } = local.store;
    if let StmtKind::Store { value: stored, .. } = &mut ir.code.blocks[block].stmts[position].kind {
        *stored = value;
    }
    true
}

fn locals(ir: &FunctionIr, declared: &FxHashSet<RegisterIndex>) -> Vec<Local> {
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    if !crate::passes::memory::fixed_private_frame(ir, sp) || ir.code.blocks.iter().any(opaque) {
        return Vec::new();
    }
    let types = std::cell::OnceCell::new();
    let definitions = std::cell::OnceCell::new();
    let mut locals = Vec::new();
    for (block, body) in ir.code.blocks.iter().enumerate() {
        for (position, stmt) in body.stmts.iter().enumerate() {
            let StmtKind::Assign { dest, value } = &stmt.kind else {
                continue;
            };
            if dest.index < VARIABLE_BASE || declared.contains(&dest.index) {
                continue;
            }
            let Some(store) = body.stmts[position + 1..]
                .iter()
                .position(|stmt| statement_reads_register(stmt, dest.index))
                .map(|after| position + 1 + after)
            else {
                continue;
            };
            let StmtKind::Store {
                addr,
                value: stored,
                width,
            } = &body.stmts[store].kind
            else {
                continue;
            };
            let bits = u32::from(*width) * 8;
            let whole = matches!(stored, Expr::Reg { index, width: read }
                if *index == dest.index && u32::from(*read) >= bits)
                && matches!(width, 1 | 2 | 4 | 8)
                && bits <= u32::from(dest.width)
                && crate::ssa::ranges::of(&super::truncated(value, dest.width)).hi
                    <= vlk_ir::ir::semantics::mask(bits);
            let integer = || {
                if ir.frame.debug_locals.is_empty() {
                    let types = types.get_or_init(|| crate::types::variables::types(ir));
                    matches!(types.get(&dest.index), Some(CType::Int { .. }))
                        && !crate::passes::read_once::floats(value)
                } else {
                    declared_integer(ir, addr, *width, sp)
                }
            };
            let once = || {
                let definitions = definitions.get_or_init(|| Definitions::new(&ir.code.blocks));
                definitions.of(dest.index).len() == 1
            };
            if !whole
                || !crate::passes::memory::private_address(addr, *width, sp)
                || !once()
                || !integer()
            {
                continue;
            }
            locals.push(Local {
                dest: *dest,
                set: Place { block, position },
                store: Place {
                    block,
                    position: store,
                },
                load: Expr::Load {
                    addr: Box::new(addr.clone()),
                    width: *width,
                    signed: false,
                },
            });
        }
    }
    locals
}

/// Whether the program declares an integer of `width` bytes, and nothing else, at `addr`.
fn declared_integer(ir: &FunctionIr, addr: &Expr, width: u8, sp: RegisterIndex) -> bool {
    let slot = vlk_ir::ir::frame::frame_slot(addr, 0, sp);
    let volatile = VolatileSlots::of(ir);
    let end = |slot: i64, size: u64| i128::from(slot) + i128::from(size);
    ir.frame.debug_locals.iter().any(|local| {
        Some(local.slot) == slot
            && local.size == u64::from(width)
            && local
                .ty
                .integer()
                .is_some_and(|(bits, _)| bits == u32::from(width) * 8)
            && !volatile.hold(Address::stack(local.slot), width)
            && !local.ty.is_bool()
            && !ir.frame.debug_locals.iter().any(|other| {
                !std::ptr::eq(local, other)
                    && i128::from(other.slot) < end(local.slot, local.size)
                    && i128::from(local.slot) < end(other.slot, other.size)
            })
    })
}

/// Whether `stmt` may change `register` or what `load` reads.
fn changes(stmt: &Stmt, register: RegisterIndex, load: &Expr) -> bool {
    statement_writes_register(stmt, register)
        || match may_write(stmt) {
            MayWrite::Bytes(addr, width) => {
                crate::passes::memory::split_offset(addr)
                    .1
                    .checked_add(i64::from(width))
                    .is_none()
                    || !crate::passes::memory::loads_avoid(load, addr, width)
            }
            MayWrite::Anything => true,
            MayWrite::Nothing => false,
        }
}
