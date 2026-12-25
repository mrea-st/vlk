//! Keeps the setup of an argument list as the code has it until the list is looked for:
//! the saves of the argument registers, the fields and the steps they take.

use std::collections::{BTreeMap, BTreeSet};
use vlk_arch::arch::RegisterIndex;

use vlk_arch::arch::{stack_pointer, vector_half};
use vlk_ir::ir::cfg::{Cfg, Place};
use vlk_ir::ir::frame::{Address, Base, Frame, Rules, State, Value};
use vlk_ir::ir::visit::statement_loads;
use vlk_ir::ir::{Expr, FunctionIr, MachineInstruction, Stmt, StmtKind};

use vlk_ir::ir::frame::frame_address;

/// Bytes of the frame: where they start from the stack pointer on entry, and how many.
type Range = (i64, u8);

/// Puts [`MachineInstruction::Kept`] after what may save the argument registers and after
/// what may set a list up, and for a list also before each way out of the function.
pub(crate) fn keep(ir: &mut FunctionIr) {
    crate::observer::checked("passes::va_list::keep", ir, |ir| {
        let found = places(ir);
        insert(ir, found.unwrap_or_default());
    });
}

/// Takes out what [`keep`] put in, and says whether there was any.
pub(crate) fn release(ir: &mut FunctionIr) -> bool {
    let kept = ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(is_kept);
    if kept {
        crate::observer::checked("passes::va_list::release", ir, |ir| {
            for block in &mut ir.code.blocks {
                block.stmts.retain(|stmt| !is_kept(stmt));
            }
        });
    }
    kept
}

pub(crate) fn is_kept(stmt: &Stmt) -> bool {
    matches!(
        &stmt.kind,
        StmtKind::Machine {
            instruction: MachineInstruction::Kept { .. },
            ..
        }
    )
}

struct Stored {
    place: Place,
    range: Range,
    /// The argument register whose value on entry it stores.
    saved: Option<RegisterIndex>,
    /// Whether it stores where further arguments may start.
    starts: bool,
}

/// The ranges to keep, by the statement each goes before.
fn places(ir: &FunctionIr) -> Option<BTreeMap<(usize, usize), BTreeSet<Range>>> {
    let layout = ir.declaration.convention.variadic()?;
    let descriptor = layout.list.descriptor();
    let first = layout.incoming(0);
    let general = ir.declaration.convention.arguments();
    let floats = ir.declaration.convention.float_arguments();
    let takes_float = |register: RegisterIndex| {
        let high = vector_half(ir.isa, register) == Some(true);
        floats.contains(&(register - RegisterIndex::from(high)))
    };
    let cfg = Cfg::of(ir);
    let mut stores = Vec::new();
    // What reads a list ends its setup.
    let mut reads: Vec<(Place, Option<Range>)> = Vec::new();
    Frame::new(&ir.code.blocks, &cfg, Rules::of(ir)).visit(
        &ir.code.blocks,
        |state, place, stmt| {
            for (addr, bytes) in statement_loads(stmt) {
                match state.value(addr) {
                    Value::At(Address {
                        base: Base::Stack,
                        offset,
                    }) => reads.push((place, Some((offset, bytes)))),
                    at if at.may_point() => reads.push((place, None)),
                    _ => {}
                }
            }
            match &stmt.kind {
                StmtKind::Store {
                    addr, value, width, ..
                } if let Some(at) = state.stack(addr) => stores.push(Stored {
                    place,
                    range: (at, *width),
                    saved: entered(state, value)
                        .filter(|register| general.contains(register) || takes_float(*register)),
                    starts: *width == descriptor.pointer
                        && state
                            .stack(value)
                            .is_some_and(|value| value >= first && end((at, *width)) <= value),
                }),
                StmtKind::Call(_) => reads.push((place, None)),
                _ => {}
            }
        },
    );
    let mut found: BTreeMap<(usize, usize), BTreeSet<Range>> = BTreeMap::new();
    let mut put = |block: usize, position: usize, range: Range| {
        found.entry((block, position)).or_default().insert(range);
    };
    if layout.saves.is_some() {
        let tells =
            |register: RegisterIndex| general.last() == Some(&register) || takes_float(register);
        for saves in areas(&stores) {
            let end = saves.iter().map(|save| end(save.range)).max()?;
            let start = saves[0].range.0;
            let Ok(bytes) = u8::try_from(end - start) else {
                continue;
            };
            if !saves.iter().filter_map(|save| save.saved).any(tells) {
                continue;
            }
            let mut last: BTreeMap<usize, usize> = BTreeMap::new();
            for save in saves {
                let position = last.entry(save.place.block).or_default();
                *position = (*position).max(save.place.position);
            }
            for (block, position) in last {
                put(block, position + 1, (start, bytes));
            }
        }
    }
    let size = u8::try_from(descriptor.size).ok()?;
    for start in stores.iter().filter(|store| store.starts) {
        let list = (start.range.0 - descriptor.stack, size);
        let within = |place: Place| {
            place.block == start.place.block && place.position > start.place.position
        };
        let read = reads
            .iter()
            .filter(|(place, range)| {
                within(*place) && range.is_none_or(|range| overlap(range, list))
            })
            .map(|(place, _)| place.position)
            .min()
            .unwrap_or(usize::MAX);
        let set = stores
            .iter()
            .filter(|store| {
                within(store.place) && store.place.position < read && overlap(store.range, list)
            })
            .map(|store| store.place.position)
            .fold(start.place.position, usize::max);
        put(start.place.block, set + 1, list);
        let mut reached = cfg.after([start.place.block]);
        reached[start.place.block] = true;
        for (block, body) in ir.code.blocks.iter().enumerate() {
            if reached[block] && cfg.successors[block].is_empty() {
                let last = body.stmts.len().saturating_sub(1);
                let goes_on = matches!(
                    body.stmts.last().map(|stmt| &stmt.kind),
                    None | Some(StmtKind::Assign { .. } | StmtKind::Store { .. })
                );
                put(block, if goes_on { body.stmts.len() } else { last }, list);
            }
        }
    }
    Some(found)
}

fn end((start, bytes): Range) -> i64 {
    start.saturating_add(i64::from(bytes))
}

fn overlap(one: Range, other: Range) -> bool {
    one.0 < end(other) && other.0 < end(one)
}

/// The register whose value on entry `value` is.
fn entered(state: &State, value: &Expr) -> Option<RegisterIndex> {
    match state.value(value) {
        Value::At(Address {
            base: Base::Entry(register),
            offset: 0,
        }) => Some(register),
        _ => None,
    }
}

/// The saves in groups that leave no byte out between them.
fn areas(stores: &[Stored]) -> Vec<Vec<&Stored>> {
    let mut saves: Vec<&Stored> = stores
        .iter()
        .filter(|store| store.saved.is_some())
        .collect();
    saves.sort_by_key(|save| save.range);
    let mut areas: Vec<Vec<&Stored>> = Vec::new();
    let mut covered = i64::MIN;
    for save in saves {
        match areas.last_mut() {
            Some(area) if save.range.0 <= covered => area.push(save),
            _ => areas.push(vec![save]),
        }
        covered = covered.max(end(save.range));
    }
    areas
}

/// Puts each range before its statement, where the stack pointer tells its address.
fn insert(ir: &mut FunctionIr, places: BTreeMap<(usize, usize), BTreeSet<Range>>) {
    let sp = stack_pointer(ir.isa);
    let frame = Frame::of(ir);
    let mut found: Vec<((usize, usize), Vec<Stmt>)> = Vec::new();
    for ((block, position), ranges) in places {
        let Some(mut state) = frame.entry(block).cloned() else {
            continue;
        };
        for (position, stmt) in ir.code.blocks[block].stmts[..position].iter().enumerate() {
            state.step(Place { block, position }, stmt);
        }
        let Some(moved) = state.displacement() else {
            continue;
        };
        let kept = ranges
            .into_iter()
            .map(|(start, bytes)| {
                Stmt::machine(
                    MachineInstruction::Kept { bytes },
                    vec![frame_address(sp, start - moved)],
                    Vec::new(),
                )
            })
            .collect();
        found.push(((block, position), kept));
    }
    for ((block, position), kept) in found.into_iter().rev() {
        ir.code.blocks[block].stmts.splice(position..position, kept);
    }
}

#[cfg(test)]
mod tests;
