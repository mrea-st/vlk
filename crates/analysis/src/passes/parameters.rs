//! A function that needs an argument after a call copies it to a callee-saved register
//! or spills it, and copies it back to pass it on. In the pseudo-C the parameter holds
//! its value all along, so those copies go.

use rustc_hash::{FxHashMap, FxHashSet};

use super::copies::left_by_call;
use vlk_arch::arch::stack_pointer;
use vlk_ir::ir::semantics::{operand_width, width};
use vlk_ir::ir::{BinOp, Expr, FunctionIr, Stmt, VARIABLE_BASE};

pub fn fold_saved_parameters(ir: &mut FunctionIr) {
    super::checked(
        "passes::parameters::drop_unused_parameter_outputs",
        ir,
        drop_unused_parameter_outputs,
    );
    super::checked("passes::parameters::fold_parameter_copies", ir, |ir| {
        let params: Vec<u16> = ir.params.iter().map(|param| param.index).collect();
        for param in params {
            fold_parameter_copies(ir, param, IntegerTypes::Exact);
        }
    });
    let held = parameter_variables(ir).len();
    super::checked("passes::parameters::keep_entry_values", ir, |ir| {
        let params: Vec<u16> = ir.params.iter().map(|param| param.index).collect();
        for param in params {
            keep_entry_value(ir, param);
        }
    });
    // A value computed from a parameter before a call may now be read where
    // it is used after the call.
    if parameter_variables(ir).len() > held {
        super::read_once::fold_values_read_once(ir);
    }
}

fn drop_unused_parameter_outputs(ir: &mut FunctionIr) {
    let params: FxHashSet<u16> = ir
        .params
        .iter()
        .filter(|param| {
            param.ty.is_pointer() || param.ty.integer().is_some() || param.ty.precision().is_some()
        })
        .map(|param| param.index)
        .collect();
    if !ir.landing_pads.is_empty() || ir.blocks.iter().any(vlk_ir::ir::cfg::opaque) {
        return;
    }
    let exits = vlk_ir::ir::cfg::live_out(ir);
    for (block, mut live) in ir.blocks.iter_mut().zip(exits) {
        for stmt in block.stmts.iter_mut().rev() {
            let (writes, reads) = vlk_ir::ir::visit::statement_registers(stmt);
            // An unused result in an argument register does not overwrite the
            // C parameter.
            if let Stmt::Call { outputs, .. } = stmt {
                outputs.retain(|output| {
                    output.dest.width != 64
                        || output.dest.index != output.register
                        || !params.contains(&output.dest.index)
                        || live.contains(&output.dest.index)
                });
            }
            for written in writes {
                live.remove(&written);
            }
            live.extend(reads);
        }
    }
}

#[derive(Clone, Copy)]
enum IntegerTypes {
    Exact,
    SameWidth,
}

/// Try copies with a different integer sign; the renderer checks conversion costs.
pub fn integer_copy_candidate(ir: &FunctionIr) -> Option<FunctionIr> {
    if ir.params.iter().any(|param| {
        matches!(&param.ty, vlk_types::types::CType::Named(name)
            if name.split_whitespace().any(|word| word == "volatile"))
    }) {
        return None;
    }
    let params: Vec<u16> = ir
        .params
        .iter()
        .filter_map(|param| {
            let Some((bits, signed)) = param.ty.integer() else {
                return None;
            };
            ir.value_types
                .values()
                .any(|ty| ty.integer() == Some((bits, !signed)))
                .then_some(param.index)
        })
        .collect();
    if params.is_empty() {
        return None;
    }
    let mut candidate = ir.clone();
    let before: usize = ir.blocks.iter().map(|block| block.stmts.len()).sum();
    super::checked(
        "passes::parameters::integer_copy_candidate",
        &mut candidate,
        |candidate| {
            for param in params {
                fold_parameter_copies(candidate, param, IntegerTypes::SameWidth);
            }
        },
    );
    let after: usize = candidate.blocks.iter().map(|block| block.stmts.len()).sum();
    (after < before).then_some(candidate)
}

/// Reuse an integer parameter after its only read initializes a mutable copy.
pub fn mutable_copy_candidate(ir: &FunctionIr) -> Option<FunctionIr> {
    if !ir.landing_pads.is_empty()
        || ir.blocks.iter().any(vlk_ir::ir::cfg::opaque)
        || ir
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .any(|stmt| matches!(stmt, Stmt::Call { .. } | Stmt::Machine { .. }))
    {
        return None;
    }
    let Some(entry) = ir.blocks.first() else {
        return None;
    };
    if vlk_ir::ir::cfg::all_successors(ir)
        .iter()
        .any(|next| next.contains(&0))
    {
        return None;
    }
    let types = crate::analysis::variables::types(ir);
    for (position, stmt) in entry.stmts.iter().enumerate() {
        let Stmt::Assign {
            dest,
            value: Expr::Reg {
                index: source,
                width,
            },
            ..
        } = stmt
        else {
            continue;
        };
        let Some(param) = ir.params.iter().find(|param| param.index == *source) else {
            continue;
        };
        let Some((bits, _)) = param.ty.integer() else {
            continue;
        };
        if dest.index < VARIABLE_BASE
            || !matches!(bits, 32 | 64)
            || u32::from(dest.width) != bits
            || u32::from(*width) < bits
            || types
                .get(&dest.index)
                .and_then(|ty| ty.integer())
                .map(|(bits, _)| bits)
                != Some(bits)
            || matches!(types.get(&dest.index), Some(vlk_types::types::CType::Named(name))
                if name.split_whitespace().any(|word| word == "volatile"))
            || matches!(&param.ty, vlk_types::types::CType::Named(name)
                if name.split_whitespace().any(|word| matches!(word, "volatile" | "bool" | "_Bool")))
        {
            continue;
        }
        let mut valid = true;
        let mut modified = false;
        for (block, body) in ir.blocks.iter().enumerate() {
            for (at, stmt) in body.stmts.iter().enumerate() {
                if block == 0 && at == position {
                    continue;
                }
                let (writes, reads) = vlk_ir::ir::visit::statement_registers(stmt);
                modified |= writes.contains(&dest.index);
                if writes.contains(source)
                    || reads.contains(source)
                    || (block == 0
                        && at < position
                        && (writes.contains(&dest.index) || reads.contains(&dest.index)))
                    || (writes.contains(&dest.index)
                        && !matches!(stmt, Stmt::Assign { dest: other, .. } if other.width == dest.width))
                {
                    valid = false;
                }
            }
        }
        if !valid || !modified {
            continue;
        }
        let mut candidate = ir.clone();
        let renamed = FxHashMap::from_iter([(dest.index, *source)]);
        super::checked(
            "passes::parameters::mutable_copy_candidate",
            &mut candidate,
            |candidate| {
                candidate.blocks[0].stmts.remove(position);
                for stmt in candidate
                    .blocks
                    .iter_mut()
                    .flat_map(|block| &mut block.stmts)
                {
                    super::coalesce::rename(stmt, &renamed);
                }
            },
        );
        return Some(candidate);
    }
    None
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Source {
    Register(u16),
    Slot(u64),
}

fn slot_accesses(ir: &FunctionIr, slot_of: &impl Fn(&Expr) -> Option<u64>) -> Vec<(u64, u8, bool)> {
    fn loads(expr: &Expr, slot_of: &impl Fn(&Expr) -> Option<u64>, out: &mut Vec<(u64, u8, bool)>) {
        if let Expr::Load { addr, width, .. } = expr
            && let Some(slot) = slot_of(addr)
        {
            out.push((slot, *width, false));
        }
        for child in vlk_ir::ir::visit::children(expr) {
            loads(child, slot_of, out);
        }
    }
    let mut accesses: Vec<(u64, u8, bool)> = Vec::new();
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        if let Stmt::Store { addr, width, .. } = stmt
            && let Some(slot) = slot_of(addr)
        {
            accesses.push((slot, *width, true));
        }
        for operand in stmt.operands() {
            loads(operand, slot_of, &mut accesses);
        }
    }
    accesses
}

fn fold_parameter_copies(ir: &mut FunctionIr, param: u16, integer_types: IntegerTypes) {
    let sp = stack_pointer(ir.isa);
    let atomics = ir
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(crate::passes::memory::memory_ordering_barrier);
    let private_frame = crate::passes::memory::fixed_private_frame(ir, sp);
    // A slot whose address the code uses for anything but its own loads and
    // stores may change unseen, and a call of unknown arguments may read one
    // as an argument, so then only registers count.
    let slots = stack_only_as_slots(ir, sp)
        && !ir
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .any(|stmt| matches!(stmt, Stmt::Call { args: None, .. }));
    let spill_range = crate::passes::memory::spill_range(ir);
    let slot_of = |addr: &Expr| match addr {
        _ if !slots
            || !crate::passes::frame_slots::checked_frame_slot(addr, 0, sp).is_some_and(
                |offset| crate::passes::memory::private_slot(offset, 1, spill_range),
            )
            || (atomics
                && (!private_frame || !crate::passes::memory::private_address(addr, 8, sp))) =>
        {
            None
        }
        Expr::Reg { index, .. } if *index == sp => Some(0),
        Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
        } => match (lhs.as_ref(), rhs.as_ref()) {
            (Expr::Reg { index, .. }, Expr::Const(offset)) if *index == sp => Some(*offset),
            _ => None,
        },
        _ => None,
    };
    // A 32-bit parameter is copied in its 32-bit register.
    let narrow = ir
        .params
        .iter()
        .any(|held| held.index == param && held.ty.integer().is_some_and(|(bits, _)| bits == 32));
    let small_spill = ir
        .params
        .iter()
        .find(|held| held.index == param)
        .and_then(|held| {
            held.ty.integer().and_then(|(bits, _)| match bits {
                8 | 16 => Some((bits / 8) as u8),
                _ => None,
            })
        });
    let source_of = |value: &Expr| match value {
        Expr::Reg { index, width: 64 } => Some(Source::Register(*index)),
        Expr::Reg { index, width: 32 } if narrow => Some(Source::Register(*index)),
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
        } if narrow && matches!(rhs.as_ref(), Expr::Const(0xffff_ffff)) => match lhs.as_ref() {
            Expr::Reg {
                index,
                width: 32 | 64,
            } => Some(Source::Register(*index)),
            _ => None,
        },
        Expr::Load { addr, width: 8, .. } => slot_of(addr).map(Source::Slot),
        Expr::Load { addr, width: 4, .. } if narrow => slot_of(addr).map(Source::Slot),
        _ => None,
    };
    // What each register and slot is given; `None` for anything but a copy.
    // A register a call before in the block left changed holds what the call
    // left there, such as a further result, not what it held on entry.
    let before_call = |stmts: &[Stmt], source: Option<Source>| {
        source.filter(|source| match source {
            Source::Register(index) => !left_by_call(stmts, *index),
            Source::Slot(_) => true,
        })
    };
    let mut defined: FxHashMap<Source, Vec<Option<Source>>> = FxHashMap::default();
    let mut given_wide: FxHashSet<u16> = FxHashSet::default();
    // The narrowest store to each slot: a wider load reads bytes it left.
    let mut stored: FxHashMap<u64, u8> = FxHashMap::default();
    for block in &ir.blocks {
        for (position, stmt) in block.stmts.iter().enumerate() {
            let earlier = &block.stmts[..position];
            match stmt {
                Stmt::Assign { dest, value, .. } => {
                    let zero_extended = dest.width == 32
                        || matches!(
                            value,
                            Expr::Reg { width: 32, .. }
                                | Expr::Load {
                                    width: 4,
                                    signed: false,
                                    ..
                                }
                                | Expr::Bin { op: BinOp::And, .. }
                        );
                    if !zero_extended {
                        given_wide.insert(dest.index);
                    }
                    defined
                        .entry(Source::Register(dest.index))
                        .or_default()
                        .push(before_call(
                            earlier,
                            source_of(value)
                                .filter(|_| dest.width == 64 || (narrow && dest.width == 32)),
                        ))
                }
                Stmt::Store {
                    addr, value, width, ..
                } => {
                    if let Some(slot) = slot_of(addr) {
                        defined
                            .entry(Source::Slot(slot))
                            .or_default()
                            .push(before_call(
                                earlier,
                                match value {
                                    Expr::Reg { index, width: 64 } if *width == 8 => {
                                        Some(Source::Register(*index))
                                    }
                                    // Unoptimized code spills a 32-bit parameter
                                    // as its 32-bit register.
                                    Expr::Reg {
                                        index,
                                        width: 32 | 64,
                                    } if narrow && *width == 4 => Some(Source::Register(*index)),
                                    Expr::Reg {
                                        index,
                                        width: 32 | 64,
                                    } if small_spill == Some(*width) && *index == param => {
                                        Some(Source::Register(*index))
                                    }
                                    _ => None,
                                },
                            ));
                        let narrowest = stored.entry(slot).or_insert(*width);
                        *narrowest = (*narrowest).min(*width);
                        // A narrower store over part of a slot changes it too.
                        if *width != 8 && !(narrow && *width == 4) && small_spill != Some(*width) {
                            defined.entry(Source::Slot(slot)).or_default().push(None);
                        }
                    }
                }
                Stmt::Machine { outputs, .. } => {
                    for output in outputs {
                        defined
                            .entry(Source::Register(output.index))
                            .or_default()
                            .push(None);
                    }
                }
                Stmt::Call { .. } => {
                    for output in stmt.call_outputs() {
                        defined
                            .entry(Source::Register(output.dest.index))
                            .or_default()
                            .push(None);
                    }
                }
                _ => {}
            }
        }
    }
    // A slot read wider than its narrowest store, or touched at another
    // offset among its bytes, holds more than the value stored there.
    let accesses = slot_accesses(ir, &slot_of);
    let mixed = |slot: u64| {
        let narrowest = stored.get(&slot).copied().unwrap_or(8);
        let extent = accesses
            .iter()
            .filter(|(at, _, _)| *at == slot)
            .map(|(_, width, _)| u64::from(*width))
            .max()
            .unwrap_or(8);
        let start = slot as i64;
        let Some(end) = start.checked_add(extent as i64) else {
            return true;
        };
        accesses.iter().any(|(at, width, store)| {
            if *at == slot {
                !store && *width > narrowest
            } else {
                let other = *at as i64;
                let Some(other_end) = other.checked_add(i64::from(*width)) else {
                    return true;
                };
                other < end && start < other_end
            }
        })
    };
    // Incoming storage already holds a value independent of a later spill.
    let separate_input = |slot: u64| {
        let extent = accesses
            .iter()
            .filter(|(at, _, _)| *at == slot)
            .map(|(_, width, _)| i64::from(*width))
            .max()
            .unwrap_or(0);
        let start = slot as i64;
        let Some(end) = start.checked_add(extent).filter(|_| {
            extent > 0
                && u8::try_from(extent).is_ok_and(|width| {
                    crate::passes::memory::private_slot(start, width, spill_range)
                })
        }) else {
            return false;
        };
        ir.stack_params.iter().all(|param| {
            let Some(size) = i64::try_from(param.size).ok().filter(|size| *size > 0) else {
                return false;
            };
            let Some(input_end) = param.offset.checked_add(size) else {
                return false;
            };
            end <= param.offset || input_end <= start
        })
    };
    let origin = Source::Register(param);
    // A variable that already holds the parameter's entry value is the
    // parameter too, and the variable a fold reads after a change.
    let entry_held = parameter_variables(ir)
        .into_iter()
        .find_map(|(variable, held)| (held == param).then_some(variable));
    let is_origin = |source: Source| {
        source == origin || entry_held.is_some_and(|held| source == Source::Register(held))
    };
    let parameter_integer = ir
        .params
        .iter()
        .find(|held| held.index == param)
        .and_then(|held| held.ty.integer());
    let mut aliases: FxHashSet<Source> = FxHashSet::default();
    loop {
        let before = aliases.len();
        for (place, sources) in &defined {
            let renamable = match place {
                Source::Register(index) => {
                    *index >= VARIABLE_BASE
                        && Some(*index) != entry_held
                        && ir.value_types.get(index).is_none_or(|ty| {
                            let integer = ty.integer();
                            integer.is_none()
                                || integer == parameter_integer
                                || (matches!(integer_types, IntegerTypes::SameWidth)
                                    && integer.map(|(bits, _)| bits)
                                        == parameter_integer.map(|(bits, _)| bits)
                                    && !matches!(ty, vlk_types::types::CType::Named(name)
                                        if name.split_whitespace().any(|word| matches!(word, "volatile" | "bool" | "_Bool"))))
                        })
                }
                Source::Slot(slot) => !mixed(*slot) && separate_input(*slot),
            };
            if renamable
                && !aliases.contains(place)
                && sources.iter().all(|source| {
                    source.is_some_and(|source| is_origin(source) || aliases.contains(&source))
                })
            {
                aliases.insert(*place);
            }
        }
        if aliases.len() == before {
            break;
        }
    }
    if aliases.is_empty() {
        return;
    }
    // The parameter's register may only get one of them back.
    let restored_only = defined.get(&origin).is_none_or(|sources| {
        sources.iter().all(|source| {
            source.is_some_and(|source| is_origin(source) || aliases.contains(&source))
        })
    });
    if !restored_only {
        return;
    }
    // A load no wider than the slot's stores reads the parameter's low bytes.
    let held = |value: &Expr| match value {
        Expr::Load { addr, width, .. } => slot_of(addr).is_some_and(|slot| {
            aliases.contains(&Source::Slot(slot))
                && stored
                    .get(&slot)
                    .is_some_and(|narrowest| width <= narrowest)
        }),
        _ => source_of(value).is_some_and(|source| aliases.contains(&source)),
    };
    // A call may change the parameter's register, while the C parameter keeps
    // its value. A copy read where that may have happened reads a variable set
    // from the register on entry, which nothing else writes.
    let changed_on_entry = changed_on_entry(ir, param, Restores::FromEntry);
    let copy_read_after_change = ir
        .blocks
        .iter()
        .zip(&changed_on_entry)
        .any(|(block, entry)| {
            let mut changed = *entry;
            block.stmts.iter().any(|stmt| {
                let read = changed
                    && (vlk_ir::ir::visit::statement_reads(stmt)
                        .iter()
                        .any(|index| aliases.contains(&Source::Register(*index)))
                        || stmt.operands().into_iter().any(|expr| holds(expr, &held)));
                changed = changed_after(stmt, param, Restores::FromEntry, changed);
                read
            })
        });
    let holder = match entry_held {
        Some(held) => held,
        None if copy_read_after_change => {
            let Some(holder) = entry_variable(ir, param) else {
                return;
            };
            holder
        }
        None => param,
    };
    // The copies that hold only a narrow parameter's 32 bits: a register given
    // them, and whatever is copied from one, a slot stored from it included.
    let mut narrow_held: FxHashSet<Source> = aliases
        .iter()
        .copied()
        .filter(|alias| {
            narrow && matches!(alias, Source::Register(index) if !given_wide.contains(index))
        })
        .collect();
    loop {
        let before = narrow_held.len();
        for (place, sources) in &defined {
            if aliases.contains(place)
                && sources
                    .iter()
                    .flatten()
                    .any(|source| narrow_held.contains(source))
            {
                narrow_held.insert(*place);
            }
        }
        if narrow_held.len() == before {
            break;
        }
    }
    // Each alias read reads the parameter at the read's width, and one that
    // holds only a narrow parameter's 32 bits reads no more than them.
    let renames: FxHashMap<u16, u8> = aliases
        .iter()
        .filter_map(|alias| match alias {
            Source::Register(index) if narrow_held.contains(alias) => Some((*index, 32)),
            Source::Register(index) => Some((*index, 64)),
            Source::Slot(_) => None,
        })
        .collect();
    // A copy holding only 32 bits stands for its zero-extended value, but an
    // operation or a comparison it alone made wider narrows with it.
    let narrowing = ir.blocks.iter().flat_map(|block| &block.stmts).any(|stmt| {
        let mut renamed = stmt.clone();
        for expr in renamed.operands_mut() {
            read_as(expr, &renames, holder);
        }
        if let (Stmt::Brif { cond, lhs, rhs, .. }, Stmt::Brif { lhs: l, rhs: r, .. }) =
            (stmt, &renamed)
            && compares_otherwise(*cond, [lhs, rhs], [l, r])
        {
            return true;
        }
        stmt.operands()
            .into_iter()
            .zip(renamed.operands())
            .any(|(old, new)| {
                let low = match stmt {
                    Stmt::Assign { dest, .. } => dest.width <= 32,
                    Stmt::Store { value, width, .. } => *width <= 4 && std::ptr::eq(value, old),
                    _ => false,
                };
                narrows(old, new, low)
            })
    });
    if narrowing {
        return;
    }
    let narrow_slot = |load: &Expr| {
        matches!(load, Expr::Load { addr, .. }
            if slot_of(addr).is_some_and(|slot| narrow_held.contains(&Source::Slot(slot))))
    };
    // Where the register still holds the parameter, its reads read the
    // variable too, so that the parameter has one name.
    let entry_value = FxHashMap::from_iter([(param, holder)]);
    for (block, entry) in ir.blocks.iter_mut().zip(changed_on_entry) {
        let mut changed = entry;
        for stmt in &mut block.stmts {
            // The entry variable's own assignment keeps reading the register.
            let defines_holder = matches!(stmt, Stmt::Assign { dest, .. } if dest.index == holder && holder != param);
            if !changed && holder != param && !defines_holder {
                for expr in stmt.operands_mut() {
                    vlk_ir::ir::visit::rename_registers(expr, &entry_value);
                }
            }
            changed = changed_after(stmt, param, Restores::FromEntry, changed);
            for expr in stmt.operands_mut() {
                read_as(expr, &renames, holder);
            }
            replace_loads(stmt, &held, &narrow_slot, holder);
        }
        block.stmts.retain(|stmt| match stmt {
            Stmt::Assign { dest, .. } => {
                dest.index != param && !aliases.contains(&Source::Register(dest.index))
            }
            Stmt::Store { addr, .. } => {
                !slot_of(addr).is_some_and(|slot| aliases.contains(&Source::Slot(slot)))
            }
            _ => true,
        });
    }
    if holder != param && entry_held.is_none() {
        set_on_entry(ir, holder, param);
    }
}

/// A call or a write may change a parameter's register, while the C
/// parameter keeps its value. A variable set from the register before any
/// change and read where it may have happened reads it through a variable
/// set from the register on entry, which nothing else writes.
fn keep_entry_value(ir: &mut FunctionIr, param: u16) {
    if !ir
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| vlk_ir::ir::visit::statement_writes_register(stmt, param))
        || assigned(ir, param)
        || parameter_variables(ir).values().any(|held| *held == param)
    {
        return;
    }
    let changed_on_entry = changed_on_entry(ir, param, Restores::Other);
    let mut copies: FxHashSet<u16> = FxHashSet::default();
    for (block, entry) in ir.blocks.iter().zip(&changed_on_entry) {
        let mut changed = *entry;
        for stmt in &block.stmts {
            if let Stmt::Assign { dest, value, .. } = stmt
                && !changed
                && dest.index >= VARIABLE_BASE
                && holds(
                    value,
                    &|expr| matches!(expr, Expr::Reg { index, .. } if *index == param),
                )
            {
                copies.insert(dest.index);
            }
            changed = changed_after(stmt, param, Restores::Other, changed);
        }
    }
    let copy_read_after_change = ir
        .blocks
        .iter()
        .zip(&changed_on_entry)
        .any(|(block, entry)| {
            let mut changed = *entry;
            block.stmts.iter().any(|stmt| {
                let read = changed
                    && vlk_ir::ir::visit::statement_reads(stmt)
                        .iter()
                        .any(|index| copies.contains(index));
                changed = changed_after(stmt, param, Restores::Other, changed);
                read
            })
        });
    if !copy_read_after_change {
        return;
    }
    let Some(holder) = entry_variable(ir, param) else {
        return;
    };
    let entry_value = FxHashMap::from_iter([(param, holder)]);
    for (block, entry) in ir.blocks.iter_mut().zip(changed_on_entry) {
        let mut changed = entry;
        for stmt in &mut block.stmts {
            if !changed {
                for expr in stmt.operands_mut() {
                    vlk_ir::ir::visit::rename_registers(expr, &entry_value);
                }
            }
            changed = changed_after(stmt, param, Restores::Other, changed);
        }
    }
    set_on_entry(ir, holder, param);
}

fn set_on_entry(ir: &mut FunctionIr, holder: u16, param: u16) {
    ir.variable_registers.insert(holder, param);
    if let Some(ty) = ir
        .params
        .iter()
        .find(|held| held.index == param)
        .map(|held| held.ty.clone())
    {
        ir.value_types.insert(holder, ty);
    }
    ir.blocks[0].stmts.insert(
        0,
        Stmt::Assign {
            dest: vlk_ir::ir::RegRef {
                index: holder,
                width: 64,
            },
            value: Expr::reg(param, 64),
            at: None,
        },
    );
}

/// The variables that hold a parameter's value for its whole life, each with
/// the parameter's register: one of the register, set from it in the entry
/// block before any call, write of a parameter register or other read of
/// that register, and written nowhere else, of a register nothing assigns.
/// The C parameter is that variable.
pub fn parameter_variables(ir: &FunctionIr) -> FxHashMap<u16, u16> {
    let mut variables = FxHashMap::default();
    let Some(entry) = ir.blocks.first() else {
        return variables;
    };
    // A register read before the variable is set is read as itself there.
    let mut read: FxHashSet<u16> = FxHashSet::default();
    for stmt in &entry.stmts {
        if let Stmt::Assign {
            dest,
            value: Expr::Reg { index, width: 64 },
            ..
        } = stmt
            && dest.width == 64
            && !read.contains(index)
            && ir.variable_registers.get(&dest.index) == Some(index)
            && ir.params.iter().any(|param| param.index == *index)
            && !assigned(ir, *index)
            && ir
                .blocks
                .iter()
                .flat_map(|block| &block.stmts)
                .filter(|stmt| vlk_ir::ir::visit::statement_writes_register(stmt, dest.index))
                .count()
                == 1
        {
            variables.insert(dest.index, *index);
        } else if matches!(stmt, Stmt::Call { .. })
            || ir
                .params
                .iter()
                .any(|param| vlk_ir::ir::visit::statement_writes_register(stmt, param.index))
        {
            break;
        }
        read.extend(vlk_ir::ir::visit::statement_reads(stmt));
    }
    variables
}

/// Whether a statement gives `register` a value, as the C would show it: a
/// call that only may change it does not.
fn assigned(ir: &FunctionIr, register: u16) -> bool {
    ir.blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| match stmt {
            Stmt::Assign { dest, .. } => dest.index == register,
            Stmt::Machine { outputs, .. } => outputs.iter().any(|dest| dest.index == register),
            Stmt::Call { outputs, .. } => {
                outputs.iter().any(|output| output.dest.index == register)
            }
            _ => false,
        })
}

fn holds(expr: &Expr, held: &impl Fn(&Expr) -> bool) -> bool {
    held(expr)
        || vlk_ir::ir::visit::children(expr)
            .into_iter()
            .any(|child| holds(child, held))
}

/// What an assignment to a parameter's register puts there: in a fold, where
/// every assignment restores a copy, its entry value.
#[derive(Clone, Copy)]
enum Restores {
    FromEntry,
    Other,
}

/// Whether `register` may hold something other than its entry value after
/// `stmt`, given whether it may before.
fn changed_after(stmt: &Stmt, register: u16, restores: Restores, changed: bool) -> bool {
    match stmt {
        Stmt::Assign { dest, .. } if dest.index == register => {
            matches!(restores, Restores::Other)
        }
        _ => changed || vlk_ir::ir::visit::statement_writes_register(stmt, register),
    }
}

/// For each block, whether `register` may hold something other than its
/// entry value on some path into it.
fn changed_on_entry(ir: &FunctionIr, register: u16, restores: Restores) -> Vec<bool> {
    let successors = vlk_ir::ir::cfg::all_successors(ir);
    // What each block leaves, whatever it was given; `None` when it passes
    // on what it was given.
    let leaves: Vec<Option<bool>> = ir
        .blocks
        .iter()
        .map(|block| {
            block.stmts.iter().fold(None, |state, stmt| {
                let written = matches!(stmt, Stmt::Assign { dest, .. } if dest.index == register)
                    || vlk_ir::ir::visit::statement_writes_register(stmt, register);
                if written {
                    Some(changed_after(stmt, register, restores, false))
                } else {
                    state
                }
            })
        })
        .collect();
    let mut changed_on_entry = vec![false; ir.blocks.len()];
    let mut pending: Vec<usize> = (0..ir.blocks.len()).collect();
    while let Some(block) = pending.pop() {
        let changed = leaves[block].unwrap_or(changed_on_entry[block]);
        for &next in &successors[block] {
            if changed && !changed_on_entry[next] {
                changed_on_entry[next] = true;
                pending.push(next);
            }
        }
    }
    changed_on_entry
}

/// A variable for an integer or pointer parameter's entry value, when the
/// entry block runs once.
fn entry_variable(ir: &FunctionIr, param: u16) -> Option<u16> {
    let scalar = ir
        .params
        .iter()
        .find(|held| held.index == param)
        .is_some_and(|held| held.ty.is_pointer() || held.ty.integer().is_some());
    let entered_once = ir
        .blocks
        .first()
        .is_some_and(|entry| !vlk_ir::ir::cfg::predecessor_counts(ir).contains_key(&entry.start));
    unused_variable(ir).filter(|_| scalar && entered_once)
}

/// A variable register above every register the function uses, or `None`
/// when no index is left below the value registers.
fn unused_variable(ir: &FunctionIr) -> Option<u16> {
    let below_values = |register: &u16| *register < vlk_ir::ir::VALUE_BASE;
    let mut used = ir
        .params
        .iter()
        .map(|param| param.index)
        .chain(ir.variable_registers.keys().copied())
        .chain(ir.value_types.keys().copied())
        .filter(below_values)
        .max()
        .unwrap_or(0);
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        let (writes, reads) = vlk_ir::ir::visit::statement_registers(stmt);
        used = writes
            .into_iter()
            .chain(reads)
            .filter(below_values)
            .fold(used, u16::max);
    }
    let register = used.max(VARIABLE_BASE).checked_add(1)?;
    (register < vlk_ir::ir::VALUE_BASE).then_some(register)
}

/// Whether comparing `new` by `cond` may decide otherwise than comparing
/// `old`: at another width, unless the comparison has no sign and each operand
/// is a register, the same zero-extended value at either width, or a constant
/// of 32 bits.
fn compares_otherwise(cond: vlk_ir::ir::Cond, old: [&Expr; 2], new: [&Expr; 2]) -> bool {
    use vlk_ir::ir::Cond;
    if operand_width(old[0], old[1]) == operand_width(new[0], new[1]) {
        return false;
    }
    !matches!(
        cond,
        Cond::Eq | Cond::Ne | Cond::Cs | Cond::Cc | Cond::Hi | Cond::Ls
    ) || !old.iter().all(|operand| match operand {
        Expr::Reg { .. } => true,
        Expr::Const(value) => *value <= 0xffff_ffff,
        _ => false,
    })
}

/// Whether `new`, `old` with registers read narrower, may differ from it
/// where `low` says only its low 32 bits are used: an operation whose width
/// changes, unless its low bits depend only on its operands' low bits.
fn narrows(old: &Expr, new: &Expr, low: bool) -> bool {
    // Which of the low 32 bits of each operand decide those of the result, and
    // whether the result's low bits depend on no more.
    let (child_low, keeps_low): (fn(usize, bool) -> bool, bool) = match old {
        Expr::Reg { .. } | Expr::Const(_) => return false,
        Expr::Bin {
            op: BinOp::And,
            rhs,
            ..
        } if matches!(rhs.as_ref(), Expr::Const(mask) if *mask <= 0xffff_ffff) => {
            (|_, _| true, true)
        }
        Expr::Bin {
            op: BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::And | BinOp::Or | BinOp::Xor,
            ..
        } => (|_, low| low, true),
        Expr::Bin { op: BinOp::Shl, .. } => (|position, low| position == 0 && low, true),
        Expr::Select { cond, lhs, rhs, .. } => {
            let Expr::Select { lhs: l, rhs: r, .. } = new else {
                return true;
            };
            if compares_otherwise(*cond, [lhs, rhs], [l, r]) {
                return true;
            }
            (|position, low| position >= 2 && low, true)
        }
        Expr::SignExtend { width: 1..=4, .. } => (|_, _| true, false),
        _ => (|_, _| false, false),
    };
    if width(old) != width(new) && !(low && keeps_low) {
        return true;
    }
    vlk_ir::ir::visit::children(old)
        .into_iter()
        .zip(vlk_ir::ir::visit::children(new))
        .enumerate()
        .any(|(position, (old, new))| narrows(old, new, child_low(position, low)))
}

fn read_as(expr: &mut Expr, renames: &FxHashMap<u16, u8>, holder: u16) {
    if let Expr::Reg { index, width } = expr
        && let Some(widest) = renames.get(index)
    {
        *index = holder;
        *width = (*width).min(*widest);
    }
    for child in vlk_ir::ir::visit::children_mut(expr) {
        read_as(child, renames, holder);
    }
}

fn replace_loads(
    stmt: &mut Stmt,
    held: &impl Fn(&Expr) -> bool,
    narrow: &impl Fn(&Expr) -> bool,
    param: u16,
) {
    fn walk(
        expr: &mut Expr,
        held: &impl Fn(&Expr) -> bool,
        narrow: &impl Fn(&Expr) -> bool,
        param: u16,
    ) {
        if held(expr)
            && let Expr::Load { width, signed, .. } = expr
        {
            *expr = match (*width, *signed) {
                (8, _) if narrow(expr) => Expr::reg(param, 32),
                (8, _) => Expr::reg(param, 64),
                (width, false) => Expr::reg(param, width * 8),
                (width, true) => Expr::SignExtend {
                    value: Box::new(Expr::reg(param, width * 8)),
                    width,
                },
            };
            return;
        }
        for child in vlk_ir::ir::visit::children_mut(expr) {
            walk(child, held, narrow, param);
        }
    }
    for expr in stmt.operands_mut() {
        walk(expr, held, narrow, param);
    }
}

/// True when the stack pointer appears only as the whole address of a load
/// or store, or as such an address plus a constant.
fn stack_only_as_slots(ir: &FunctionIr, sp: u16) -> bool {
    fn stack_pointer_use_is_safe(expr: &Expr, sp: u16, address: bool) -> bool {
        match expr {
            Expr::Reg { index, .. } => *index != sp || address,
            Expr::Bin {
                op: BinOp::Add,
                lhs,
                rhs,
            } if address
                && matches!(lhs.as_ref(), Expr::Reg { index, .. } if *index == sp)
                && matches!(rhs.as_ref(), Expr::Const(_)) =>
            {
                true
            }
            Expr::Load { addr, .. } => stack_pointer_use_is_safe(addr, sp, true),
            list if vlk_ir::ir::va_list::is_list(list) => true,
            other => vlk_ir::ir::visit::children(other)
                .into_iter()
                .all(|child| stack_pointer_use_is_safe(child, sp, false)),
        }
    }
    ir.blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .all(|stmt| match stmt {
            Stmt::Store { addr, value, .. } => {
                stack_pointer_use_is_safe(addr, sp, true)
                    && stack_pointer_use_is_safe(value, sp, false)
            }
            Stmt::Assign { dest, value, .. } => {
                dest.index != sp && stack_pointer_use_is_safe(value, sp, false)
            }
            _ if vlk_ir::ir::va_list::is_list_access(stmt) => true,
            other => other
                .operands()
                .into_iter()
                .all(|expr| stack_pointer_use_is_safe(expr, sp, false)),
        })
}

#[cfg(test)]
mod tests;
