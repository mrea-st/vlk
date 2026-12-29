//! The saves of argument registers that start a variadic function (`SysV` floats only when
//! al is nonzero).

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;

use vlk_ir::ir::frame::{Address, Base, Value};
use vlk_ir::ir::visit::low_word;
use vlk_ir::ir::{BinOp, Block, Cond, Expr, FunctionIr, Stmt, StmtKind, cfg};
use vlk_types::types::Convention;

pub struct RegisterSaves {
    pub unnamed: Vec<RegisterIndex>,
    /// The saved floating-point argument registers that hold no parameter,
    /// where the analysis would otherwise take them for ones.
    pub unnamed_floats: Vec<RegisterIndex>,
    pub stores: Vec<(usize, usize)>,
    /// Whether the floating-point argument registers are saved.
    pub floats: bool,
    pub guard: bool,
}

/// The bytes of the frame in which `ir` saves registers for its variable arguments, from
/// start to end, past the stack pointer's value on entry: a list may point to the end and
/// count down.
pub fn save_areas(ir: &FunctionIr) -> Vec<(i64, i64)> {
    let Some(saves) = register_saves(ir) else {
        return Vec::new();
    };
    let mut slots = Vec::new();
    vlk_ir::ir::frame::Frame::of(ir).visit(&ir.code.blocks, |state, at, stmt| {
        if saves.stores.contains(&(at.block, at.position))
            && let StmtKind::Store { addr, width, .. } = &stmt.kind
            && let Some(start) = state.stack(addr)
            && let Some(end) = start.checked_add(i64::from(*width))
        {
            slots.push((start, end));
        }
    });
    slots.sort_unstable();
    let mut areas: Vec<(i64, i64)> = Vec::new();
    for (start, end) in slots {
        match areas.last_mut() {
            Some(area) if start <= area.1 => area.1 = area.1.max(end),
            _ => areas.push((start, end)),
        }
    }
    areas
}

pub fn register_saves(ir: &FunctionIr) -> Option<RegisterSaves> {
    if ir.code.blocks.is_empty() {
        return None;
    }
    match ir.declaration.convention {
        // The unnamed registers are read nowhere else: they hold no parameter.
        Convention::SysV | Convention::Aapcs64 | Convention::AppleArm64 => {
            sysv_saves(ir).filter(|saves| !read_elsewhere(ir, &saves.stores, &saves.unnamed))
        }
        Convention::PowerPc => powerpc_saves(ir),
        convention => pointer_saves(ir, convention.variadic()?.joined_saves()?),
    }
}

/// The saves, whether or not other code reads the registers too.
fn sysv_saves(ir: &FunctionIr) -> Option<RegisterSaves> {
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let index = |start: u64| ir.code.blocks.iter().position(|block| block.start == start);
    // SysV skips the floating-point saves, which come next, when al is zero.
    let guard = match ir.code.blocks[0].stmts.last() {
        Some(Stmt {
            kind:
                StmtKind::Brif {
                    cond: Cond::Eq,
                    lhs:
                        Expr::Bin {
                            op: BinOp::And,
                            lhs,
                            rhs,
                            ..
                        },
                    rhs: Expr::Const(0, _),
                    target,
                    ..
                },
            ..
        }) if ir.declaration.convention == Convention::SysV
            && matches!(rhs.as_ref(), Expr::Const(0xff, _))
            && low_byte_on_entry(&ir.code.blocks[0].stmts, lhs) == Some(vlk_arch::arch::RETURN) =>
        {
            let slot = index(*target)?;
            Some(slot)
        }
        _ => None,
    };
    let float_saves_block = if guard.is_some() { 1 } else { 0 };
    let blocks: Vec<usize> = match guard {
        Some(2) => vec![0, 1, 2],
        Some(_) => return None,
        None => vec![0],
    };
    let mut stores: Vec<(usize, usize)> = Vec::new();
    let mut saved: Vec<(RegisterIndex, u64)> = Vec::new();
    let mut written: FxHashSet<RegisterIndex> = FxHashSet::default();
    for &block in &blocks {
        for (position, stmt) in ir.code.blocks[block].stmts.iter().enumerate() {
            if let StmtKind::Store {
                addr,
                value: Expr::Reg { index, width: 64 },
                width: 8,
                ..
            } = &stmt.kind
                && let Some(offset) = slot(addr, sp)
                && !written.contains(index)
            {
                saved.push((*index, offset));
                stores.push((block, position));
            }
            written.extend(vlk_ir::ir::visit::statement_writes(stmt));
        }
    }
    let offset_of = |register: RegisterIndex| {
        saved
            .iter()
            .find(|(saved, _)| *saved == register)
            .map(|(_, offset)| *offset)
    };
    let arguments = ir.declaration.convention.arguments();
    let floats = ir.declaration.convention.float_arguments();
    let saves_floats = floats
        .iter()
        .any(|register| offset_of(*register).is_some() || offset_of(register + 1).is_some());
    let first = if saves_floats {
        if ir.declaration.convention == Convention::SysV && guard.is_none() {
            return None;
        }
        // Every floating-point argument register, both halves, 16 bytes apart.
        let float_base = offset_of(floats[0])?;
        // The integer registers past the named ones, each 8 bytes past the one
        // before, up to the last. A named one may be kept elsewhere, as are all where the
        // named ones fill the registers, before the floats.
        let last = arguments.len() - 1;
        let end = offset_of(arguments[last]);
        let filled = ir.declaration.convention == Convention::SysV
            && end != Some(float_base.wrapping_sub(8));
        let first = if filled {
            arguments.len()
        } else {
            (0..=last)
                .rev()
                .take_while(|&position| {
                    offset_of(arguments[position])
                        == end.map(|end| end.wrapping_sub(8 * (last - position) as u64))
                })
                .last()?
        };
        let whole = (0u64..).zip(floats).all(|(position, register)| {
            let low = float_base.wrapping_add(16 * position);
            offset_of(*register) == Some(low)
                && offset_of(register + 1) == Some(low.wrapping_add(8))
        });
        if !whole {
            return None;
        }
        first
    } else if guard.is_none() {
        // Code that reads no floating-point argument saves none. The list it
        // sets up tells the saves from spills.
        let (named, area) =
            counted_list(ir, &|register, offset| offset_of(register) == Some(offset)).or_else(
                || {
                    // The parameters of a function known to be variadic are named.
                    let named = ir
                        .declaration
                        .params
                        .iter()
                        .filter(|param| arguments.contains(&param.index))
                        .count();
                    let first =
                        offset_of(*arguments.get(named).filter(|_| ir.declaration.variadic)?)?;
                    Some((named, first.wrapping_sub(8 * named as u64)))
                },
            )?;
        let place = |register: RegisterIndex| {
            let position = arguments
                .iter()
                .position(|argument| *argument == register)?;
            Some(area.wrapping_add(8 * position as u64))
        };
        stores.retain(|(block, position)| {
            matches!(&ir.code.blocks[*block].stmts[*position].kind,
                StmtKind::Store { addr, value: Expr::Reg { index, .. }, .. }
                    if slot(addr, sp) == place(*index))
        });
        named
    } else {
        return None;
    };
    if first == 0 {
        return None;
    }
    let unnamed: Vec<RegisterIndex> = arguments[first..].to_vec();
    let mut keep: FxHashSet<RegisterIndex> = unnamed.iter().copied().collect();
    for register in floats {
        keep.insert(*register);
        keep.insert(register + 1);
    }
    stores.retain(|(block, position)| {
        matches!(&ir.code.blocks[*block].stmts[*position].kind,
            StmtKind::Store { value: Expr::Reg { index, .. }, .. } if keep.contains(index))
    });
    // SysV's floating-point block holds nothing but their saves.
    if guard.is_some()
        && stores
            .iter()
            .filter(|(block, _)| *block == float_saves_block)
            .count()
            != ir.code.blocks[float_saves_block]
                .stmts
                .iter()
                .filter(|stmt| !crate::passes::va_list::is_kept(stmt))
                .count()
    {
        return None;
    }
    // The named ones come first, and something other than its save reads each.
    let named = |register: &RegisterIndex| read_elsewhere(ir, &stores, &[*register, register + 1]);
    let unnamed_floats = if saves_floats {
        let named = floats.iter().rposition(named).map_or(0, |last| last + 1);
        floats[named..].to_vec()
    } else {
        Vec::new()
    };
    Some(RegisterSaves {
        unnamed,
        unnamed_floats,
        stores,
        floats: saves_floats,
        guard: guard.is_some(),
    })
}

/// The register whose low byte on entry `expr` has after `stmts`, the first of
/// the function.
fn low_byte_on_entry(stmts: &[Stmt], expr: &Expr) -> Option<RegisterIndex> {
    match expr {
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } if matches!(rhs.as_ref(), Expr::Const(mask, _) if mask & 0xff == 0xff) => {
            low_byte_on_entry(stmts, lhs)
        }
        Expr::Reg { index, .. } => {
            let set = stmts
                .iter()
                .rposition(|stmt| vlk_ir::ir::visit::statement_writes_register(stmt, *index));
            match set.map(|set| (&stmts[..set], &stmts[set].kind)) {
                None => Some(*index),
                Some((before, StmtKind::Assign { value, .. })) => low_byte_on_entry(before, value),
                Some(_) => None,
            }
        }
        _ => None,
    }
}

/// The named integer arguments of a `va_start` in the code, by the register
/// count it gives its list, and where the save area would hold the first
/// argument register, when `saved` finds the first unnamed register there.
/// The AAPCS64 count is what is left of the area below its end, so there
/// every register up to the last must be saved.
fn counted_list(
    ir: &FunctionIr,
    saved: &dyn Fn(RegisterIndex, u64) -> bool,
) -> Option<(usize, u64)> {
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let arguments = ir.declaration.convention.arguments();
    let bytes = 8 * arguments.len() as u64;
    let (top, count) = match ir.declaration.convention {
        Convention::SysV => (16, 0),
        _ => (8, 24),
    };
    let stores = || {
        ir.code
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .filter_map(|stmt| match &stmt.kind {
                StmtKind::Store {
                    addr, value, width, ..
                } => Some((slot(addr, sp)?, value, *width)),
                _ => None,
            })
    };
    stores().find_map(|(at, value, _)| {
        let end = slot(value, sp)?;
        let list = at.wrapping_sub(top);
        stores().find_map(|(at, value, width)| {
            let Expr::Const(counts, _) = value else {
                return None;
            };
            if at != list.wrapping_add(count) || !matches!(width, 4 | 8) {
                return None;
            }
            let counts = if width == 8 && ir.big_endian {
                counts >> 32
            } else {
                *counts
            } as u32;
            let (taken, area) = match ir.declaration.convention {
                Convention::SysV => (u64::from(counts), end),
                _ => (
                    bytes.checked_add_signed(i64::from(counts as i32))?,
                    end.wrapping_sub(bytes),
                ),
            };
            let named = usize::try_from(taken / 8).ok()?;
            let kept = |position: usize| {
                saved(arguments[position], area.wrapping_add(8 * position as u64))
            };
            let confirmed = taken % 8 == 0
                && named < arguments.len()
                && match ir.declaration.convention {
                    Convention::SysV => kept(named),
                    _ => (named..arguments.len()).all(kept),
                };
            confirmed.then_some((named, area))
        })
    })
}

/// Whether a statement other than `stores` reads what one of `registers` holds on entry.
pub(crate) fn read_elsewhere(
    ir: &FunctionIr,
    stores: &[(usize, usize)],
    registers: &[RegisterIndex],
) -> bool {
    read_besides(&ir.code.blocks, &cfg::Cfg::of(ir), stores, registers)
}

/// As [`read_elsewhere`], for blocks not yet in a function.
pub(crate) fn read_besides(
    blocks: &[Block],
    cfg: &cfg::Cfg,
    stores: &[(usize, usize)],
    registers: &[RegisterIndex],
) -> bool {
    let mut unwritten = cfg::analysis(
        |held: &mut FxHashSet<RegisterIndex>, _, stmt| {
            vlk_ir::ir::visit::for_each_write(stmt, |register| {
                held.remove(&register);
            });
        },
        |held: &mut FxHashSet<RegisterIndex>, other: &FxHashSet<RegisterIndex>| {
            let before = held.len();
            held.extend(other);
            held.len() != before
        },
    );
    let entries = cfg::forward(
        &mut unwritten,
        blocks,
        cfg,
        [(0, registers.iter().copied().collect())],
    );
    let mut found = false;
    cfg::visit(&mut unwritten, blocks, &entries, |held, at, stmt| {
        found |= !stores.contains(&(at.block, at.position))
            && stmt.operands().into_iter().any(|operand| {
                let mut read = FxHashSet::default();
                vlk_ir::ir::visit::collect_reads(operand, &mut read);
                held.iter().any(|register| read.contains(register))
            });
    });
    found
}

/// Whether a statement uses the frame address at `offset` from the stack
/// pointer on entry for more than one access there, as `va_start` does with
/// that of the first saved argument.
pub(crate) fn address_taken(ir: &FunctionIr, offset: u64) -> bool {
    fn taken(expr: &Expr, offset: u64, sp: RegisterIndex) -> bool {
        match expr {
            Expr::Load { addr, .. } if slot(addr, sp).is_some() => false,
            expr => match slot(expr, sp) {
                Some(at) => at == offset,
                None => vlk_ir::ir::visit::children(expr)
                    .into_iter()
                    .any(|expr| taken(expr, offset, sp)),
            },
        }
    }
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    ir.code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| match stmt {
            Stmt {
                kind: StmtKind::Store { addr, value, .. },
                ..
            } => taken(value, offset, sp) || slot(addr, sp).is_none() && taken(addr, offset, sp),
            stmt => stmt
                .operands()
                .into_iter()
                .any(|expr| taken(expr, offset, sp)),
        })
}

/// The entry stores of the register arguments, from the first block, whose
/// register is not written before: each register with every frame offset it
/// is stored to with `width` bytes, whole or as its low part.
fn entry_saves(ir: &FunctionIr, width: u8) -> Vec<(RegisterIndex, u64, usize)> {
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let mut saves = Vec::new();
    let mut written: FxHashSet<RegisterIndex> = FxHashSet::default();
    for (position, stmt) in ir.code.blocks[0].stmts.iter().enumerate() {
        if let StmtKind::Store {
            addr,
            value: Expr::Reg {
                index,
                width: register,
            },
            width: stored,
            ..
        } = &stmt.kind
            && *stored == width
            && (*register == 64 || u32::from(*register) == 8 * u32::from(width))
            && let Some(offset) = slot(addr, sp)
            && !written.contains(index)
        {
            saves.push((*index, offset, position));
        }
        written.extend(vlk_ir::ir::visit::statement_writes(stmt));
    }
    saves
}

/// The 32-bit PowerPC `va_start` needs every argument register in its
/// register save area: r3 to r10 as words, then f1 to f8 as doubles, from an
/// address the function takes for the list. The named registers are saved
/// as well, so the unnamed ones are those past the last one read elsewhere.
fn powerpc_saves(ir: &FunctionIr) -> Option<RegisterSaves> {
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let arguments = ir.declaration.convention.arguments();
    let floats = ir.declaration.convention.float_arguments();
    let words = entry_saves(ir, 4);
    let doubles = entry_saves(ir, 8);
    let at = |saves: &[(RegisterIndex, u64, usize)], register: RegisterIndex, offset: u64| {
        saves
            .iter()
            .find(|(saved, place, _)| *saved == register && *place == offset)
            .map(|(_, _, position)| (0, *position))
    };
    let area = words
        .iter()
        .filter(|(register, _, _)| *register == arguments[0])
        .find_map(|(_, base, _)| {
            let mut stores = Vec::new();
            for (position, register) in arguments.iter().enumerate() {
                stores.push(at(
                    &words,
                    *register,
                    base.wrapping_add(4 * position as u64),
                )?);
            }
            for (position, register) in floats.iter().enumerate() {
                let offset = base.wrapping_add(32 + 8 * position as u64);
                stores.push(at(&doubles, *register, offset)?);
            }
            address_taken(ir, *base).then_some(stores)
        });
    let mut stores = area?;
    stores.sort_unstable();
    let unread = |registers: &'static [RegisterIndex]| {
        let first = (0..registers.len())
            .rev()
            .take_while(|position| !read_elsewhere(ir, &stores, &registers[*position..=*position]))
            .last()
            .unwrap_or(registers.len());
        &registers[first..]
    };
    // The parameters of a function known to be variadic are named, read or
    // not.
    let unnamed = unread(arguments);
    let named = unnamed
        .iter()
        .take_while(|register| {
            ir.declaration.variadic
                && ir
                    .declaration
                    .params
                    .iter()
                    .any(|param| param.index == **register)
        })
        .count();
    // The list starts past the named registers, read or not.
    let counted = stores.iter().find_map(|(block, position)| {
        match &ir.code.blocks[*block].stmts[*position].kind {
            StmtKind::Store {
                addr,
                value: Expr::Reg { index, .. },
                ..
            } if *index == arguments[0] => powerpc_count(ir, slot(addr, sp)?),
            _ => None,
        }
    });
    let unread_from = arguments.len() - unnamed.len();
    let named = named.max(
        counted
            .filter(|counted| *counted <= arguments.len())
            .map_or(0, |counted| counted.saturating_sub(unread_from)),
    );
    let unnamed = &unnamed[named..];
    if unnamed.is_empty() || unnamed.len() == arguments.len() {
        return None;
    }
    Some(RegisterSaves {
        unnamed: unnamed.to_vec(),
        unnamed_floats: unread(floats).to_vec(),
        stores,
        floats: true,
        guard: false,
    })
}

/// The count of general registers taken that the first block gives a list
/// whose register save area is at `area`: the first byte of the list, which
/// keeps the address of that area 8 bytes on.
fn powerpc_count(ir: &FunctionIr, area: u64) -> Option<usize> {
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    ir.code.blocks.iter().find_map(|block| {
        let list = block.stmts.iter().find_map(|stmt| match &stmt.kind {
            StmtKind::Store { addr, value, .. } if slot(value, sp) == Some(area) => {
                Some(slot(addr, sp)?.wrapping_sub(8))
            }
            _ => None,
        })?;
        block.stmts.iter().find_map(|stmt| match &stmt.kind {
            StmtKind::Store {
                addr,
                value: Expr::Const(count, _),
                width,
                ..
            } if slot(addr, sp) == Some(list) => {
                Some((count >> (8 * (u32::from(*width) - 1)) & 0xff) as usize)
            }
            _ => None,
        })
    })
}

/// A function whose list is a pointer into its argument save area stores
/// the registers past its named ones to their places there, and keeps the
/// address of the first. The named ones may be stored there too.
fn pointer_saves(ir: &FunctionIr, (area, word): (i64, u8)) -> Option<RegisterSaves> {
    let arguments = ir.declaration.convention.arguments();
    let saves = entry_saves(ir, word);
    let place = |position: usize| area.wrapping_add(i64::from(word) * position as i64) as u64;
    let at = |position: usize| {
        saves
            .iter()
            .find(|(register, offset, _)| {
                *register == arguments[position] && *offset == place(position)
            })
            .map(|(_, _, stmt)| (0, *stmt))
    };
    let first = (1..arguments.len()).find(|first| {
        (*first..arguments.len()).all(|position| at(position).is_some())
            && address_taken(ir, place(*first))
    })?;
    let mut stores: Vec<_> = (first..arguments.len()).filter_map(at).collect();
    stores.sort_unstable();
    let unnamed = arguments[first..].to_vec();
    if read_elsewhere(ir, &stores, &unnamed) {
        return None;
    }
    Some(RegisterSaves {
        unnamed,
        unnamed_floats: Vec::new(),
        stores,
        floats: false,
        guard: false,
    })
}

/// Where in the frame, which is settled, `addr` points: past the stack pointer on entry.
pub(crate) fn slot(addr: &Expr, sp: RegisterIndex) -> Option<u64> {
    vlk_ir::ir::frame::frame_slot(addr, 0, sp).map(|at| at as u64)
}

/// The register saves of `ir`, which from then on stores the registers themselves where it
/// saves some from copies, and reads a saved one from its save.
pub(crate) fn saves_made_direct(ir: &mut FunctionIr) -> Option<RegisterSaves> {
    register_saves(ir).or_else(|| {
        let first = with_saves_first(ir);
        let found = first.as_ref().and_then(register_saves);
        let (direct, saves) = match (first, found) {
            (Some(direct), Some(saves)) => (direct, saves),
            (first, _) => {
                let direct = with_saves_read(first.as_ref().unwrap_or(ir))?;
                let saves = register_saves(&direct)
                    .filter(|saves| super::va_list::takes_unmoved(&direct, saves))?;
                (direct, saves)
            }
        };
        *ir = direct;
        Some(saves)
    })
}

/// The function with what reads an unnamed register it has saved reading the save: code that
/// takes an argument from its list right away finds it in the register still. Without such a
/// list, the register holds a parameter.
fn with_saves_read(ir: &FunctionIr) -> Option<FunctionIr> {
    if ir.declaration.convention != Convention::SysV {
        return None;
    }
    let saves = sysv_saves(ir)?;
    let saved = |register: RegisterIndex| {
        saves.stores.iter().find_map(|(block, position)| {
            match &ir.code.blocks[*block].stmts[*position].kind {
                StmtKind::Store {
                    addr,
                    value: Expr::Reg { index, .. },
                    ..
                } if *index == register => Some(addr),
                _ => None,
            }
        })
    };
    let unnamed: Vec<(RegisterIndex, &Expr)> = (saves.unnamed.iter())
        .filter_map(|register| Some((*register, saved(*register)?)))
        .collect();
    let mut direct = ir.clone();
    vlk_ir::ir::frame::Frame::of(ir).edit(&mut direct.code.blocks, |state, stmt| {
        for (register, addr) in &unnamed {
            let on_entry = Value::At(Address {
                base: Base::Entry(*register),
                offset: 0,
            });
            let kept = (state.value(addr).in_frame())
                .is_some_and(|at| state.slot(at, 8) == Some(on_entry));
            if !kept || state.value(&Expr::reg(*register, 64)) != on_entry {
                continue;
            }
            for operand in stmt.operands_mut() {
                read_save(operand, *register, addr);
            }
        }
    });
    Some(direct)
}

fn read_save(expr: &mut Expr, register: RegisterIndex, addr: &Expr) {
    match expr {
        Expr::Reg { index, width } if *index == register => {
            *expr = Expr::Load {
                addr: Box::new(addr.clone()),
                width: *width / 8,
                signed: false,
            };
        }
        _ => {
            for child in vlk_ir::ir::visit::children_mut(expr) {
                read_save(child, register, addr);
            }
        }
    }
}

/// The function with what its first block saves of the argument registers stored first,
/// from the register itself: other code may come between the saves, and one that also
/// passes the argument on may save it from a copy. None when that changes nothing.
pub(crate) fn with_saves_first(ir: &FunctionIr) -> Option<FunctionIr> {
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    // The registers that hold an argument as it came in: which, and how many of its bits.
    let mut held: FxHashMap<RegisterIndex, (RegisterIndex, u8)> = ir
        .declaration
        .convention
        .arguments()
        .iter()
        .map(|register| (*register, (*register, 64)))
        .collect();
    // The bytes of the frame that what stays before the next save reads or writes.
    let mut touched: Vec<(i64, u8)> = Vec::new();
    // Where the saves are, each with the argument it saves.
    let mut saves: Vec<(usize, RegisterIndex)> = Vec::new();
    let mut found = false;
    for (position, stmt) in ir.code.blocks.first()?.stmts.iter().enumerate() {
        if let StmtKind::Store {
            addr, value, width, ..
        } = &stmt.kind
            && let Some(at) = slot(addr, sp)
            && let Expr::Reg { index, .. } = value
            && let Some((argument, bits)) = held.get(index)
            && *bits >= 8 * *width
            && touched
                .iter()
                .all(|range| vlk_ir::ir::frame::apart(*range, (at as i64, *width)))
        {
            found |= index != argument || position != saves.len();
            saves.push((position, *argument));
            continue;
        }
        let store = match &stmt.kind {
            StmtKind::Store { addr, width, .. } => Some((addr, *width)),
            StmtKind::Assign { .. } => None,
            _ => break,
        };
        let reached: Option<Vec<(i64, u8)>> = vlk_ir::ir::visit::statement_loads(stmt)
            .into_iter()
            .chain(store)
            .map(|(addr, width)| Some((slot(addr, sp)? as i64, width)))
            .collect();
        // No save can go before what may read or write any byte.
        let Some(reached) = reached else { break };
        touched.extend(reached);
        if let StmtKind::Assign { dest, value, .. } = &stmt.kind {
            let word = low_word(value);
            let copy = match word {
                Expr::Reg { index, width } => held.get(index).map(|(argument, bits)| {
                    let whole = if word == value { *width } else { 32 };
                    (*argument, dest.width.min(whole).min(*bits))
                }),
                _ => None,
            };
            held.remove(&dest.index);
            held.extend(copy.map(|copy| (dest.index, copy)));
        }
    }
    if !found {
        return None;
    }
    let mut direct = ir.clone();
    let stmts = &mut direct.code.blocks[0].stmts;
    for (to, (from, argument)) in saves.into_iter().enumerate() {
        if let StmtKind::Store {
            value: Expr::Reg { index, .. },
            ..
        } = &mut stmts[from].kind
        {
            *index = argument;
        }
        stmts[to..=from].rotate_right(1);
    }
    Some(direct)
}
