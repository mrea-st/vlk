//! A variadic function saves argument registers on entry (`SysV` floats only when
//! al is nonzero); those past its named parameters are no parameters, and the
//! pseudo-C reads `...` for them.

use rustc_hash::{FxHashMap, FxHashSet};

use vlk_ir::ir::cfg;
use vlk_ir::ir::frame::{Address, Base, Frame, Value};
use vlk_ir::ir::memory::split_offset;
use vlk_ir::ir::visit::low_word;
use vlk_ir::ir::{BinOp, Call, Cond, Expr, FunctionIr, Stmt, StmtKind};
use vlk_types::types::Convention;

pub struct RegisterSaves {
    pub unnamed: Vec<u16>,
    /// The saved floating-point argument registers that hold no parameter,
    /// where the analysis would otherwise take them for ones.
    pub unnamed_floats: Vec<u16>,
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
    vlk_ir::ir::frame::Frame::of(ir).visit(&ir.blocks, |state, at, stmt| {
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
    if ir.blocks.is_empty() {
        return None;
    }
    match ir.convention {
        Convention::SysV | Convention::Aapcs64 | Convention::AppleArm64 => sysv_saves(ir),
        Convention::PowerPc => powerpc_saves(ir),
        convention => pointer_saves(ir, convention.variadic()?.joined_saves()?),
    }
}

fn sysv_saves(ir: &FunctionIr) -> Option<RegisterSaves> {
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let index = |start: u64| ir.blocks.iter().position(|block| block.start == start);
    // SysV skips the floating-point saves, which come next, when al is zero.
    let guard = match ir.blocks[0].stmts.last() {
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
        }) if ir.convention == Convention::SysV
            && matches!(rhs.as_ref(), Expr::Const(0xff, _))
            && low_byte_on_entry(&ir.blocks[0].stmts, lhs) == Some(vlk_arch::arch::RETURN) =>
        {
            let Some(slot) = index(*target) else {
                return None;
            };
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
    let mut saved: Vec<(u16, u64)> = Vec::new();
    let mut written: FxHashSet<u16> = FxHashSet::default();
    for &block in &blocks {
        for (position, stmt) in ir.blocks[block].stmts.iter().enumerate() {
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
    let offset_of = |register: u16| {
        saved
            .iter()
            .find(|(saved, _)| *saved == register)
            .map(|(_, offset)| *offset)
    };
    let arguments = ir.convention.arguments();
    let floats = ir.convention.float_arguments();
    let saves_floats = floats
        .iter()
        .any(|register| offset_of(*register).is_some() || offset_of(register + 1).is_some());
    let first = if saves_floats {
        if ir.convention == Convention::SysV && guard.is_none() {
            return None;
        }
        // The integer registers past the named ones, each 8 bytes past the one
        // before, up to the last. A named one may be kept elsewhere.
        let last = arguments.len() - 1;
        let end = offset_of(arguments[last])?;
        let first = (0..=last)
            .rev()
            .take_while(|&position| {
                offset_of(arguments[position])
                    == Some(end.wrapping_sub(8 * (last - position) as u64))
            })
            .last()?;
        // Every floating-point argument register, both halves, 16 bytes apart.
        let float_base = offset_of(floats[0])?;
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
                        .params
                        .iter()
                        .filter(|param| arguments.contains(&param.index))
                        .count();
                    let first = offset_of(*arguments.get(named).filter(|_| ir.variadic)?)?;
                    Some((named, first.wrapping_sub(8 * named as u64)))
                },
            )?;
        let place = |register: u16| {
            let position = arguments
                .iter()
                .position(|argument| *argument == register)?;
            Some(area.wrapping_add(8 * position as u64))
        };
        stores.retain(|(block, position)| {
            matches!(&ir.blocks[*block].stmts[*position].kind,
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
    let unnamed: Vec<u16> = arguments[first..].to_vec();
    let mut keep: FxHashSet<u16> = unnamed.iter().copied().collect();
    for register in floats {
        keep.insert(*register);
        keep.insert(register + 1);
    }
    stores.retain(|(block, position)| {
        matches!(&ir.blocks[*block].stmts[*position].kind,
            StmtKind::Store { value: Expr::Reg { index, .. }, .. } if keep.contains(index))
    });
    // SysV's floating-point block holds nothing but their saves.
    if guard.is_some()
        && stores
            .iter()
            .filter(|(block, _)| *block == float_saves_block)
            .count()
            != ir.blocks[float_saves_block]
                .stmts
                .iter()
                .filter(|stmt| !crate::passes::va_list::is_kept(stmt))
                .count()
    {
        return None;
    }
    // The unnamed registers are read nowhere else: they hold no parameter.
    if read_elsewhere(ir, &stores, &unnamed) {
        return None;
    }
    Some(RegisterSaves {
        unnamed,
        unnamed_floats: Vec::new(),
        stores,
        floats: saves_floats,
        guard: guard.is_some(),
    })
}

/// The register whose low byte on entry `expr` has after `stmts`, the first of
/// the function.
fn low_byte_on_entry(stmts: &[Stmt], expr: &Expr) -> Option<u16> {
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
fn counted_list(ir: &FunctionIr, saved: &dyn Fn(u16, u64) -> bool) -> Option<(usize, u64)> {
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let arguments = ir.convention.arguments();
    let bytes = 8 * arguments.len() as u64;
    let (top, count) = match ir.convention {
        Convention::SysV => (16, 0),
        _ => (8, 24),
    };
    let stores = || {
        ir.blocks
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
            let (taken, area) = match ir.convention {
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
                && match ir.convention {
                    Convention::SysV => kept(named),
                    _ => (named..arguments.len()).all(kept),
                };
            confirmed.then_some((named, area))
        })
    })
}

/// Whether a statement other than `stores` reads what one of `registers` holds on entry.
fn read_elsewhere(ir: &FunctionIr, stores: &[(usize, usize)], registers: &[u16]) -> bool {
    let mut unwritten = cfg::analysis(
        |held: &mut FxHashSet<u16>, _, stmt| {
            vlk_ir::ir::visit::for_each_write(stmt, |register| {
                held.remove(&register);
            });
        },
        |held: &mut FxHashSet<u16>, other: &FxHashSet<u16>| {
            let before = held.len();
            held.extend(other);
            held.len() != before
        },
    );
    let entries = cfg::forward(
        &mut unwritten,
        &ir.blocks,
        &cfg::Cfg::of(ir),
        [(0, registers.iter().copied().collect())],
    );
    let mut found = false;
    cfg::visit(&mut unwritten, &ir.blocks, &entries, |held, at, stmt| {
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
fn address_taken(ir: &FunctionIr, offset: u64) -> bool {
    fn taken(expr: &Expr, offset: u64, sp: u16) -> bool {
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
    ir.blocks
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
fn entry_saves(ir: &FunctionIr, width: u8) -> Vec<(u16, u64, usize)> {
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let mut saves = Vec::new();
    let mut written: FxHashSet<u16> = FxHashSet::default();
    for (position, stmt) in ir.blocks[0].stmts.iter().enumerate() {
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
    let arguments = ir.convention.arguments();
    let floats = ir.convention.float_arguments();
    let words = entry_saves(ir, 4);
    let doubles = entry_saves(ir, 8);
    let at = |saves: &[(u16, u64, usize)], register: u16, offset: u64| {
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
    let unread = |registers: &'static [u16]| {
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
            ir.variadic && ir.params.iter().any(|param| param.index == **register)
        })
        .count();
    // The list starts past the named registers, read or not.
    let counted = stores.iter().find_map(|(block, position)| {
        match &ir.blocks[*block].stmts[*position].kind {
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
    ir.blocks.iter().find_map(|block| {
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
    let arguments = ir.convention.arguments();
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

/// The further arguments a function's code shows it takes.
#[derive(Default)]
pub(crate) struct Further {
    /// How many integer arguments it names before them, or zero where it
    /// takes none.
    pub from: u8,
    /// Whether it takes no integers among them from registers.
    pub skips_integers: bool,
    /// Whether it takes no floats at all from registers.
    pub skips_floats: bool,
}

impl Further {
    fn past(from: u8) -> Self {
        Self {
            from,
            ..Self::default()
        }
    }
}

/// What `blocks` show of the arguments past the named ones. `apple` is how
/// many argument registers a function of Apple arm64 reads, and whether it
/// reads arguments on the stack.
pub(crate) fn further_arguments(
    isa: vlk_base::target::Isa,
    big_endian: bool,
    apple: Option<(usize, bool)>,
    convention: Convention,
    blocks: &[vlk_ir::ir::Block],
    landing_pads: &[(u64, Vec<(u64, u64)>)],
) -> Further {
    let arguments = convention.arguments();
    // A System V function saves the vector registers in a block of its own.
    let entry = if convention == Convention::SysV { 3 } else { 1 };
    let stores_last = |block: &vlk_ir::ir::Block| {
        block.stmts.iter().any(|stmt| {
            matches!(&stmt.kind, StmtKind::Store { value: Expr::Reg { index, .. }, .. }
                if Some(index) == arguments.last())
        })
    };
    let on_stack = isa == vlk_base::target::Isa::I386 && convention.stack_arguments().is_some();
    if on_stack && !addresses_frame(isa, blocks) {
        return Further::default();
    }
    let apple = apple.filter(|_| addresses_frame(isa, blocks));
    if !(on_stack || apple.is_some() || blocks.iter().take(entry).any(stores_last)) {
        return Further::default();
    }
    let mut ir = FunctionIr::new(isa, convention, blocks.to_vec());
    ir.big_endian = big_endian;
    ir.landing_pads = landing_pads.to_vec();
    // Where the stack is in code that no path reaches is not known.
    let cfg = vlk_ir::ir::cfg::Cfg::new(&ir.blocks, &ir.landing_pads);
    for (block, reached) in ir.blocks.iter_mut().zip(cfg.reached()) {
        if !reached {
            block.stmts.clear();
        }
    }
    if let Some((read, _)) = apple
        && (read >= arguments.len() || !may_address_arguments(&ir))
    {
        return Further {
            from: 0,
            skips_integers: true,
            skips_floats: true,
        };
    }
    crate::passes::va_list::keep(&mut ir);
    crate::passes::frame_slots::settle(&mut ir);
    if on_stack {
        crate::passes::va_list::release(&mut ir);
        return Further::past(stack_arguments_from(&ir));
    }
    // A register written after its save is another value.
    let split = super::optimization::registers_to_split(&ir);
    crate::ssa::split_variables(&mut ir, &split);
    let sp = vlk_arch::arch::stack_pointer(isa);
    ir = crate::passes::va_list::with_frame_addresses(&ir, sp);
    crate::passes::va_list::release(&mut ir);
    if let Some(read) = apple {
        // The frame record is the first thing below the arguments. The frame
        // no longer holds it once it is settled.
        let link = vlk_arch::arch::link_register(isa);
        let record = blocks.iter().take(1).any(|block| {
            block.stmts.iter().any(|stmt| {
                matches!(&stmt.kind, StmtKind::Store { value: Expr::Reg { index, .. }, .. }
                    if Some(*index) == link)
            })
        });
        return Further {
            from: apple_arguments_from(&ir, read, record),
            skips_integers: true,
            skips_floats: true,
        };
    }
    let Some(saves) = saves_made_direct(&mut ir) else {
        return Further::default();
    };
    let (skips_integers, skips_floats) = skipped(&ir, &saves);
    Further {
        from: (arguments.len() - saves.unnamed.len()) as u8,
        skips_integers,
        skips_floats,
    }
}

/// Whether a function whose list counts integers and floats apart leaves
/// the count of each alone, and so takes none from a register.
fn skipped(ir: &FunctionIr, saves: &RegisterSaves) -> (bool, bool) {
    fn reads(expr: &Expr, list: i64, size: i64, sp: u16, found: &mut Vec<(i64, i64)>) {
        if let Expr::Load { addr, width, .. } = expr
            && let Some(at) = slot(addr, sp)
        {
            let at = (at as i64).wrapping_sub(list);
            found.push((at, at.saturating_add(i64::from(*width))));
            return;
        }
        // Whoever gets the address of the list may read all of it.
        if let Some(at) = slot(expr, sp) {
            if (0..size).contains(&(at as i64).wrapping_sub(list)) {
                found.push((0, size));
            }
            return;
        }
        for child in vlk_ir::ir::visit::children(expr) {
            reads(child, list, size, sp, found);
        }
    }
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let floats = ir.convention.float_arguments();
    let place = |register: u16| {
        saves.stores.iter().find_map(|(block, position)| {
            match &ir.blocks[*block].stmts[*position].kind {
                StmtKind::Store {
                    addr,
                    value: Expr::Reg { index, .. },
                    ..
                } if *index == register => slot(addr, sp),
                _ => None,
            }
        })
    };
    let integers = |word: u64| {
        let first = ir.convention.arguments().len() - saves.unnamed.len();
        Some(place(*saves.unnamed.first()?)?.wrapping_sub(word * first as u64))
    };
    // An address the list keeps, where it keeps it, where it counts each
    // kind, and its size.
    let (kept, at, counts, size) = match ir.convention {
        Convention::SysV => (integers(8), 16, [(0, 4), (4, 8)], 24),
        Convention::PowerPc => (integers(4), 8, [(0, 1), (1, 2)], 12),
        Convention::Aapcs64 => (
            place(floats[0]).map(|first| first.wrapping_add(16 * floats.len() as u64)),
            16,
            [(24, 28), (28, 32)],
            32,
        ),
        _ => return (false, false),
    };
    // What is not saved cannot be taken from the list.
    let unsaved = !saves.floats;
    let stmts = || ir.blocks.iter().flat_map(|block| &block.stmts);
    let mut lists = stmts().filter_map(|stmt| match &stmt.kind {
        StmtKind::Store { addr, value, .. } if kept.is_some() && slot(value, sp) == kept => {
            Some(slot(addr, sp).map(|slot| (slot as i64).wrapping_sub(at)))
        }
        _ => None,
    });
    let (Some(Some(list)), None) = (lists.next(), lists.next()) else {
        return (false, unsaved && !read_elsewhere(ir, &saves.stores, floats));
    };
    // A count set again has moved past an argument, whether the code reads it
    // from the list or knows it.
    let mut found: Vec<(i64, i64)> = counts
        .into_iter()
        .filter(|(start, end)| {
            let sets = stmts().filter(|stmt| {
                matches!(&stmt.kind, StmtKind::Store { addr, width, .. }
                if slot(addr, sp).is_some_and(|at| {
                    let at = (at as i64).wrapping_sub(list);
                    at < *end && at.saturating_add(i64::from(*width)) > *start
                }))
            });
            sets.count() > 1
        })
        .collect();
    // What such a call reads is not known.
    let calls = stmts().any(|stmt| matches!(&stmt.kind, StmtKind::Call(Call { args: None, .. })));
    for stmt in stmts() {
        match stmt {
            // What reads the register reads the address.
            Stmt {
                kind: StmtKind::Assign { value, .. },
                ..
            } if !calls && slot(value, sp).is_some() => {}
            Stmt {
                kind: StmtKind::Store { addr, value, .. },
                ..
            } => {
                let at = slot(addr, sp);
                if at.is_none() {
                    reads(addr, list, size, sp, &mut found);
                }
                // What `va_start` keeps in the list are addresses too.
                let started = |at: u64| (0..size).contains(&(at as i64).wrapping_sub(list));
                if !(at.is_some_and(started) && slot(value, sp).is_some()) {
                    reads(value, list, size, sp, &mut found);
                }
            }
            stmt => {
                for operand in stmt.operands() {
                    reads(operand, list, size, sp, &mut found);
                }
            }
        }
    }
    let mut skipped =
        counts.map(|(start, end)| !found.iter().any(|(from, to)| *from < end && *to > start));
    // Code that knows the count of the arguments taken reads their place without it.
    let uncounted = skipped == [true, true];
    if ir.convention == Convention::Aapcs64 {
        for (skipped, top) in skipped.iter_mut().zip([8, 16]) {
            *skipped &= !found.iter().any(|(from, _)| *from == top);
        }
    } else {
        let area = list.wrapping_add(at) as u64;
        let mut places = Vec::new();
        for operand in stmts().flat_map(Stmt::operands) {
            places_past(operand, area, sp, &mut places);
        }
        let floats_from = match ir.convention {
            Convention::PowerPc => 32,
            _ => 48,
        };
        for place in places {
            match place {
                Some(offset) => skipped[usize::from(offset >= floats_from)] = false,
                None if uncounted => skipped = [false, false],
                None => {}
            }
        }
    }
    let [integers, passed] = skipped;
    (
        integers,
        (unsaved || passed) && !read_elsewhere(ir, &saves.stores, floats),
    )
}

/// How far past the address in the slot `area` each place is that `expr` computes from it,
/// where that is a constant.
fn places_past(expr: &Expr, area: u64, sp: u16, places: &mut Vec<Option<u64>>) {
    let kept =
        |expr: &Expr| matches!(expr, Expr::Load { addr, .. } if slot(addr, sp) == Some(area));
    match expr {
        Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
            ..
        } if kept(lhs) || kept(rhs) => {
            let ((Expr::Const(offset, _), _) | (_, Expr::Const(offset, _))) =
                (lhs.as_ref(), rhs.as_ref())
            else {
                return places.push(None);
            };
            places.push(Some(*offset));
        }
        expr if kept(expr) => places.push(None),
        expr => {
            for child in vlk_ir::ir::visit::children(expr) {
                places_past(child, area, sp, places);
            }
        }
    }
}

/// Where every argument is on the stack, the list is the address of the word
/// after the last named one, which the function does not read itself.
fn stack_arguments_from(ir: &FunctionIr) -> u8 {
    let registers = ir.convention.arguments().len();
    let Some(first) = ir.convention.stack_arguments() else {
        return 0;
    };
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let word = i64::from(vlk_arch::arch::pointer_bytes(ir.isa));
    let mut read = FxHashSet::default();
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        for operand in stmt.operands() {
            loaded_slots(operand, sp, &mut read);
        }
    }
    let place = |position: i64| (first + word * position) as u64;
    (1..=16)
        .find(|named| {
            address_taken(ir, place(*named))
                && (*named..32).all(|position| !read.contains(&place(position)))
        })
        .map_or(0, |named| (registers as i64 + named) as u8)
}

/// Apple passes every further argument on the stack, so a function that has
/// argument registers left takes the address of the first one there only for
/// a list. An array of a function that saves no return address may end
/// there too, but nothing goes past its end. One that reads arguments on the
/// stack, as `stacked` tells, may name those and leave a register unread, so
/// there only a list that moves on shows.
fn apple_arguments_from(ir: &FunctionIr, (read, stacked): (usize, bool), record: bool) -> u8 {
    let named = read.max(1);
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    if named >= ir.convention.arguments().len() {
        return 0;
    }
    let stmts = || ir.blocks.iter().flat_map(|block| &block.stmts);
    let kept = |value: &Expr| slot(value, sp).filter(|at| (*at as i64) >= 0);
    let taken = stmts().any(|stmt| match &stmt.kind {
        StmtKind::Store { value, .. } => kept(value).is_some_and(|at| record || at > 0),
        StmtKind::Call(Call { args, .. }) => {
            record && args.iter().flatten().any(|arg| kept(arg).is_some())
        }
        _ => false,
    });
    let mut slots: FxHashMap<u64, u64> = FxHashMap::default();
    let mut moved = false;
    for stmt in stmts() {
        if let StmtKind::Store { addr, value, .. } = &stmt.kind
            && let (Some(at), Some(held)) = (slot(addr, sp), kept(value))
        {
            moved |= *slots.entry(at).or_insert(held) != held;
        }
    }
    let from_list = |expr: &Expr| {
        matches!(expr, Expr::Load { addr, .. }
            if slot(addr, sp).is_some_and(|at| slots.contains_key(&at)))
    };
    let holders: FxHashSet<u16> = stmts()
        .filter_map(|stmt| match &stmt.kind {
            StmtKind::Assign { dest, value, .. } if from_list(value) => Some(dest.index),
            _ => None,
        })
        .collect();
    let past = |expr: &Expr| {
        matches!(expr, Expr::Bin { op: BinOp::Add, lhs, rhs, .. }
            if matches!(rhs.as_ref(), Expr::Const(past, _) if (*past as i64) > 0)
                && (from_list(lhs)
                    || matches!(lhs.as_ref(), Expr::Reg { index, .. } if holders.contains(index))))
    };
    let advances: FxHashSet<u16> = stmts()
        .filter_map(|stmt| match &stmt.kind {
            StmtKind::Assign { dest, value, .. } if past(value) => Some(dest.index),
            _ => None,
        })
        .collect();
    let advanced = moved
        || stmts().any(|stmt| {
            matches!(&stmt.kind, StmtKind::Store { addr, value, .. }
            if slot(addr, sp).is_some_and(|at| slots.contains_key(&at))
                && (past(value)
                    || matches!(value, Expr::Reg { index, .. } if advances.contains(index))))
        });
    if taken && !stacked || advanced {
        named as u8
    } else {
        0
    }
}

/// Whether the code may compute an address in the caller's part of the stack besides those it
/// loads and stores through and the stack pointer.
fn may_address_arguments(ir: &FunctionIr) -> bool {
    let frame = Frame::of(ir);
    if !crate::passes::frame_slots::followed(ir, &frame) {
        return true;
    }
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let mut found = false;
    frame.visit(&ir.blocks, |state, _, stmt| {
        let addresses = |value: &Expr| match state.value(value) {
            Value::At(Address {
                base: Base::Stack,
                offset,
            }) => offset >= 0,
            Value::At(Address { base, .. }) => matches!(base, Base::Moved { .. }),
            // A register that one statement alone sets to an address is known wherever it is
            // read, and no other is taken for one.
            Value::MayPoint | Value::Outside => false,
        };
        found |= match &stmt.kind {
            StmtKind::Assign { dest, value, .. } => dest.index != sp && addresses(value),
            StmtKind::Store { value, .. } => addresses(value),
            _ => stmt.operands().into_iter().any(addresses),
        };
    });
    found
}

/// Whether the code computes an address in the frame besides those of the
/// frame pointer and of what it loads and stores.
fn addresses_frame(isa: vlk_base::target::Isa, blocks: &[vlk_ir::ir::Block]) -> bool {
    let sp = vlk_arch::arch::stack_pointer(isa);
    let fp = vlk_arch::arch::frame_pointer(isa);
    blocks.iter().flat_map(|block| &block.stmts).any(|stmt| {
        let value = match &stmt.kind {
            StmtKind::Assign { dest, value, .. } if dest.index != sp && dest.index != fp => value,
            StmtKind::Store { value, .. } => value,
            _ => return false,
        };
        let value = low_word(value);
        let (base, offset) = split_offset(value);
        let Expr::Reg { index, .. } = low_word(base) else {
            return false;
        };
        // The frame pointer itself is stored to save it.
        *index == sp
            || *index == fp && (offset != 0 || matches!(&stmt.kind, StmtKind::Assign { .. }))
    })
}

fn loaded_slots(expr: &Expr, sp: u16, found: &mut FxHashSet<u64>) {
    if let Expr::Load { addr, .. } = expr {
        found.extend(slot(addr, sp));
    }
    for child in vlk_ir::ir::visit::children(expr) {
        loaded_slots(child, sp, found);
    }
}

/// The argument registers and stack words a call with `format` passes under
/// a MIPS convention, past `named` named ones, and the words left unset
/// before a value that takes two, which starts at an even word. Unnamed
/// floating-point values take integer words too. `None` where a conversion
/// of the format is unknown.
pub fn argument_words(
    convention: Convention,
    format: &str,
    named: usize,
) -> Option<(usize, Vec<usize>)> {
    let isa = if convention == Convention::N64 {
        vlk_base::target::Isa::Mips64
    } else {
        vlk_base::target::Isa::Mips32
    };
    let model = vlk_arch::arch::DataModel::of(isa, vlk_base::target::Format::Elf);
    let word = usize::from(model.pointer);
    let mut words = named;
    let mut skipped = Vec::new();
    for conversion in vlk_prototypes::prototypes::conversions(
        format,
        false,
        vlk_prototypes::prototypes::Dialect::Posix,
    )? {
        let taken = usize::from(conversion.width.bytes(model)).div_ceil(word);
        if taken == 2 && words % 2 == 1 {
            skipped.push(words);
            words += 1;
        }
        words += taken;
    }
    Some((words, skipped))
}

/// Where in the frame, which is settled, `addr` points: past the stack pointer on entry.
fn slot(addr: &Expr, sp: u16) -> Option<u64> {
    crate::passes::frame_slots::frame_slot(addr, 0, sp).map(|at| at as u64)
}

/// The register saves of `ir`, which stores the registers themselves from then on
/// where it saves some from copies.
fn saves_made_direct(ir: &mut FunctionIr) -> Option<RegisterSaves> {
    register_saves(ir).or_else(|| {
        let direct = with_saves_first(ir)?;
        let saves = register_saves(&direct)?;
        *ir = direct;
        Some(saves)
    })
}

/// The function with what its first block saves of the argument registers stored first,
/// from the register itself: other code may come between the saves, and one that also
/// passes the argument on may save it from a copy. None when that changes nothing.
pub(crate) fn with_saves_first(ir: &FunctionIr) -> Option<FunctionIr> {
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let mut direct = ir.clone();
    // The registers that hold an argument as it came in: which, and how many of its bits.
    let mut held: FxHashMap<u16, (u16, u8)> = ir
        .convention
        .arguments()
        .iter()
        .map(|register| (*register, (*register, 64)))
        .collect();
    // The bytes of the frame that what stays before the next save reads or writes; none
    // where that is not known.
    let mut touched = Some(Vec::new());
    let (mut saves, mut rest) = (Vec::new(), Vec::new());
    let mut found = false;
    for mut stmt in std::mem::take(&mut direct.blocks.first_mut()?.stmts) {
        if let StmtKind::Store {
            addr, value, width, ..
        } = &mut stmt.kind
            && let Some(at) = slot(addr, sp)
            && let Expr::Reg { index, .. } = value
            && let Some((argument, bits)) = held.get(index)
            && *bits >= 8 * *width
            && touched.as_ref().is_some_and(|touched: &Vec<(i64, u8)>| {
                let save = (at as i64, *width);
                touched
                    .iter()
                    .all(|range| crate::passes::frame_slots::apart(*range, save))
            })
        {
            found |= index != argument || !rest.is_empty();
            *index = *argument;
            saves.push(stmt);
            continue;
        }
        let mut touch = |addr: &Expr, width: u8| match (slot(addr, sp), &mut touched) {
            (Some(at), Some(touched)) => touched.push((at as i64, width)),
            _ => touched = None,
        };
        for (addr, width) in vlk_ir::ir::visit::statement_loads(&stmt) {
            touch(addr, width);
        }
        let mut copy = None;
        match &stmt.kind {
            StmtKind::Store { addr, width, .. } => touch(addr, *width),
            StmtKind::Assign { dest, value, .. } => {
                let word = low_word(value);
                if let Expr::Reg { index, width } = word
                    && let Some((argument, bits)) = held.get(index)
                {
                    let whole = if word == value { *width } else { 32 };
                    copy = Some((dest.index, (*argument, dest.width.min(whole).min(*bits))));
                }
            }
            _ => touched = None,
        }
        for register in vlk_ir::ir::visit::statement_writes(&stmt) {
            held.remove(&register);
        }
        held.extend(copy);
        rest.push(stmt);
    }
    saves.extend(rest);
    direct.blocks[0].stmts = saves;
    found.then_some(direct)
}

/// Whether the function at `callee` is one of the program that takes
/// further arguments.
pub(crate) fn of_program(program: &super::Program, callee: u64) -> bool {
    defined(program, callee) && super::summary::counted(program, callee) != 0
}

/// Whether the program itself defines the function at `addr`.
pub(crate) fn defined(program: &super::Program, addr: u64) -> bool {
    let function = program.image().functions.get(&addr);
    function.is_some_and(|function| !function.is_import_stub())
}

/// Marks a function that finds every further argument on the stack, and so
/// saves no register for them, by the address of the first one it keeps.
pub(crate) fn mark_stack_variadic(ir: &mut FunctionIr, program: &super::Program) {
    if !ir.variadic && matches!(ir.convention, Convention::AppleArm64 | Convention::Cdecl) {
        let from = super::summary::counted(program, ir.addr);
        if ir.convention == Convention::AppleArm64 {
            name_unread(ir, from);
        }
        // An argument the function takes from the list before it hands the list on is read
        // from its place on the stack, as one named there is, and gives the function the
        // registers before that place.
        let arguments = ir.convention.arguments();
        let named = &arguments[..from.min(arguments.len())];
        let read: FxHashSet<u16> = ir
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .flat_map(vlk_ir::ir::visit::statement_reads)
            .collect();
        let kept = |param: &vlk_types::types::Param| {
            let register = param.index;
            !arguments.contains(&register) || named.contains(&register) || read.contains(&register)
        };
        // A named argument may fill more than one place.
        let place = ir.convention.stack_slot_bytes();
        let end = ir.convention.pushed_by_call() + (from - named.len()) as i64 * place;
        let stacked = ir.stack_params.partition_point(|param| param.offset < end);
        let filled = ir.stack_params[..stacked]
            .last()
            .is_some_and(|param| param.offset + param.size as i64 > end - place);
        if from != 0
            && ir.params.iter().filter(|param| kept(param)).count() == named.len()
            && (from == named.len() || filled)
        {
            ir.params.retain(kept);
            ir.stack_params.truncate(stacked);
            ir.variadic = true;
        }
    }
}

/// Adds the parameters up to the `named` ones that the code never reads: the
/// further arguments start after them all the same.
fn name_unread(ir: &mut FunctionIr, named: usize) {
    let arguments = ir.convention.arguments();
    let read = ir.params.iter().map(|param| &param.index);
    if !ir.stack_params.is_empty() || !read.eq(arguments.iter().take(ir.params.len())) {
        return;
    }
    for (position, register) in arguments
        .iter()
        .enumerate()
        .take(named)
        .skip(ir.params.len())
    {
        ir.params.push(vlk_types::types::Param {
            index: *register,
            name: format!("a{position}"),
            ty: vlk_types::types::CType::U64,
        });
    }
}

pub(crate) fn mark_variadic(ir: &mut FunctionIr) {
    // A function stores an aggregate it takes in registers to its argument
    // save area the same way: only its declaration tells them apart.
    let layout = ir.convention.variadic();
    if layout.is_some_and(|layout| layout.joined_saves().is_some()) {
        return;
    }
    let Some(saves) = saves_made_direct(ir) else {
        return;
    };
    let unnamed = |register: &u16| {
        saves.unnamed.contains(register) || saves.unnamed_floats.contains(register)
    };
    ir.params.retain(|param| !unnamed(&param.index));
    ir.accesses.retain(|access| !unnamed(&access.register));
    ir.variadic = true;
}

#[cfg(test)]
mod tests;
