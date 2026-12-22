//! A variadic function saves argument registers on entry (`SysV` floats only when
//! al is nonzero); those past its named parameters are no parameters, and the
//! pseudo-C reads `...` for them.

use rustc_hash::FxHashSet;

use vlk_ir::ir::{BinOp, Cond, Expr, FunctionIr, Stmt};
use vlk_types::types::Convention;

pub struct RegisterSaves {
    pub unnamed: Vec<u16>,
    /// The saved floating-point argument registers that hold no parameter,
    /// where the analysis would otherwise take them for ones.
    pub unnamed_floats: Vec<u16>,
    pub stores: Vec<(usize, usize)>,
    pub guard: bool,
}

pub fn register_saves(ir: &FunctionIr) -> Option<RegisterSaves> {
    if ir.blocks.is_empty() {
        return None;
    }
    match ir.convention {
        Convention::SysV | Convention::Aapcs64 => sysv_saves(ir),
        Convention::PowerPc => powerpc_saves(ir),
        convention => pointer_saves(ir, argument_save_area(convention)?),
    }
}

fn sysv_saves(ir: &FunctionIr) -> Option<RegisterSaves> {
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let index = |start: u64| ir.blocks.iter().position(|block| block.start == start);
    // SysV skips the floating-point saves, which come next, when al is zero.
    let guard = match ir.blocks[0].stmts.last() {
        Some(Stmt::Brif {
            cond: Cond::Eq,
            lhs:
                Expr::Bin {
                    op: BinOp::And,
                    lhs,
                    rhs,
                },
            rhs: Expr::Const(0),
            target,
            ..
        }) if ir.convention == Convention::SysV
            && matches!(
                lhs.as_ref(),
                Expr::Reg {
                    index: vlk_arch::arch::RETURN,
                    ..
                }
            )
            && matches!(rhs.as_ref(), Expr::Const(0xff)) =>
        {
            let Some(slot) = index(*target) else {
                return None;
            };
            Some(slot)
        }
        _ => None,
    };
    if ir.convention == Convention::SysV && guard.is_none() {
        return None;
    }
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
            if let Stmt::Store {
                addr,
                value: Expr::Reg { index, width: 64 },
                width: 8,
                ..
            } = stmt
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
    // The integer registers past the named ones, each 8 bytes past the one
    // before, up to the last. A named one may be kept elsewhere.
    let arguments = ir.convention.arguments();
    let last = arguments.len() - 1;
    let end = offset_of(arguments[last])?;
    let first = (0..=last)
        .rev()
        .take_while(|&position| {
            offset_of(arguments[position]) == Some(end.wrapping_sub(8 * (last - position) as u64))
        })
        .last()?;
    if first == 0 {
        return None;
    }
    // Every floating-point argument register, both halves, 16 bytes apart.
    let floats = ir.convention.float_arguments();
    let Some(float_base) = offset_of(floats[0]) else {
        return None;
    };
    for (position, register) in floats.iter().enumerate() {
        let low = float_base.wrapping_add(16 * position as u64);
        let Some(offset) = offset_of(*register) else {
            return None;
        };
        if offset != low {
            return None;
        }
        let Some(high) = offset_of(register + 1) else {
            return None;
        };
        if high != low.wrapping_add(8) {
            return None;
        }
    }
    let unnamed: Vec<u16> = arguments[first..].to_vec();
    let mut keep: FxHashSet<u16> = unnamed.iter().copied().collect();
    for register in floats {
        keep.insert(*register);
        keep.insert(register + 1);
    }
    stores.retain(|(block, position)| {
        matches!(&ir.blocks[*block].stmts[*position],
            Stmt::Store { value: Expr::Reg { index, .. }, .. } if keep.contains(index))
    });
    // SysV's floating-point block holds nothing but their saves.
    if guard.is_some()
        && stores
            .iter()
            .filter(|(block, _)| *block == float_saves_block)
            .count()
            != ir.blocks[float_saves_block].stmts.len()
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
        guard: guard.is_some(),
    })
}

/// Whether a statement other than `stores` reads one of `registers`.
fn read_elsewhere(ir: &FunctionIr, stores: &[(usize, usize)], registers: &[u16]) -> bool {
    ir.blocks.iter().enumerate().any(|(block, contents)| {
        contents.stmts.iter().enumerate().any(|(position, stmt)| {
            !stores.contains(&(block, position))
                && stmt.operands().into_iter().any(|operand| {
                    let mut read = FxHashSet::default();
                    vlk_ir::ir::visit::collect_reads(operand, &mut read);
                    registers.iter().any(|register| read.contains(register))
                })
        })
    })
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
            Stmt::Store { addr, value, .. } => {
                taken(value, offset, sp) || slot(addr, sp).is_none() && taken(addr, offset, sp)
            }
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
        if let Stmt::Store {
            addr,
            value: Expr::Reg {
                index,
                width: register,
            },
            width: stored,
            ..
        } = stmt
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
    let counted =
        stores.iter().find_map(
            |(block, position)| match &ir.blocks[*block].stmts[*position] {
                Stmt::Store {
                    addr,
                    value: Expr::Reg { index, .. },
                    ..
                } if *index == arguments[0] => powerpc_count(ir, slot(addr, sp)?),
                _ => None,
            },
        );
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
        guard: false,
    })
}

/// The count of general registers taken that the first block gives a list
/// whose register save area is at `area`: the first byte of the list, which
/// keeps the address of that area 8 bytes on.
fn powerpc_count(ir: &FunctionIr, area: u64) -> Option<usize> {
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let stmts = &ir.blocks[0].stmts;
    stmts.iter().find_map(|stmt| {
        let Stmt::Store { addr, value, .. } = stmt else {
            return None;
        };
        if slot(value, sp) != Some(area) {
            return None;
        }
        let list = slot(addr, sp)?.wrapping_sub(8);
        stmts.iter().find_map(|stmt| match stmt {
            Stmt::Store {
                addr,
                value: Expr::Const(count),
                width,
                ..
            } if slot(addr, sp) == Some(list) => {
                Some((count >> (8 * (u32::from(*width) - 1)) & 0xff) as usize)
            }
            _ => None,
        })
    })
}

/// Where a convention whose list is a plain pointer keeps its argument
/// registers, as an offset from the stack pointer on entry, and the bytes
/// each takes: an area that the arguments past the registers follow. ELF v2
/// and O32 callers provide it; the callee makes it just below them
/// otherwise.
pub fn argument_save_area(convention: Convention) -> Option<(i64, u8)> {
    match convention {
        Convention::Elfv2 => Some((32, 8)),
        Convention::O32 => Some((0, 4)),
        Convention::N64 | Convention::Lp64 => Some((-64, 8)),
        Convention::Ilp32 => Some((-32, 4)),
        Convention::Aapcs32 => Some((-16, 4)),
        _ => None,
    }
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
        guard: false,
    })
}

/// How many integer arguments a function names before the further ones its
/// code shows it takes, or zero.
pub(crate) fn further_arguments_from(
    isa: vlk_base::target::Isa,
    convention: Convention,
    blocks: &[vlk_ir::ir::Block],
) -> u8 {
    if matches!(convention, Convention::O32 | Convention::N64) {
        return mips_further_arguments_from(blocks, convention);
    }
    let arguments = convention.arguments();
    let stores_last = |block: &vlk_ir::ir::Block| {
        block.stmts.iter().any(|stmt| {
            matches!(stmt, Stmt::Store { value: Expr::Reg { index, .. }, .. }
                if Some(index) == arguments.last())
        })
    };
    let on_stack = isa == vlk_base::target::Isa::I386 && convention.stack_arguments().is_some();
    if !(on_stack || blocks.first().is_some_and(stores_last)) {
        return 0;
    }
    let mut ir = FunctionIr::single_block(isa, Vec::new());
    ir.convention = convention;
    ir.blocks = blocks.to_vec();
    crate::passes::frame_slots::settle(&mut ir);
    if on_stack {
        return stack_arguments_from(&ir);
    }
    // A register written after its save is another value.
    let split = super::optimization::registers_to_split(&ir);
    crate::ssa::split_variables(&mut ir, &split);
    let saves = if convention == Convention::Win64 {
        // The caller provides the home area, just past the return address.
        pointer_saves(&ir, (8, 8))
    } else {
        register_saves(&ir)
            .or_else(|| with_direct_saves(&ir).and_then(|direct| register_saves(&direct)))
    };
    saves.map_or(0, |saves| (arguments.len() - saves.unnamed.len()) as u8)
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

fn loaded_slots(expr: &Expr, sp: u16, found: &mut FxHashSet<u64>) {
    if let Expr::Load { addr, .. } = expr {
        found.extend(slot(addr, sp));
    }
    for child in vlk_ir::ir::visit::children(expr) {
        loaded_slots(child, sp, found);
    }
}

/// An O32 function takes further arguments when it stores every argument register
/// from some one on to the caller's home area and takes the first one's address. An
/// n64 function stores them the same way to the 64 bytes below its arguments on the
/// stack.
fn mips_further_arguments_from(blocks: &[vlk_ir::ir::Block], convention: Convention) -> u8 {
    let word: u8 = match convention {
        Convention::O32 => 4,
        Convention::N64 => 8,
        _ => return 0,
    };
    let Some(entry) = blocks.first() else {
        return 0;
    };
    let sp = vlk_arch::arch::mips32::SP;
    let fp = vlk_arch::arch::mips32::FP;
    let based = |addr: &Expr| match addr {
        Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
        } => match (lhs.as_ref(), rhs.as_ref()) {
            (Expr::Reg { index, .. }, Expr::Const(offset)) if *index == sp || *index == fp => {
                Some(*offset)
            }
            _ => None,
        },
        _ => None,
    };
    let arguments = convention.arguments();
    let mut frame = None;
    let mut written: FxHashSet<u16> = FxHashSet::default();
    let mut saved: Vec<(usize, u64)> = Vec::new();
    let mut taken: Vec<u64> = Vec::new();
    for stmt in &entry.stmts {
        match stmt {
            Stmt::Assign { dest, value, .. } if dest.index == sp => {
                let size = match value {
                    Expr::Bin { op, lhs, rhs } => match (op, lhs.as_ref(), rhs.as_ref()) {
                        (BinOp::Sub, Expr::Reg { index, .. }, Expr::Const(size))
                            if *index == sp =>
                        {
                            Some(*size)
                        }
                        (BinOp::Add, Expr::Reg { index, .. }, Expr::Const(size))
                            if *index == sp && (*size as i64) < 0 =>
                        {
                            Some((*size as i64).unsigned_abs())
                        }
                        _ => None,
                    },
                    _ => None,
                };
                match (frame, size) {
                    (None, Some(size)) => frame = Some(size),
                    _ => break,
                }
            }
            Stmt::Store {
                addr,
                value: Expr::Reg { index, .. },
                width,
                ..
            } if *width == word => {
                if let Some(offset) = based(addr)
                    && let Some(position) = arguments.iter().position(|arg| arg == index)
                    && !written.contains(index)
                {
                    saved.push((position, offset));
                }
            }
            Stmt::Assign { value, .. } => {
                let address = match value {
                    Expr::Bin {
                        op: BinOp::And,
                        lhs,
                        rhs,
                    } if matches!(rhs.as_ref(), Expr::Const(0xffff_ffff)) => lhs.as_ref(),
                    other => other,
                };
                taken.extend(based(address));
            }
            Stmt::Call { .. } => break,
            _ => {}
        }
        written.extend(vlk_ir::ir::visit::statement_writes(stmt));
    }
    let Some(frame) = frame else {
        return 0;
    };
    // The address of the saved arguments may be taken in a later block,
    // where the list is only needed on some paths; the frame is the same
    // there until the stack pointer moves.
    for block in &blocks[1..] {
        for stmt in &block.stmts {
            if vlk_ir::ir::visit::statement_writes_register(stmt, sp) {
                break;
            }
            if let Stmt::Assign { value, .. } = stmt {
                let address = match value {
                    Expr::Bin {
                        op: BinOp::And,
                        lhs,
                        rhs,
                    } if matches!(rhs.as_ref(), Expr::Const(0xffff_ffff)) => lhs.as_ref(),
                    other => other,
                };
                taken.extend(based(address));
            }
        }
    }
    let place = |position: usize| match convention {
        Convention::N64 => frame
            .wrapping_sub(8 * arguments.len() as u64)
            .wrapping_add(8 * position as u64),
        _ => frame + 4 * position as u64,
    };
    (1..arguments.len())
        .find(|first| {
            (*first..arguments.len()).all(|position| saved.contains(&(position, place(position))))
                && taken.contains(&place(*first))
        })
        .map_or(0, |first| first as u8)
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

fn slot(addr: &Expr, sp: u16) -> Option<u64> {
    match addr {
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
    }
}

/// The function with each entry store of a copy of an argument register
/// storing the register itself, as one that also passes the argument on
/// may save it from the copy. None when there is no such store.
fn with_direct_saves(ir: &FunctionIr) -> Option<FunctionIr> {
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let arguments = ir.convention.arguments();
    let mut direct = ir.clone();
    // Each copy, the argument register it holds and how many of its bits.
    let mut copies: Vec<(u16, u16, u8)> = Vec::new();
    let mut written: FxHashSet<u16> = FxHashSet::default();
    let mut found = false;
    for stmt in &mut direct.blocks.first_mut()?.stmts {
        if let Stmt::Store {
            addr, value, width, ..
        } = stmt
            && slot(addr, sp).is_some()
            && let Expr::Reg { index, .. } = value
            && let Some((_, argument, _)) = copies
                .iter()
                .find(|(copy, _, bits)| copy == index && *bits >= 8 * *width)
        {
            *index = *argument;
            found = true;
        }
        let writes = vlk_ir::ir::visit::statement_writes(stmt);
        copies.retain(|(copy, argument, _)| !writes.contains(copy) && !writes.contains(argument));
        written.extend(writes);
        if let Stmt::Assign {
            dest,
            value: Expr::Reg { index, width },
            ..
        } = stmt
            && arguments.contains(index)
            && !written.contains(index)
        {
            copies.push((dest.index, *index, dest.width.min(*width)));
        }
    }
    found.then_some(direct)
}

pub(crate) fn mark_variadic(ir: &mut FunctionIr) {
    // A function stores an aggregate it takes in registers to its argument
    // save area the same way: only its declaration tells them apart.
    if argument_save_area(ir.convention).is_some() {
        return;
    }
    if register_saves(ir).is_none()
        && let Some(direct) = with_direct_saves(ir)
        && register_saves(&direct).is_some()
    {
        *ir = direct;
    }
    let Some(saves) = register_saves(ir) else {
        return;
    };
    let unnamed = |register: &u16| {
        saves.unnamed.contains(register) || saves.unnamed_floats.contains(register)
    };
    ir.params.retain(|param| !unnamed(&param.index));
    ir.accesses.retain(|access| !unnamed(&access.register));
    ir.variadic = true;
}

pub fn drop_register_saves(ir: &mut FunctionIr) {
    crate::passes::checked(
        "analysis::variadic::drop_register_saves",
        ir,
        drop_register_saves_unchecked,
    );
}

fn drop_register_saves_unchecked(ir: &mut FunctionIr) {
    if !ir.variadic {
        return;
    }
    let Some(saves) = register_saves(ir) else {
        return;
    };
    for (block, position) in saves.stores.iter().rev() {
        ir.blocks[*block].stmts.remove(*position);
    }
    if saves.guard {
        ir.blocks[0].stmts.pop();
    }
}

#[cfg(test)]
mod tests;
