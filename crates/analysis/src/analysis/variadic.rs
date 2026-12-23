//! A variadic function saves argument registers on entry (`SysV` floats only when
//! al is nonzero); those past its named parameters are no parameters, and the
//! pseudo-C reads `...` for them.

use rustc_hash::FxHashSet;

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

pub fn register_saves(ir: &FunctionIr) -> Option<RegisterSaves> {
    if ir.blocks.is_empty() {
        return None;
    }
    match ir.convention {
        Convention::SysV | Convention::Aapcs64 | Convention::AppleArm64 => sysv_saves(ir),
        Convention::PowerPc => powerpc_saves(ir),
        convention => pointer_saves(ir, argument_save_area(convention)?),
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
                        },
                    rhs: Expr::Const(0),
                    target,
                    ..
                },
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
        floats: saves_floats,
        guard: guard.is_some(),
    })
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
            let Expr::Const(counts) = value else {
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
    let stmts = &ir.blocks[0].stmts;
    stmts.iter().find_map(|stmt| {
        let StmtKind::Store { addr, value, .. } = &stmt.kind else {
            return None;
        };
        if slot(value, sp) != Some(area) {
            return None;
        }
        let list = slot(addr, sp)?.wrapping_sub(8);
        stmts.iter().find_map(|stmt| match &stmt.kind {
            StmtKind::Store {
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
/// many argument registers a function of Apple arm64 reads.
pub(crate) fn further_arguments(
    isa: vlk_base::target::Isa,
    apple: Option<usize>,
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
    let apple = apple.filter(|_| addresses_frame(isa, blocks));
    let on_stack = isa == vlk_base::target::Isa::I386 && convention.stack_arguments().is_some();
    if !(on_stack || apple.is_some() || blocks.iter().take(entry).any(stores_last)) {
        return Further::default();
    }
    let mut ir = FunctionIr::single_block(isa, Vec::new());
    ir.convention = convention;
    ir.blocks = blocks.to_vec();
    ir.landing_pads = landing_pads.to_vec();
    crate::passes::frame_slots::settle(&mut ir);
    if on_stack {
        return Further::past(stack_arguments_from(&ir));
    }
    // A register written after its save is another value.
    let split = super::optimization::registers_to_split(&ir);
    crate::ssa::split_variables(&mut ir, &split);
    let sp = vlk_arch::arch::stack_pointer(isa);
    ir = crate::passes::va_list::with_frame_addresses(&ir, sp);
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
            from: apple_arguments_from(&ir, read.max(1), record),
            skips_integers: true,
            skips_floats: true,
        };
    }
    let found = if convention == Convention::Win64 {
        // The caller provides the home area, just past the return address.
        pointer_saves(&ir, (8, 8))
    } else {
        register_saves(&ir).or_else(|| {
            let direct = with_direct_saves(&ir)?;
            let saves = register_saves(&direct)?;
            ir = direct;
            Some(saves)
        })
    };
    let Some(saves) = found else {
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
    let stmts = || ir.blocks.iter().flat_map(|block| &block.stmts);
    let mut lists = stmts().filter_map(|stmt| match &stmt.kind {
        StmtKind::Store { addr, value, .. } if kept.is_some() && slot(value, sp) == kept => {
            Some(slot(addr, sp).map(|slot| (slot as i64).wrapping_sub(at)))
        }
        _ => None,
    });
    let (Some(Some(list)), None) = (lists.next(), lists.next()) else {
        return (false, false);
    };
    let mut found = Vec::new();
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
    let [integers, passed] =
        counts.map(|(start, end)| !found.iter().any(|(from, to)| *from < end && *to > start));
    (
        integers,
        passed && !read_elsewhere(ir, &saves.stores, floats),
    )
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
/// there too, but nothing goes past its end.
fn apple_arguments_from(ir: &FunctionIr, named: usize, record: bool) -> u8 {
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
    let slots: FxHashSet<u64> = stmts()
        .filter_map(|stmt| match &stmt.kind {
            StmtKind::Store { addr, value, .. } if kept(value).is_some() => slot(addr, sp),
            _ => None,
        })
        .collect();
    let from_list = |expr: &Expr| {
        matches!(expr, Expr::Load { addr, .. }
            if slot(addr, sp).is_some_and(|at| slots.contains(&at)))
    };
    let holders: FxHashSet<u16> = stmts()
        .filter_map(|stmt| match &stmt.kind {
            StmtKind::Assign { dest, value, .. } if from_list(value) => Some(dest.index),
            _ => None,
        })
        .collect();
    let past = |expr: &Expr| {
        matches!(expr, Expr::Bin { op: BinOp::Add, lhs, rhs }
            if matches!(rhs.as_ref(), Expr::Const(past) if (*past as i64) > 0)
                && (from_list(lhs)
                    || matches!(lhs.as_ref(), Expr::Reg { index, .. } if holders.contains(index))))
    };
    let advances: FxHashSet<u16> = stmts()
        .filter_map(|stmt| match &stmt.kind {
            StmtKind::Assign { dest, value, .. } if past(value) => Some(dest.index),
            _ => None,
        })
        .collect();
    let advanced = stmts().any(|stmt| {
        matches!(&stmt.kind, StmtKind::Store { addr, value, .. }
            if slot(addr, sp).is_some_and(|at| slots.contains(&at))
                && (past(value)
                    || matches!(value, Expr::Reg { index, .. } if advances.contains(index))))
    });
    if taken || advanced { named as u8 } else { 0 }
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
        match value {
            Expr::Reg { index, .. } => *index == sp,
            Expr::Bin {
                op: BinOp::Add,
                lhs,
                rhs,
            } => {
                matches!(lhs.as_ref(), Expr::Reg { index, .. } if *index == sp || *index == fp)
                    && matches!(rhs.as_ref(), Expr::Const(_))
            }
            _ => false,
        }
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
        if let StmtKind::Store {
            addr, value, width, ..
        } = &mut stmt.kind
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
        if let StmtKind::Assign {
            dest,
            value: Expr::Reg { index, width },
            ..
        } = &mut stmt.kind
            && arguments.contains(index)
            && !written.contains(index)
        {
            copies.push((dest.index, *index, dest.width.min(*width)));
        }
    }
    found.then_some(direct)
}

/// Whether the function at `callee` is one of the program that takes
/// further arguments.
pub(crate) fn of_program(program: &super::Program, callee: u64) -> bool {
    defined(program, callee) && super::summary::summary(program, callee).further_from != 0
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
        let from = usize::from(super::summary::summary(program, ir.addr).further_from);
        if ir.convention == Convention::AppleArm64 {
            name_unread(ir, from);
        }
        ir.variadic = from != 0 && from == ir.params.len() + ir.stack_params.len();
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
