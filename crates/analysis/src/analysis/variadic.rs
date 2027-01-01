//! A variadic function saves argument registers on entry; those past its named parameters are
//! no parameters, and the pseudo-C reads `...` for them.

use std::collections::BTreeSet;

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::frame::{Address, Base, Frame, Value};
use vlk_ir::ir::memory::split_offset;
use vlk_ir::ir::visit::low_word;
use vlk_ir::ir::{BinOp, Call, Expr, FunctionIr, Stmt, StmtKind};
use vlk_types::types::Convention;
use vlk_types::types::variadic::ListLayout;

use super::import_arguments;
use crate::passes::register_saves::{
    RegisterSaves, address_taken, lists_kept, lists_of, lists_with, own_area, powerpc_list,
    read_elsewhere, register_saves, saves_made_direct, slot, stored_at,
};

/// The further arguments a function's code shows it takes.
#[derive(Default)]
pub(crate) struct Further {
    /// How many integer arguments it names before them. One that names nothing takes none.
    pub from: u8,
    /// How many floats it names, where it saves the registers of the others.
    pub floats: u8,
    /// Whether it takes no integers among them from registers.
    pub skips_integers: bool,
    /// Whether it takes no floats at all from registers.
    pub skips_floats: bool,
}

impl Further {
    pub(super) fn none(&self) -> bool {
        self.from == 0 && self.floats == 0
    }

    pub(super) fn past(from: u8) -> Self {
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
    // What the block itself put in the register is no argument.
    let stores = |block: &vlk_ir::ir::Block, register: Option<&RegisterIndex>| {
        let Some(&register) = register else {
            return false;
        };
        let mut before = block
            .stmts
            .iter()
            .take_while(|stmt| !vlk_ir::ir::visit::statement_writes_register(stmt, register));
        before.any(|stmt| {
            matches!(&stmt.kind, StmtKind::Store { value: Expr::Reg { index, .. }, .. }
                if *index == register)
        })
    };
    let saves = |block| {
        stores(block, arguments.last())
            || matches!(convention, Convention::SysV | Convention::Aapcs64)
                && stores(block, convention.float_arguments().last())
    };
    // Code that takes one further integer saves no register but that of it, and counts those
    // before it.
    let counts = |stmt: &Stmt| {
        matches!(&stmt.kind, StmtKind::Store { value: Expr::Const(count, _), width: 4, .. }
            if *count != 0 && count.is_multiple_of(8) && *count < 8 * arguments.len() as u64)
    };
    let counted = || {
        convention == Convention::SysV
            && (blocks.iter().take(1))
                .any(|block| (arguments.iter()).any(|one| stores(block, Some(one))))
            && blocks.iter().flat_map(|block| &block.stmts).any(counts)
    };
    let on_stack = isa == vlk_base::target::Isa::I386 && convention.stack_arguments().is_some();
    if on_stack && !addresses_frame(isa, blocks) {
        return Further::default();
    }
    let apple = apple.filter(|_| addresses_frame(isa, blocks));
    let later = || {
        blocks
            .iter()
            .skip(entry)
            .any(|block| saves_last(convention, isa, block))
    };
    if !(on_stack
        || apple.is_some()
        || blocks.iter().take(entry).any(saves)
        || counted()
        || later())
    {
        return Further::default();
    }
    let mut ir = FunctionIr::new(isa, convention, blocks.to_vec());
    ir.big_endian = big_endian;
    ir.code.landing_pads = landing_pads.to_vec();
    // Where the stack is in code that no path reaches is not known.
    let cfg = vlk_ir::ir::cfg::Cfg::new(&ir.code.blocks, &ir.code.landing_pads);
    for (block, reached) in ir.code.blocks.iter_mut().zip(cfg.reached()) {
        if !reached {
            block.stmts.clear();
        }
    }
    if let Some((read, _)) = apple
        && (read >= arguments.len() || !may_address_arguments(&ir))
    {
        return Further {
            skips_integers: true,
            skips_floats: true,
            ..Further::default()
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
            ..Further::default()
        };
    }
    let Some(saves) = saves_made_direct(&mut ir) else {
        return Further::default();
    };
    let (skips_integers, skips_floats) = skipped(&ir, &saves);
    let stacked = if saves.unnamed.is_empty() {
        named_on_stack(&ir, &saves)
    } else {
        0
    };
    let floats = if convention.counts_floats_apart() && saves.floats {
        convention.float_arguments().len() - saves.unnamed_floats.len()
    } else {
        0
    };
    Further {
        from: (arguments.len() - saves.unnamed.len()) as u8 + stacked,
        floats: floats as u8,
        skips_integers,
        skips_floats,
    }
}

/// Whether `block`, entered with the stack pointer as on entry, saves the last argument
/// register where the arguments on the stack follow it.
fn saves_last(
    convention: Convention,
    isa: vlk_base::target::Isa,
    block: &vlk_ir::ir::Block,
) -> bool {
    let sp = vlk_arch::arch::stack_pointer(isa);
    let area = convention
        .variadic()
        .and_then(|layout| layout.joined_saves());
    let (Some((area, word)), Some(last)) = (area, convention.arguments().last()) else {
        return false;
    };
    let place = area + i64::from(word) * (convention.arguments().len() as i64 - 1);
    let mut moved = Some(0i64);
    block.stmts.iter().any(|stmt| {
        let past = |addr: &Expr| match split_offset(low_word(addr)) {
            (Expr::Reg { index, .. }, offset) if *index == sp => Some(moved?.wrapping_add(offset)),
            _ => None,
        };
        match &stmt.kind {
            StmtKind::Store {
                addr,
                value: Expr::Reg { index, .. },
                ..
            } => index == last && past(addr) == Some(place),
            StmtKind::Assign { dest, value } if dest.index == sp => {
                moved = past(value);
                false
            }
            _ => false,
        }
    })
}

/// Where `saves` keep `register`.
fn save_of(ir: &FunctionIr, saves: &RegisterSaves, register: RegisterIndex) -> Option<u64> {
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    saves.stores.iter().find_map(|(block, position)| {
        match &ir.code.blocks[*block].stmts[*position].kind {
            StmtKind::Store {
                addr,
                value: Expr::Reg { index, .. },
                ..
            } if *index == register => slot(addr, sp),
            _ => None,
        }
    })
}

/// How many words of the stack hold named arguments of a function whose named ones fill the
/// argument registers: the list it sets up starts past them.
fn named_on_stack(ir: &FunctionIr, saves: &RegisterSaves) -> u8 {
    let convention = ir.declaration.convention;
    // One that is a pointer starts at the first of them where the last register is saved.
    let Some(layout) = convention
        .variadic()
        .filter(|layout| !matches!(layout.list, ListLayout::Pointer { .. }))
    else {
        return 0;
    };
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let lists = if layout.list == ListLayout::PowerPc {
        let area = save_of(ir, saves, convention.arguments()[0]);
        let blocks = ir.code.blocks.iter();
        area.map_or_else(Vec::new, |area| {
            blocks
                .filter_map(|block| powerpc_list(block, area, sp))
                .collect()
        })
    } else {
        saves
            .float_base
            .map_or_else(Vec::new, |base| lists_of(ir, base))
    };
    // Where the list keeps its place on the stack.
    let next = layout.list.descriptor().stack as u64;
    let word = u64::from(layout.stack.word);
    let starts = lists.into_iter().filter_map(|list| {
        let start =
            stored_at(ir, list.wrapping_add(next)).find_map(|(value, _)| slot(value, sp))?;
        let past = start.checked_sub(layout.stack.start as u64)?;
        (past % word == 0 && past < 256).then_some((past / word) as u8)
    });
    starts.max().unwrap_or(0)
}

/// Whether a function whose list counts integers and floats apart leaves
/// the count of each alone, and so takes none from a register.
fn skipped(ir: &FunctionIr, saves: &RegisterSaves) -> (bool, bool) {
    fn reads(expr: &Expr, list: i64, size: i64, sp: RegisterIndex, found: &mut Vec<(i64, i64)>) {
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
    let floats = ir.declaration.convention.float_arguments();
    let place = |register: RegisterIndex| save_of(ir, saves, register);
    let integers = |word: u64| {
        let first = ir.declaration.convention.arguments().len() - saves.unnamed.len();
        Some(place(*saves.unnamed.first()?)?.wrapping_sub(word * first as u64))
    };
    // An address the list keeps, where it keeps it, where it counts each
    // kind, and its size.
    let (kept, at, counts, size) = match ir.declaration.convention {
        Convention::SysV => (integers(8), 16, [(0, 4), (4, 8)], 24),
        Convention::PowerPc => (integers(4), 8, [(0, 1), (1, 2)], 12),
        Convention::Aapcs64 => (
            (saves.float_base).map(|first| first.wrapping_add(16 * floats.len() as u64)),
            16,
            [(24, 28), (28, 32)],
            32,
        ),
        _ => return (false, false),
    };
    // What is not saved cannot be taken from the list.
    let unsaved = !saves.floats;
    let stmts = || ir.code.blocks.iter().flat_map(|block| &block.stmts);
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
    let calls = stmts().any(|stmt| matches!(stmt.call(), Some(Call { args: None, .. })));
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
    if ir.declaration.convention == Convention::Aapcs64 {
        for (skipped, top) in skipped.iter_mut().zip([8, 16]) {
            *skipped &= !found.iter().any(|(from, _)| *from == top);
        }
    } else {
        let area = list.wrapping_add(at) as u64;
        let mut places = Vec::new();
        for operand in stmts().flat_map(Stmt::operands) {
            places_past(operand, area, sp, &mut places);
        }
        let floats_from = match ir.declaration.convention {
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
fn places_past(expr: &Expr, area: u64, sp: RegisterIndex, places: &mut Vec<Option<u64>>) {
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
    let registers = ir.declaration.convention.arguments().len();
    let Some(first) = ir.declaration.convention.stack_arguments() else {
        return 0;
    };
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let word = i64::from(vlk_arch::arch::pointer_bytes(ir.isa));
    let mut read = FxHashSet::default();
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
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
    if named >= ir.declaration.convention.arguments().len() {
        return 0;
    }
    let stmts = || ir.code.blocks.iter().flat_map(|block| &block.stmts);
    let kept = |value: &Expr| slot(value, sp).filter(|at| (*at as i64) >= 0);
    let taken = stmts().any(|stmt| match &stmt.kind {
        StmtKind::Store { value, .. } => kept(value).is_some_and(|at| record || at > 0),
        StmtKind::Call(call) => record && call.args.iter().flatten().any(|arg| kept(arg).is_some()),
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
    let holders: FxHashSet<RegisterIndex> = stmts()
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
    let advances: FxHashSet<RegisterIndex> = stmts()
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
    frame.visit(&ir.code.blocks, |state, _, stmt| {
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

fn loaded_slots(expr: &Expr, sp: RegisterIndex, found: &mut FxHashSet<u64>) {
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

/// Whether the function at `callee` is one of the program that takes
/// further arguments.
pub(crate) fn of_program(program: &super::Program, callee: u64) -> bool {
    let named =
        || super::summary::counted(program, callee) + super::summary::named_floats(program, callee);
    defined(program, callee) && named() != 0
}

/// Whether the program itself defines the function at `addr`.
pub(crate) fn defined(program: &super::Program, addr: u64) -> bool {
    let function = program.image().functions.get(&addr);
    function.is_some_and(|function| !function.is_import_stub())
}

/// Marks a function that finds every further argument on the stack, and so
/// saves no register for them, by the address of the first one it keeps.
pub(crate) fn mark_stack_variadic(ir: &mut FunctionIr, program: &super::Program) {
    if !ir.declaration.variadic
        && matches!(
            ir.declaration.convention,
            Convention::AppleArm64 | Convention::Cdecl
        )
    {
        let from = super::summary::counted(program, ir.addr);
        if ir.declaration.convention == Convention::AppleArm64 {
            name_unread(ir, from);
        }
        // An argument the function takes from the list before it hands the list on is read
        // from its place on the stack, as one named there is, and gives the function the
        // registers before that place.
        let arguments = ir.declaration.convention.arguments();
        let named = &arguments[..from.min(arguments.len())];
        let read: FxHashSet<RegisterIndex> = ir
            .code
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
        let place = ir.declaration.convention.stack_slot_bytes();
        let end = ir.declaration.convention.pushed_by_call() + (from - named.len()) as i64 * place;
        let stacked = ir
            .declaration
            .stack_params
            .partition_point(|param| param.offset < end);
        let filled = ir.declaration.stack_params[..stacked]
            .last()
            .is_some_and(|param| param.offset + param.size as i64 > end - place);
        if from != 0
            && ir
                .declaration
                .params
                .iter()
                .filter(|param| kept(param))
                .count()
                == named.len()
            && (from == named.len() || filled)
        {
            ir.declaration.params.retain(kept);
            ir.declaration.stack_params.truncate(stacked);
            ir.declaration.variadic = true;
        }
    }
}

/// Adds the parameters up to the `named` ones that the code never reads: the
/// further arguments start after them all the same.
fn name_unread(ir: &mut FunctionIr, named: usize) {
    let arguments = ir.declaration.convention.arguments();
    let read = ir.declaration.params.iter().map(|param| &param.index);
    if !ir.declaration.stack_params.is_empty()
        || !read.eq(arguments.iter().take(ir.declaration.params.len()))
    {
        return;
    }
    for (position, register) in arguments
        .iter()
        .enumerate()
        .take(named)
        .skip(ir.declaration.params.len())
    {
        ir.declaration.params.push(vlk_types::types::Param {
            index: *register,
            name: format!("a{position}"),
            ty: vlk_types::types::CType::U64,
        });
    }
}

pub(crate) fn mark_variadic(ir: &mut FunctionIr) {
    // A function stores an aggregate it takes in registers to its argument
    // save area the same way: only a list it keeps and its calls tell them apart.
    let layout = ir.declaration.convention.variadic();
    if layout.is_some_and(|layout| layout.joined_saves().is_some()) {
        return;
    }
    if let Some(saves) = saves_made_direct(ir) {
        name_no_further(ir, &saves);
        if let Some(start) = listed_from(ir, &saves) {
            ir.declaration
                .stack_params
                .retain(|param| param.offset < start);
        }
    }
}

/// Where the list that `ir` sets up over `saves` finds the arguments past the registers.
fn listed_from(ir: &FunctionIr, saves: &RegisterSaves) -> Option<i64> {
    let list = (ir.declaration.convention.variadic()?).list.descriptor();
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let lists = match (saves.float_base, ir.declaration.convention) {
        (Some(float_base), _) => lists_of(ir, float_base),
        (None, Convention::SysV) => {
            let named = ir.declaration.convention.arguments().len() - saves.unnamed.len();
            let first = save_of(ir, saves, *saves.unnamed.first()?)?;
            lists_with(ir, 16, first.wrapping_sub(8 * named as u64))
        }
        (None, Convention::Aapcs64) => {
            let first = save_of(ir, saves, *saves.unnamed.first()?)?;
            lists_with(ir, 8, first.wrapping_add(8 * saves.unnamed.len() as u64))
        }
        _ => return None,
    };
    (lists.into_iter())
        .flat_map(|at| stored_at(ir, at.wrapping_add_signed(list.stack)))
        .find_map(|(value, _)| Some(slot(value, sp)? as i64))
}

/// Marks a function that saves its registers next to the arguments on the stack for a list:
/// where it passes the list to a function of the library that takes one. Where the caller makes
/// no room for the saves, also where one of its calls passes nothing in the last, where it
/// keeps the list and its calls do not all set them, or where one sets them all and passes
/// nothing on the stack, next to which an aggregate is only saved that goes on there.
pub(crate) fn mark_listed(ir: &mut FunctionIr, program: &super::Program) {
    let convention = ir.declaration.convention;
    let area = convention
        .variadic()
        .and_then(|layout| layout.joined_saves());
    let Some((area, word)) = area.filter(|_| !ir.declaration.variadic) else {
        return;
    };
    let named = super::summary::counted(program, ir.addr);
    let further = convention.arguments().get(named..).unwrap_or_default();
    let Some(mut saves) = register_saves(ir).filter(|_| named != 0) else {
        return;
    };
    // The last named one may be saved with them.
    saves.unnamed.retain(|register| further.contains(register));
    let lost = |last: &RegisterIndex| import_arguments::some_lose(program, ir.addr, *last);
    let first = convention.arguments().len() - saves.unnamed.len();
    let start = area + i64::from(word) * first as i64;
    let lists = lists_kept(ir, start);
    if passes_list(ir, program.image(), start, &lists)
        || own_area(convention).is_some()
            && (!lists.is_empty() && import_arguments::some_leave(program, ir.addr, &saves.unnamed)
                || saves.unnamed.last().is_some_and(lost)
                || !saves.unnamed.is_empty()
                    && import_arguments::some_fill_registers_alone(program, ir.addr))
    {
        name_no_further(ir, &saves);
    }
}

/// Whether `ir` passes the list that starts at `start` on its stack, and that it keeps in the
/// slots `lists`, to a function of the library that takes one.
fn passes_list(
    ir: &FunctionIr,
    image: &vlk_loader::loader::Image,
    start: i64,
    lists: &[i64],
) -> bool {
    let mut found = false;
    Frame::of(ir).visit(&ir.code.blocks, |state, _, stmt| {
        let prototype = vlk_prototypes::prototypes::called(image, stmt);
        let position = prototype.and_then(|prototype| prototype.list());
        let args = stmt.call().and_then(|call| call.args.as_ref());
        let list = position.zip(args).and_then(|(at, args)| args.get(at));
        found |= list.is_some_and(|list| match low_word(list) {
            Expr::Load { addr, .. } => state.stack(addr).is_some_and(|slot| lists.contains(&slot)),
            list => state.stack(list) == Some(start),
        });
    });
    found
}

/// Takes the registers `saves` keeps for a list from the parameters of `ir`, which gets `...`.
fn name_no_further(ir: &mut FunctionIr, saves: &RegisterSaves) {
    let unnamed = |register: &RegisterIndex| {
        saves.unnamed.contains(register) || saves.unnamed_floats.contains(register)
    };
    let renamed = |name: &mut String, from: usize, to: usize| {
        if *name == format!("a{from}") {
            *name = format!("a{to}");
        }
    };
    let stack = &mut ir.declaration.stack_params;
    let stacked: BTreeSet<usize> = stack.iter().map(|param| param.position).collect();
    // The places of the registers in the declaration, and those of the ones that go.
    let places = (0..).filter(|place| !stacked.contains(place));
    let mut gone = Vec::new();
    let params = std::mem::take(&mut ir.declaration.params);
    for (mut param, place) in params.into_iter().zip(places) {
        if unnamed(&param.index) {
            gone.push(place);
        } else {
            renamed(&mut param.name, place, place - gone.len());
            ir.declaration.params.push(param);
        }
    }
    for param in stack {
        let before = gone.iter().filter(|place| **place < param.position);
        let position = param.position - before.count();
        renamed(&mut param.name, param.position, position);
        param.position = position;
    }
    ir.types
        .accesses
        .retain(|access| !unnamed(&access.register));
    ir.declaration.variadic = true;
}

#[cfg(test)]
mod tests;
