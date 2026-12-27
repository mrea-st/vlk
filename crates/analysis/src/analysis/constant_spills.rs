//! Constant frame values kept across calls that cannot write the caller's memory.

use rustc_hash::FxHashSet;
use vlk_arch::arch::RegisterIndex;

use super::indirect::{Edges, closed_normal_flow};
use vlk_ir::ir::frame::{Address, Frame, VolatileSlots, apart, frame_slot};
use vlk_ir::ir::memory::call_reach;
use vlk_ir::ir::{BinOp, Block, Call, Expr, FunctionIr, Stmt, StmtKind};
use vlk_loader::loader::Image;
use vlk_program::program::Program;

struct StoredConstant {
    offset: i64,
    width: u8,
    value: Expr,
    first_call: usize,
}

pub(super) fn forward(ir: &mut FunctionIr, program: &Program) {
    if !ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| matches!(&stmt.kind, StmtKind::Call(_)))
    {
        return;
    }
    if !ir.code.blocks.iter().any(|block| {
        block.stmts.iter().any(|stmt| {
            matches!(
                &stmt.kind,
                StmtKind::Store {
                    value: Expr::Const(..),
                    ..
                }
            )
        })
    }) || !reads_back(ir)
    {
        return;
    }
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let frames = vlk_ir::ir::frame::displacements(ir);
    let call_frames: Vec<Vec<Option<i64>>> = ir
        .code
        .blocks
        .iter()
        .zip(&frames)
        .map(|(block, frames)| {
            block
                .stmts
                .iter()
                .zip(frames)
                .filter(|(stmt, _)| matches!(&stmt.kind, StmtKind::Call(_)))
                .map(|(_, frame)| *frame)
                .collect()
        })
        .collect();
    let mut normalized = ir.clone();
    crate::passes::frame_slots::settle(&mut normalized);
    // Settling must have removed every stack adjustment. Otherwise a remembered
    // address could mean different storage at its later read.
    if normalized
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| vlk_ir::ir::visit::statement_writes_register(stmt, sp))
    {
        return;
    }
    let image = program.image();
    let page = |stmt: &Stmt| keeps_page(image, stmt);
    let mut changed = forward_unshared(&mut normalized, crate::lift::offset_table(image), &page);
    let volatile = VolatileSlots::of(ir);
    for (block, frames) in normalized.code.blocks.iter_mut().zip(call_frames) {
        let mut frames = frames.into_iter();
        let mut pending: Vec<StoredConstant> = Vec::new();
        let mut calls = Vec::new();
        for stmt in &mut block.stmts {
            let mut preserved = |first_call| {
                let preserved = calls[first_call..]
                    .iter()
                    .all(|target| super::summary::summary(program, *target).writes_only_frame);
                preserved.then_some(calls.len())
            };
            for operand in stmt.operands_mut() {
                changed |= replace(operand, sp, &mut pending, &mut preserved);
            }
            if matches!(&mut stmt.kind, StmtKind::Call(_)) {
                let frame = frames.next().flatten();
                pending.retain(|stored| frame.is_some_and(|frame| stored.offset >= frame));
            }
            match &mut stmt.kind {
                StmtKind::Store {
                    addr, value, width, ..
                } => {
                    let Some(offset) = frame_slot(addr, 0, sp) else {
                        pending.clear();
                        continue;
                    };
                    let Some(end) = offset.checked_add(i64::from(*width)) else {
                        pending.clear();
                        continue;
                    };
                    pending.retain(|stored| {
                        stored.offset >= end
                            || stored
                                .offset
                                .checked_add(i64::from(stored.width))
                                .is_some_and(|end| end <= offset)
                    });
                    if matches!(width, 1 | 2 | 4 | 8)
                        && matches!(value, Expr::Const(..))
                        && !volatile.hold(Address::stack(offset), *width)
                    {
                        pending.push(StoredConstant {
                            offset,
                            width: *width,
                            value: value.clone(),
                            first_call: calls.len(),
                        });
                    }
                }
                StmtKind::Call(call)
                    if let Call {
                        target: Some(target),
                        kind: vlk_types::types::CallKind::Invoke,
                        ..
                    } = &**call =>
                {
                    // Prove preservation only if a later load needs a stored value.
                    if !pending.is_empty() {
                        calls.push(*target);
                    }
                }
                StmtKind::Assign { .. }
                | StmtKind::Brif { .. }
                | StmtKind::Br { .. }
                | StmtKind::Ret { .. }
                | StmtKind::Switch { .. } => {}
                _ => pending.clear(),
            }
        }
    }
    if changed {
        crate::passes::simplify::simplify(&mut normalized);
        *ir = normalized;
    }
}

/// Whether the function loads from its frame what one of its statements stores there, and
/// some of what may be a constant: later in the block that stores it, or anywhere where
/// [`forward_unshared`] may take it.
fn reads_back(ir: &FunctionIr) -> bool {
    let blocks = &ir.code.blocks;
    let frame = Frame::of(ir);
    let mut stored = FxHashSet::default();
    let mut loaded = FxHashSet::default();
    let mut constants = Vec::new();
    // Those stored so far in the block the walk is in.
    let mut within: (usize, Vec<(Address, u8)>) = Default::default();
    let mut read_within = false;
    let page = ir.isa == vlk_base::target::Isa::AArch64;
    frame.visit(blocks, |state, place, stmt| {
        if within.0 != place.block {
            within = (place.block, Vec::new());
        }
        for (addr, width) in vlk_ir::ir::visit::statement_loads(stmt) {
            if let Some(at) = state.value(addr).in_frame() {
                loaded.insert((at, width));
                let mut stored = within.1.iter();
                read_within |= stored.any(|(slot, bytes)| !slot.apart(*bytes, at, width));
            }
        }
        if let StmtKind::Store {
            addr, value, width, ..
        } = &stmt.kind
            && let Some(at) = state.value(addr).in_frame()
        {
            stored.insert((at, *width));
            if may_be_constant(value, &blocks[place.block].stmts[..place.position]) {
                within.1.push((at, *width));
                if place.block == 0 || page {
                    constants.push((at, *width));
                }
            }
        }
    });
    let unreached = blocks.iter().enumerate().any(|(index, block)| {
        let stores = |stmt: &Stmt| matches!(&stmt.kind, StmtKind::Store { .. });
        frame.entry(index).is_none() && block.stmts.iter().any(stores)
    });
    let read = |(at, width): &(Address, u8)| {
        let mut loaded = loaded.iter();
        loaded.any(|(from, bytes)| !at.apart(*width, *from, *bytes))
    };
    !stored.is_disjoint(&loaded) && (unreached || read_within || constants.iter().any(read))
}

/// Whether `value`, which a statement after `before` in its block stores, may be a constant
/// once the frame is settled. That moves values within a block only, so what a register
/// holds from another block, from memory or from a call is none.
fn may_be_constant(value: &Expr, before: &[Stmt]) -> bool {
    match value {
        Expr::Reg { index, .. } => {
            let writes = |stmt: &Stmt| vlk_ir::ir::visit::statement_writes_register(stmt, *index);
            before.iter().rposition(writes).is_some_and(|last| {
                matches!(&before[last].kind, StmtKind::Assign { value, .. }
                    if may_be_constant(value, &before[..last]))
            })
        }
        Expr::Load { .. } => false,
        Expr::SignExtend { value, .. } => may_be_constant(value, before),
        _ => true,
    }
}

/// A constant one statement alone keeps in the frame.
struct Kept {
    offset: i64,
    value: Expr,
    /// Whether the first block keeps it, before each read there.
    first: bool,
    /// Whether it is the page of an address, to which the code adds the rest.
    page: bool,
}

/// Whether `stmt` stores what the `adrp` right before it gave, as `adrp x8, page;
/// str x8, [sp, #8]` does. The address of an object that begins at the page has an
/// instruction that adds its low part, zero.
fn keeps_page(image: &Image, stmt: &Stmt) -> bool {
    let (Some(at), StmtKind::Store { value, .. }) = (stmt.at, &stmt.kind) else {
        return false;
    };
    let word = |at: u64| {
        let bytes = image.read_vaddr(at, 4)?;
        Some(u32::from_le_bytes(bytes.try_into().ok()?))
    };
    let Expr::Const(value, _) = value else {
        return false;
    };
    let before = at.wrapping_sub(4);
    let (Some(adrp), Some(store)) = (word(before), word(at)) else {
        return false;
    };
    // STR and STUR of a 64-bit register, at an offset from another.
    let stores = store & 0xffc0_0000 == 0xf900_0000 || store & 0xffe0_0c00 == 0xf800_0000;
    image.isa == vlk_base::target::Isa::AArch64
        && stores
        && store & 0x1f == adrp & 0x1f
        && vlk_arch::arch::aarch64::page(adrp, before) == Some(*value)
}

/// Reads the constants kept in slots that no callee can
/// reach, such as the address of the global offset table that
/// position-independent i386 code keeps in an ordinary register, and so in the
/// frame across a call.
/// The slot is stored to once, in the first block, and the function gives no frame address
/// away: a callee given one may write all of the object it lies in, below it too. The
/// address of the `offset_table` is of the compiler's own making and lies in no
/// object, so that its slot only has to be below what is given away. So is what a statement
/// stores that is a `page`, where each read only adds the low part of an address to it, and
/// that is stored before each read in whatever block.
fn forward_unshared(
    ir: &mut FunctionIr,
    offset_table: Option<u64>,
    page: &dyn Fn(&Stmt) -> bool,
) -> bool {
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let bytes = vlk_arch::arch::pointer_bytes(ir.isa);
    let volatile = VolatileSlots::of(ir);
    let mut uses = FrameUses::default();
    let mut stores: Vec<(i64, u8)> = Vec::new();
    let mut constants: Vec<Kept> = Vec::new();
    let mut calls = Vec::new();
    for (index, block) in ir.code.blocks.iter().enumerate() {
        for stmt in &block.stmts {
            if vlk_ir::ir::visit::statement_writes_register(stmt, sp)
                || matches!(
                    &stmt.kind,
                    StmtKind::Unsupported { .. } | StmtKind::Machine { .. }
                )
            {
                return false;
            }
            if let StmtKind::Store {
                addr, value, width, ..
            } = &stmt.kind
            {
                uses.of(value, sp);
                let Some(offset) = frame_slot(addr, 0, sp) else {
                    uses.of(addr, sp);
                    continue;
                };
                stores.push((offset, *width));
                if matches!(value, Expr::Const(..))
                    && *width == bytes
                    && !volatile.hold(Address::stack(offset), bytes)
                {
                    constants.push(Kept {
                        offset,
                        value: value.clone(),
                        // A load of the first block before the store would read
                        // what the slot held on entry.
                        first: index == 0
                            && !uses.loads.iter().any(|load| !apart(*load, (offset, bytes))),
                        page: page(stmt),
                    });
                }
                continue;
            }
            for operand in stmt.operands() {
                uses.of(operand, sp);
            }
            if let StmtKind::Call(call) = &stmt.kind {
                calls.push((
                    call,
                    call_reach(stmt, ir.declaration.convention, |addr| {
                        frame_slot(addr, 0, sp)
                    }),
                ));
            }
        }
    }
    constants.retain(|kept| {
        let offset = kept.offset;
        let slot = (offset, bytes);
        let spilled = kept
            .value
            .place()
            .is_some_and(|place| Some(place) == offset_table);
        offset + i64::from(bytes) <= uses.given.min(0)
            && (kept.page && uses.whole.iter().all(|load| apart(*load, slot))
                || kept.first && (spilled || uses.given == i64::MAX))
            && stores.iter().filter(|store| !apart(**store, slot)).count() == 1
            && calls.iter().all(|(call, reach)| match reach {
                Some(reach) => reach.keeps(offset, offset + i64::from(bytes)) == Some(true),
                None => written_arguments(call, &stores, bytes).is_some_and(|end| end <= offset),
            })
    });
    if constants.is_empty() {
        return false;
    }
    let mut changed = false;
    for stmt in ir.code.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
        for operand in stmt.operands_mut() {
            changed |= read_constants(operand, bytes, &constants, sp);
        }
    }
    changed
}

/// Where the stack arguments of a call whose arguments are not known end at the latest:
/// they follow one another from where the convention places the first, each in a word that
/// one of `stores` writes.
fn written_arguments(call: &Call, stores: &[(i64, u8)], bytes: u8) -> Option<i64> {
    let start = call.convention.stack_arguments()? - call.convention.pushed_by_call();
    let mut end = start.checked_sub_unsigned(call.stack_depth)?;
    while stores.iter().any(|store| !apart(*store, (end, bytes))) {
        end = end.checked_add(i64::from(bytes))?;
    }
    Some(end)
}

/// How the expressions of a function use its frame.
struct FrameUses {
    loads: Vec<(i64, u8)>,
    /// Those of `loads` read for more than to add 1 to 4095 to them.
    whole: Vec<(i64, u8)>,
    /// The lowest frame address used as a value; the lowest there is where
    /// one is computed from more than constants.
    /// Nothing says yet where the object it lies in ends, so a callee given
    /// it may write anything above.
    given: i64,
}

impl Default for FrameUses {
    fn default() -> Self {
        Self {
            loads: Vec::new(),
            whole: Vec::new(),
            given: i64::MAX,
        }
    }
}

impl FrameUses {
    fn of(&mut self, expr: &Expr, sp: RegisterIndex) {
        // An address may be kept to its 32 bits.
        let expr = vlk_ir::ir::visit::low_word(expr);
        if let Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
            ..
        } = expr
            && matches!(rhs.as_ref(), Expr::Const(1..=0xfff, _))
            && let Expr::Load { addr, width, .. } = lhs.as_ref()
            && let Some(offset) = frame_slot(addr, 0, sp)
        {
            self.loads.push((offset, *width));
        } else if let Expr::Load { addr, width, .. } = expr
            && let Some(offset) = frame_slot(addr, 0, sp)
        {
            self.loads.push((offset, *width));
            self.whole.push((offset, *width));
        } else if let Some(offset) = frame_slot(expr, 0, sp) {
            self.given = self.given.min(offset);
        } else {
            let children: Vec<&Expr> = vlk_ir::ir::visit::children(expr).into_iter().collect();
            if !matches!(expr, Expr::Load { .. })
                && children.len() > 1
                && children
                    .iter()
                    .any(|child| frame_slot(child, 0, sp).is_some())
            {
                self.given = i64::MIN;
            }
            for child in children {
                self.of(child, sp);
            }
        }
    }
}

fn read_constants(expr: &mut Expr, bytes: u8, constants: &[Kept], sp: RegisterIndex) -> bool {
    if let Expr::Load { addr, width, .. } = expr
        && *width == bytes
        && let Some(offset) = frame_slot(addr, 0, sp)
        && let Some(kept) = constants.iter().find(|kept| kept.offset == offset)
    {
        *expr = kept.value.clone().low(bytes * 8);
        return true;
    }
    let mut changed = false;
    for child in vlk_ir::ir::visit::children_mut(expr) {
        changed |= read_constants(child, bytes, constants, sp);
    }
    changed
}

fn replace(
    expr: &mut Expr,
    sp: RegisterIndex,
    pending: &mut Vec<StoredConstant>,
    preserved: &mut impl FnMut(usize) -> Option<usize>,
) -> bool {
    if pending.is_empty() {
        return false;
    }
    let mut changed = false;
    for child in vlk_ir::ir::visit::children_mut(expr) {
        changed |= replace(child, sp, pending, preserved);
    }
    if let Expr::Load {
        addr,
        width,
        signed,
    } = expr
        && let Some(offset) = frame_slot(addr, 0, sp)
        && let Some(position) = pending
            .iter()
            .position(|stored| stored.offset == offset && stored.width == *width)
    {
        let Some(first_call) = preserved(pending[position].first_call) else {
            pending.remove(position);
            return changed;
        };
        let stored = &mut pending[position];
        stored.first_call = first_call;
        let value = stored.value.clone().low(*width * 8);
        let extended = Expr::SignExtend {
            value: Box::new(value.clone()),
            width: *width,
        };
        *expr = match vlk_ir::ir::semantics::constant(&extended, &|_| None, &|_| None) {
            Some((value, origin)) if *signed => Expr::literal(value, origin),
            _ => value,
        };
        return true;
    }
    changed
}

/// Whether the function lifted as `blocks` calls nothing, always returns and stores only
/// below the stack pointer it was entered with.
pub(super) fn writes_only_frame(program: &Program, address: u64, blocks: &[Block]) -> bool {
    let image = program.image();
    let plain = blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .all(|stmt| match &stmt.kind {
            StmtKind::Store { addr, .. } => !matches!(addr, Expr::Const(..)),
            StmtKind::Assign { .. }
            | StmtKind::Brif { .. }
            | StmtKind::Br { .. }
            | StmtKind::Ret { .. } => true,
            _ => false,
        });
    if !plain || !closed_normal_flow(blocks, Edges::Any) {
        return false;
    }
    let convention = crate::lift::convention_of(program, address);
    let mut ir = FunctionIr::new(image.isa, convention, blocks.to_vec());
    ir.big_endian = crate::conventions::words::high_first(image);
    ir.frame.entry_alignment = super::lifted::entry_alignment(program, address);
    let sp = vlk_arch::arch::stack_pointer(image.isa);
    crate::passes::frame_slots::settle(&mut ir);
    if !closed_normal_flow(&ir.code.blocks, Edges::Any) {
        return false;
    }
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        match &stmt.kind {
            StmtKind::Store { addr, width, .. } => {
                if frame_slot(addr, 0, sp).is_none_or(|offset| {
                    offset
                        .checked_add(i64::from(*width))
                        .is_none_or(|end| end > 0)
                }) {
                    return false;
                }
            }
            StmtKind::Assign { dest, .. } if dest.index != sp => {}
            StmtKind::Brif { .. } | StmtKind::Br { .. } | StmtKind::Ret { .. } => {}
            _ => return false,
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A caller that keeps 5 at a slot of its frame, passes the slot's
    /// address to the function at 0x100 and returns the slot.
    #[test]
    fn a_frame_constant_is_kept_only_across_callees_that_write_their_own_frame() {
        use vlk_base::target::Isa;
        let sp = vlk_arch::arch::stack_pointer(Isa::X86_64);
        let slot = || Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(8));
        let rows: [(&str, &[u8], bool); 3] = [
            ("mov eax, 1; ret", &[0xb8, 1, 0, 0, 0, 0xc3], true),
            ("push rbx; pop rbx; ret", &[0x53, 0x5b, 0xc3], true),
            (
                "mov qword [rdi], 0; ret",
                &[0x48, 0xc7, 7, 0, 0, 0, 0, 0xc3],
                false,
            ),
        ];
        for ((name, callee, forwarded), width) in rows
            .into_iter()
            .flat_map(|row| [4, 8].map(|width| (row, width)))
        {
            let mut image =
                vlk_loader::loader::Image::from_code(Isa::X86_64, 0x100, callee.to_vec());
            image.functions.insert(
                0x100,
                vlk_loader::loader::Function {
                    addr: 0x100,
                    size: Some(callee.len() as u64),
                    size_estimated: false,
                    name: None,
                    aliases: Vec::new(),
                    sources: Vec::new(),
                    library: None,
                },
            );
            let program = Program::new(image);
            let mut ir = FunctionIr::single_block(
                Isa::X86_64,
                vec![
                    Stmt::assign(
                        vlk_ir::ir::RegRef::new(sp, 64),
                        Expr::bin(BinOp::Sub, Expr::reg(sp, 64), Expr::number(16)),
                    ),
                    Stmt::store(slot(), Expr::number(5), width),
                    Stmt::from(Call {
                        target: Some(0x100),
                        args: Some(vec![slot()]),
                        ..Call::new(
                            vlk_types::types::CallKind::Invoke,
                            vlk_types::types::Convention::SysV,
                        )
                    }),
                    Stmt::ret(Expr::load(slot(), width)),
                ],
            );
            forward(&mut ir, &program);
            let returned = ir
                .code
                .blocks
                .iter()
                .flat_map(|block| &block.stmts)
                .find_map(|stmt| match &stmt.kind {
                    StmtKind::Ret { value, .. } => Some(value),
                    _ => None,
                });
            assert_eq!(
                returned == Some(&Expr::number(5)),
                forwarded,
                "{name} {width}: {returned:?}"
            );
        }
    }

    #[test]
    fn constant_loads_keep_signed_operation_and_selection_widths() {
        use vlk_ir::ir::{Cond, semantics::mask};

        let sp = vlk_arch::arch::stack_pointer(vlk_base::target::Isa::X86_64);
        for width in [1, 2, 4] {
            let load = Expr::load(
                Expr::bin(BinOp::Sub, Expr::reg(sp, 64), Expr::number(8)),
                width,
            );
            let mut pending = vec![StoredConstant {
                offset: -8,
                width,
                value: Expr::number(vlk_ir::ir::semantics::mask(u32::from(width) * 8)),
                first_call: 0,
            }];
            let value = |expr: &Expr| vlk_ir::ir::semantics::evaluate(expr, &|_| None);
            let bits = u32::from(width) * 8;
            // -1 >> 1, -1 / 2 and -1 % 2 of the stored width.
            for (op, by, expected) in [
                (BinOp::Sar, 1, u64::MAX),
                (BinOp::DivS, 2, 0),
                (BinOp::ModS, 2, u64::MAX),
            ] {
                let mut expr = Expr::inferred(op, load.clone(), Expr::number(by));
                assert!(replace(&mut expr, sp, &mut pending, &mut |_| Some(0)));
                assert_eq!(value(&expr), Some(expected & mask(bits)), "{op:?}");
            }
            let mut expr = Expr::choice(
                Cond::Ge,
                load,
                Expr::number(0),
                Expr::number(1),
                Expr::number(0),
            );
            assert!(replace(&mut expr, sp, &mut pending, &mut |_| Some(0)));
            assert_eq!(value(&expr), Some(0));
        }
    }

    /// A table address kept below a local whose address a call takes.
    #[test]
    fn a_constant_below_every_address_given_away_is_read_after_a_call() {
        use vlk_base::target::Isa;
        let sp = vlk_arch::arch::stack_pointer(Isa::I386);
        let at =
            |offset: i64| Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset as u64));
        let store = |offset, value| Stmt::store(at(offset), value, 4);
        let load = |offset| Expr::load(at(offset), 4);
        let masked = Expr::bin(BinOp::And, at(-8), Expr::number(0xffff_ffff));
        let indexed = Expr::bin(BinOp::Add, at(-8), Expr::reg(1, 64));
        let table = || Expr::address(0x2000);
        let passed = || Some(vec![load(-28)]);
        for (name, before, args, depth, after, read) in [
            (
                "a local above",
                store(-28, masked),
                passed(),
                28,
                None,
                true,
            ),
            (
                "a local below",
                store(-28, at(-20)),
                passed(),
                28,
                None,
                false,
            ),
            (
                "an indexed address",
                store(-28, indexed),
                passed(),
                28,
                None,
                false,
            ),
            (
                "stored to again",
                store(-28, at(-8)),
                passed(),
                28,
                Some(store(-16, Expr::number(1))),
                false,
            ),
            (
                "the callee's argument",
                store(-12, Expr::number(1)),
                Some(vec![table()]),
                16,
                None,
                false,
            ),
            (
                "perhaps an argument of a call whose arguments are not known",
                store(-20, Expr::number(1)),
                None,
                20,
                None,
                false,
            ),
            (
                "past a word no argument is written to",
                store(-24, Expr::number(1)),
                None,
                24,
                None,
                true,
            ),
        ] {
            let call = Stmt::from(Call {
                target: Some(0x1000),
                args,
                stack_depth: depth,
                ..Call::new(
                    vlk_types::types::CallKind::Invoke,
                    vlk_types::types::Convention::Cdecl,
                )
            });
            let mut stmts = vec![store(-16, table()), before, call];
            stmts.extend(after);
            stmts.push(Stmt::ret(load(-16)));
            let mut ir = FunctionIr::single_block(Isa::I386, stmts);
            // Any other constant may be a member of the object the address lies in.
            let given = name == "a local above";
            let mut other = ir.clone();
            assert_eq!(
                forward_unshared(&mut other, None, &|_| false),
                read && !given,
                "{name}"
            );
            assert_eq!(
                forward_unshared(&mut ir, Some(0x2000), &|_| false),
                read,
                "{name}"
            );
            let Some(Stmt {
                kind: StmtKind::Ret { value, .. },
                ..
            }) = ir.code.blocks[0].stmts.last()
            else {
                panic!("{name}");
            };
            assert_eq!(*value == table(), read, "{name}");
        }
    }

    /// A later block keeps an address at `sp + 8`, passes that of the local above it to a
    /// callee and reads `[kept, #0xe38]`.
    #[test]
    fn only_a_page_the_code_adds_to_is_read_after_a_call_given_a_local_above() {
        use vlk_base::target::Isa;
        const ADRP_X8: u32 = 0xf000_0008; // adrp x8, 0x4000 from the page at 0x1000
        const ADD_X8: u32 = 0x9100_0108; // add x8, x8, #0
        const NOP: u32 = 0xd503_201f;
        const STR_X8: u32 = 0xf900_07e8; // str x8, [sp, #8]
        let sp = vlk_arch::arch::stack_pointer(Isa::AArch64);
        let at = |offset: i64| {
            let offset = Expr::number((offset + 48) as u64);
            Expr::bin(BinOp::Add, Expr::reg(sp, 64), offset)
        };
        let held = || Expr::load(at(-40), 8);
        let field = || Expr::load(Expr::bin(BinOp::Add, held(), Expr::number(0xe38)), 8);
        let page = [ADRP_X8, STR_X8];
        let rows: [(&str, &[u32], Expr, bool); 6] = [
            ("a page", &page, field(), true),
            // struct { char *start; long n; } s = { object, 1 }; f(&s.n); s.start[0xe38],
            // where `object` begins at the page and f sets the member before the one it is
            // given: the code states the low part of the address of an object.
            (
                "an object at a page",
                &[ADRP_X8, ADD_X8, STR_X8],
                field(),
                false,
            ),
            ("not right after", &[ADRP_X8, NOP, STR_X8], field(), false),
            ("read whole", &page, held(), false),
            (
                "handed on too",
                &page,
                Expr::bin(BinOp::Xor, field(), held()),
                false,
            ),
            (
                "an index added",
                &page,
                Expr::load(Expr::bin(BinOp::Add, held(), Expr::reg(1, 64)), 8),
                false,
            ),
        ];
        for (name, code, last, read) in rows {
            let bytes = code.iter().flat_map(|word| word.to_le_bytes()).collect();
            let image = Image::from_code(Isa::AArch64, 0x1000, bytes);
            let kept = Stmt {
                at: Some(0x1000 + 4 * (code.len() as u64 - 1)),
                ..Stmt::store(at(-40), Expr::address(0x4000), 8)
            };
            let call = Call {
                args: Some(vec![at(-32)]),
                stack_depth: 48,
                ..Call::to(0x2000, vlk_types::types::Convention::Aapcs64)
            };
            let mut ir = crate::testing::function(
                Isa::AArch64,
                vec![
                    vec![
                        Stmt::assign(
                            vlk_ir::ir::RegRef::new(sp, 64),
                            Expr::bin(BinOp::Sub, Expr::reg(sp, 64), Expr::number(48)),
                        ),
                        Stmt::store(at(-32), Expr::number(1), 8),
                    ],
                    vec![kept, Stmt::from(call), Stmt::ret(last)],
                ],
            );
            forward(&mut ir, &Program::new(image));
            let Some(StmtKind::Ret { value, .. }) =
                ir.code.blocks[1].stmts.last().map(|stmt| &stmt.kind)
            else {
                panic!("{name}");
            };
            let in_frame = vlk_ir::ir::visit::reads_register(value, sp);
            assert_eq!(!in_frame, read, "{name}");
        }
    }
}
