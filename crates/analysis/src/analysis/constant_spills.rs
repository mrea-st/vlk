//! Constant frame values kept across calls that cannot write the caller's memory.

use crate::passes::frame_slots::{apart, frame_slot};
use vlk_ir::ir::memory::call_reach;
use vlk_ir::ir::{Block, Call, Expr, FunctionIr, Stmt, StmtKind};
use vlk_program::program::Program;

struct StoredConstant {
    offset: i64,
    width: u8,
    value: Expr,
    first_call: usize,
}

pub(super) fn forward(ir: &mut FunctionIr, program: &Program) {
    if forward_unshared(ir) {
        crate::passes::simplify::simplify(ir);
    }
    if !ir
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| matches!(&stmt.kind, StmtKind::Call(_)))
    {
        return;
    }
    if !ir.blocks.iter().any(|block| {
        block.stmts.iter().any(|stmt| {
            matches!(
                &stmt.kind,
                StmtKind::Store {
                    value: Expr::Const(..),
                    ..
                }
            )
        })
    }) {
        return;
    }
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let frames = crate::passes::frame_slots::displacements(ir);
    let call_frames: Vec<Vec<Option<i64>>> = ir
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
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| vlk_ir::ir::visit::statement_writes_register(stmt, sp))
    {
        return;
    }
    let mut changed = false;
    for (block, frames) in normalized.blocks.iter_mut().zip(call_frames) {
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
                    if matches!(width, 1 | 2 | 4 | 8) && matches!(value, Expr::Const(..)) {
                        pending.push(StoredConstant {
                            offset,
                            width: *width,
                            value: value.clone(),
                            first_call: calls.len(),
                        });
                    }
                }
                StmtKind::Call(Call {
                    target: Some(target),
                    kind: vlk_types::types::CallKind::Invoke,
                    ..
                }) => {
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

/// Reads the constants the first block keeps in slots that no callee can
/// reach, such as the address of the global offset table that
/// position-independent i386 code keeps in an ordinary register, and so in the
/// frame across a call.
/// The slot is stored to once and lies below every frame address the
/// function gives away: a callee may write what it was given from its
/// address on and the slots of its own arguments, and nothing else.
fn forward_unshared(ir: &mut FunctionIr) -> bool {
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let bytes = vlk_arch::arch::pointer_bytes(ir.isa);
    let mut uses = FrameUses::default();
    let mut stores: Vec<(i64, u8)> = Vec::new();
    let mut constants: Vec<(i64, Expr)> = Vec::new();
    let mut calls = Vec::new();
    for (index, block) in ir.blocks.iter().enumerate() {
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
                // A load of the first block before the store would read
                // what the slot held on entry.
                if matches!(value, Expr::Const(..))
                    && index == 0
                    && *width == bytes
                    && !uses.loads.iter().any(|load| !apart(*load, (offset, bytes)))
                {
                    constants.push((offset, value.clone()));
                }
                continue;
            }
            for operand in stmt.operands() {
                uses.of(operand, sp);
            }
            if let StmtKind::Call(call) = &stmt.kind {
                calls.push((
                    call,
                    call_reach(stmt, ir.convention, |addr| frame_slot(addr, 0, sp)),
                ));
            }
        }
    }
    constants.retain(|(offset, _)| {
        let slot = (*offset, bytes);
        offset + i64::from(bytes) <= uses.given.min(0)
            && stores.iter().filter(|store| !apart(**store, slot)).count() == 1
            && calls.iter().all(|(call, reach)| match reach {
                Some(reach) => reach.keeps(*offset, offset + i64::from(bytes)) == Some(true),
                None => written_arguments(call, &stores, bytes).is_some_and(|end| end <= *offset),
            })
    });
    if constants.is_empty() {
        return false;
    }
    let mut changed = false;
    for stmt in ir.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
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
            given: i64::MAX,
        }
    }
}

impl FrameUses {
    fn of(&mut self, expr: &Expr, sp: u16) {
        // An address may be kept to its 32 bits.
        let expr = vlk_ir::ir::visit::low_word(expr);
        if let Expr::Load { addr, width, .. } = expr
            && let Some(offset) = frame_slot(addr, 0, sp)
        {
            self.loads.push((offset, *width));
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

fn read_constants(expr: &mut Expr, bytes: u8, constants: &[(i64, Expr)], sp: u16) -> bool {
    if let Expr::Load { addr, width, .. } = expr
        && *width == bytes
        && let Some(offset) = frame_slot(addr, 0, sp)
        && let Some((_, value)) = constants.iter().find(|(slot, _)| *slot == offset)
    {
        *expr = value.clone().low(bytes * 8);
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
    sp: u16,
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
    if !plain || !closed_control_flow(blocks) {
        return false;
    }
    let convention = crate::lift::convention_of(program, address);
    let mut ir = FunctionIr::new(image.isa, convention, blocks.to_vec());
    ir.entry_alignment = super::lifted::entry_alignment(program, address);
    let sp = vlk_arch::arch::stack_pointer(image.isa);
    crate::passes::frame_slots::settle(&mut ir);
    if !closed_control_flow(&ir.blocks) {
        return false;
    }
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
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

fn closed_control_flow(blocks: &[Block]) -> bool {
    if blocks.is_empty() {
        return false;
    }
    for (index, block) in blocks.iter().enumerate() {
        let target_exists = |target| blocks.iter().any(|block| block.start == target);
        let closed_control_flow = match block.stmts.last() {
            Some(Stmt {
                kind: StmtKind::Ret { .. },
                ..
            }) => true,
            Some(
                Stmt {
                    kind: StmtKind::BrIndirect { .. },
                    ..
                }
                | Stmt {
                    kind: StmtKind::Switch { .. },
                    ..
                }
                | Stmt {
                    kind: StmtKind::BrifFlags { .. },
                    ..
                },
            ) => false,
            Some(Stmt {
                kind: StmtKind::Br { target, .. },
                ..
            }) => target_exists(*target),
            Some(Stmt {
                kind: StmtKind::Brif { target, .. },
                ..
            }) => target_exists(*target) && index + 1 < blocks.len(),
            _ => index + 1 < blocks.len(),
        };
        if !closed_control_flow {
            return false;
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use vlk_ir::ir::BinOp;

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
                        vlk_ir::ir::RegRef {
                            index: sp,
                            width: 64,
                        },
                        Expr::bin(BinOp::Sub, Expr::reg(sp, 64), Expr::number(16)),
                    ),
                    Stmt::store(slot(), Expr::number(5), width),
                    Stmt {
                        at: None,
                        kind: StmtKind::Call(Call {
                            target: Some(0x100),
                            args: Some(vec![slot()]),
                            ..Call::new(
                                vlk_types::types::CallKind::Invoke,
                                vlk_types::types::Convention::SysV,
                            )
                        }),
                    },
                    Stmt::ret(Expr::Load {
                        addr: Box::new(slot()),
                        width,
                        signed: false,
                    }),
                ],
            );
            forward(&mut ir, &program);
            let returned = ir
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
            let load = Expr::Load {
                addr: Box::new(Expr::bin(BinOp::Sub, Expr::reg(sp, 64), Expr::number(8))),
                width,
                signed: false,
            };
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
                let mut expr = Expr::bin(op, load.clone(), Expr::number(by));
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

    #[test]
    fn frame_only_callees_require_closed_control_flow() {
        let mut blocks = vec![Block {
            start: 16,
            stmts: Vec::new(),
        }];
        assert!(!closed_control_flow(&blocks));
        blocks[0].stmts.push(Stmt::branch(32));
        assert!(!closed_control_flow(&blocks));
        blocks.push(Block {
            start: 32,
            stmts: vec![Stmt::ret(Expr::number(0))],
        });
        assert!(closed_control_flow(&blocks));
        blocks[1].stmts = vec![Stmt::brif(
            vlk_ir::ir::Cond::Eq,
            Expr::number(0),
            Expr::number(0),
            16,
        )];
        assert!(!closed_control_flow(&blocks));
    }

    /// A table address kept below a local whose address a call takes.
    #[test]
    fn a_constant_below_every_address_given_away_is_read_after_a_call() {
        use vlk_base::target::Isa;
        let sp = vlk_arch::arch::stack_pointer(Isa::I386);
        let at =
            |offset: i64| Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset as u64));
        let store = |offset, value| Stmt::store(at(offset), value, 4);
        let load = |offset| Expr::Load {
            addr: Box::new(at(offset)),
            width: 4,
            signed: false,
        };
        let masked = Expr::bin(BinOp::And, at(-8), Expr::number(0xffff_ffff));
        let indexed = Expr::bin(BinOp::Add, at(-8), Expr::reg(1, 64));
        let table = || Expr::number(0x2000);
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
            let call = Stmt {
                at: None,
                kind: StmtKind::Call(Call {
                    target: Some(0x1000),
                    args,
                    stack_depth: depth,
                    ..Call::new(
                        vlk_types::types::CallKind::Invoke,
                        vlk_types::types::Convention::Cdecl,
                    )
                }),
            };
            let mut stmts = vec![store(-16, table()), before, call];
            stmts.extend(after);
            stmts.push(Stmt::ret(load(-16)));
            let mut ir = FunctionIr::single_block(Isa::I386, stmts);
            assert_eq!(forward_unshared(&mut ir), read, "{name}");
            let Some(Stmt {
                kind: StmtKind::Ret { value, .. },
                ..
            }) = ir.blocks[0].stmts.last()
            else {
                panic!("{name}");
            };
            assert_eq!(*value == table(), read, "{name}");
        }
    }
}
