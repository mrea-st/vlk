use rustc_hash::FxHashSet;
use vlk_arch::arch::RegisterIndex;

use super::Summaries;
use vlk_ir::ir::cfg::{Cfg, Place};
use vlk_ir::ir::frame::{Address, Frame, Rules, State, Value};
use vlk_ir::ir::{BinOp, Block, Call, Expr, Stmt, StmtKind, visit};
use vlk_program::program::{Program, Summary};
use vlk_types::types::Convention;

/// The address and the width of each result that a function of `summary` leaves past its
/// stack arguments, from the stack pointer `sp` as it is `pushed` bytes above its value
/// on entry.
pub(crate) fn stack_result_places(
    summary: &Summary,
    convention: Convention,
    sp: RegisterIndex,
    pushed: i64,
) -> impl Iterator<Item = (Expr, u8)> {
    // The summary counts from the first argument.
    let first = convention.stack_arguments().map(|start| start - pushed);
    summary
        .stack_results
        .into_iter()
        .take_while(|(_, width)| *width != 0)
        .filter_map(move |(offset, width)| {
            let address = match (first? + i64::from(offset)) as u64 {
                0 => Expr::reg(sp, 64),
                offset => Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset)),
            };
            Some((address, width))
        })
}

/// What a call to `target` under Go's assembly ABI leaves past its stack
/// arguments: its results, stored from the registers the convention moves
/// them through, so the caller's loads of them read the call's results.
pub(crate) fn stored_stack_results(
    program: &Program,
    summaries: Summaries<'_>,
    target: u64,
) -> Vec<Stmt> {
    let convention = crate::lift::convention_of(program, target);
    if !convention.go_assembly() {
        return Vec::new();
    }
    let sp = vlk_arch::arch::stack_pointer(program.image().isa);
    let pushed = convention.pushed_by_call();
    stack_result_places(&summaries(target), convention, sp, pushed)
        .zip(convention.results())
        .map(|((addr, width), register)| Stmt::store(addr, Expr::reg(*register, 64), width))
        .collect()
}

/// A result a call left on the stack of its caller, and in a register.
struct Field {
    address: Address,
    width: u8,
    register: RegisterIndex,
    /// The statement that stores it.
    stored: Place,
    /// Whether the register still holds it.
    held: bool,
    /// Whether the slot does.
    open: bool,
    /// Whether something reads the slot.
    needed: bool,
}

impl Field {
    /// Whether a read of `width` bytes at `addr` may see the slot.
    fn read_by(&self, state: &State, addr: &Expr, width: u8) -> bool {
        match state.value(addr) {
            Value::At(address) if address.in_frame() => {
                !address.apart(width, self.address, self.width)
            }
            value => value == Value::MayPoint,
        }
    }

    /// Whether `stmt` stores over the slot: over all of it, or over a part.
    fn overwritten(&self, state: &State, stmt: &Stmt) -> Option<bool> {
        let StmtKind::Store { addr, width, .. } = &stmt.kind else {
            return None;
        };
        let at = state.value(addr).in_frame()?;
        if at.apart(*width, self.address, self.width) {
            return None;
        }
        let end = |address: Address, width: u8| address.offset.saturating_add(i64::from(width));
        Some(
            at.base == self.address.base
                && at.offset <= self.address.offset
                && end(self.address, self.width) <= end(at, *width),
        )
    }
}

/// A caller of Go's assembly ABI reads results right after the call; each such read
/// takes the register `stored_stack_results` stored it from, while that still holds it.
pub(super) fn take_stack_results(
    blocks: &mut [Block],
    program: &Program,
    summaries: Summaries<'_>,
    function: u64,
) {
    let calls: Vec<(Place, usize)> = blocks
        .iter()
        .enumerate()
        .flat_map(|(block, code)| {
            code.stmts
                .iter()
                .enumerate()
                .filter_map(move |(position, stmt)| match &stmt.kind {
                    StmtKind::Call(call)
                        if let Call {
                            target: Some(target),
                            convention,
                            ..
                        } = &**call
                            && convention.go_assembly() =>
                    {
                        let stored = stored_stack_results(program, summaries, *target).len();
                        (stored != 0).then_some((Place { block, position }, stored))
                    }
                    _ => None,
                })
        })
        .collect();
    if calls.is_empty() {
        return;
    }
    let cfg = Cfg::normal(blocks);
    let image = program.image();
    let rules = Rules::new(
        image.isa,
        crate::lift::language_convention(image, function),
        None,
    );
    let frame = Frame::new(blocks, &cfg, rules);
    // Only taken away at the end: a statement is known by its place.
    let mut unread = FxHashSet::default();
    for (call, stored) in calls {
        // A block only a jump of unknown target leads to is followed alone.
        let entry = frame.entry(call.block);
        let mut state = entry.unwrap_or_else(|| frame.start()).clone();
        let stmts = &mut blocks[call.block].stmts;
        for (position, stmt) in stmts.iter().enumerate().take(call.position + 1) {
            state.step(Place { position, ..call }, stmt);
        }
        let mut fields = Vec::new();
        for (position, stmt) in stmts.iter_mut().enumerate().skip(call.position + 1) {
            let at = Place { position, ..call };
            if fields.len() < stored {
                let StmtKind::Store {
                    addr,
                    value: Expr::Reg { index, .. },
                    width,
                    ..
                } = &stmt.kind
                else {
                    break;
                };
                let Some(address) = state.value(addr).in_frame() else {
                    break;
                };
                fields.push(Field {
                    address,
                    width: *width,
                    register: *index,
                    stored: at,
                    held: true,
                    open: true,
                    needed: false,
                });
                state.step(at, stmt);
                continue;
            }
            for operand in stmt.operands_mut() {
                take_result_reads(operand, &state, &mut fields);
            }
            for field in fields.iter_mut().filter(|field| field.open) {
                if let Some(whole) = field.overwritten(&state, stmt) {
                    // Overwritten in part, the rest may still be read.
                    field.needed |= !whole;
                    field.open = false;
                }
                field.held &= !visit::statement_writes_register(stmt, field.register);
            }
            state.step(at, stmt);
        }
        if fields.len() != stored {
            continue;
        }
        for field in fields {
            let read = field.needed
                || field.open
                    && if entry.is_some() {
                        read_later(blocks, &cfg, &frame, call.block, &field)
                    } else {
                        cfg.leaves(call.block) || !cfg.successors[call.block].is_empty()
                    };
            if !read {
                unread.insert(field.stored);
            }
        }
    }
    for (block, code) in blocks.iter_mut().enumerate() {
        let mut positions = 0..;
        code.stmts.retain(|_| {
            let position = positions.next().expect("no end");
            !unread.contains(&Place { block, position })
        });
    }
}

fn take_result_reads(expr: &mut Expr, state: &State, fields: &mut [Field]) {
    if let Expr::Load {
        addr,
        width,
        signed,
    } = expr
    {
        let address = state.value(addr).in_frame();
        for field in fields.iter_mut().filter(|field| field.open) {
            if field.held && address == Some(field.address) && *width == field.width {
                let register = Expr::reg(field.register, 8 * *width);
                *expr = if *signed {
                    Expr::SignExtend {
                        value: Box::new(register),
                        width: *width,
                    }
                } else {
                    register
                };
                return;
            }
            field.needed |= field.read_by(state, addr, *width);
        }
    }
    for child in visit::children_mut(expr) {
        take_result_reads(child, state, fields);
    }
}

/// Whether some path from the end of the block `from` may load the field before
/// storing over all of it or returning.
fn read_later(blocks: &[Block], cfg: &Cfg, frame: &Frame, from: usize, field: &Field) -> bool {
    if cfg.leaves(from) {
        return true;
    }
    let mut seen = vec![false; blocks.len()];
    let mut work = cfg.successors[from].to_vec();
    'blocks: while let Some(block) = work.pop() {
        if std::mem::replace(&mut seen[block], true) {
            continue;
        }
        let Some(mut state) = frame.entry(block).cloned() else {
            return true;
        };
        for (position, stmt) in blocks[block].stmts.iter().enumerate() {
            if visit::statement_loads(stmt)
                .into_iter()
                .any(|(addr, width)| field.read_by(&state, addr, width))
            {
                return true;
            }
            if field.overwritten(&state, stmt) == Some(true) {
                continue 'blocks;
            }
            state.step(Place { block, position }, stmt);
        }
        if cfg.leaves(block) {
            return true;
        }
        work.extend(&cfg.successors[block]);
    }
    false
}
