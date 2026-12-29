//! What the registers hold at a call of a variadic library function that nothing tells the
//! arguments of.

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::cfg::{self, Cfg};
use vlk_ir::ir::{BinOp, Expr, FunctionIr, Operation, Stmt, StmtKind};
use vlk_loader::loader::Image;
use vlk_types::types::{Convention, Registers};

use super::Consumed;

/// The registers written since the previous call. One that code checks where it lies for the
/// call stays an argument; one that another argument is made from may be no more than that.
#[derive(Clone, Default)]
pub(super) struct Held {
    on_every_way: Registers,
    /// What may hold an argument: written on some way, or left as the function was entered.
    on_some_way: Registers,
    /// What the register holds in which `SysV` code tells how many floats it passes.
    floats: Option<u64>,
}

/// What the code of a function goes by.
#[derive(Clone, Copy)]
struct Rules<'a> {
    convention: Convention,
    /// The register that tells how many floats a call passes.
    counter: Option<RegisterIndex>,
    consumed: &'a Consumed,
}

impl Held {
    fn entered(convention: Convention) -> Self {
        let registers = convention.arguments().iter();
        Self {
            on_some_way: (registers.chain(convention.float_arguments()).copied()).collect(),
            ..Self::default()
        }
    }

    fn step(&mut self, rules: Rules<'_>, stmt: &Stmt) {
        let Rules {
            convention,
            counter,
            consumed,
        } = rules;
        if stmt.call().is_some() {
            *self = Self::default();
            return;
        }
        let assigned = match &stmt.kind {
            StmtKind::Assign { dest, value } => Some((dest.index, value)),
            _ => None,
        };
        if consumed.unoptimized
            || assigned.is_some_and(|(register, _)| convention.arguments().contains(&register))
        {
            for register in vlk_ir::ir::visit::statement_reads(stmt) {
                self.on_every_way.remove(register);
                if consumed.unoptimized {
                    self.on_some_way.remove(register);
                }
            }
        }
        vlk_ir::ir::visit::for_each_write(stmt, |register| {
            // A constant may have taken the place of the register in what was made from it.
            if consumed.unoptimized && consumed.reads_write(stmt, register) {
                self.on_every_way.remove(register);
                self.on_some_way.remove(register);
            } else {
                self.on_every_way.insert(register);
                self.on_some_way.insert(register);
            }
            if counter == Some(register) {
                self.floats = None;
            }
        });
        match assigned {
            Some((register, Expr::Const(value, _))) if counter == Some(register) => {
                self.floats = Some(value & 0xff);
            }
            Some((
                register,
                Expr::Apply {
                    op: Operation::Undefined,
                    ..
                },
            )) => {
                self.on_every_way.remove(register);
                self.on_some_way.remove(register);
            }
            _ => {}
        }
    }

    fn join(&mut self, other: &Self) -> bool {
        let every = self.on_every_way.intersection(other.on_every_way);
        let some = self.on_some_way.union(other.on_some_way);
        let floats = self.floats.filter(|_| self.floats == other.floats);
        let changed =
            every != self.on_every_way || some != self.on_some_way || floats != self.floats;
        *self = Self {
            on_every_way: every,
            on_some_way: some,
            floats,
        };
        changed
    }

    /// How many of `registers` the call passes that is known to pass `known`, and whether that
    /// is not sure.
    pub(super) fn integers(&self, registers: &[RegisterIndex], known: usize) -> (usize, bool) {
        let further = registers[known..].iter();
        let further = further.take_while(|register| self.on_every_way.contains(**register));
        let count = known + further.count();
        let next = registers.get(count);
        let open = next.is_some_and(|register| self.on_some_way.contains(*register));
        (count, open || count != known)
    }

    /// How many floats the call passes in registers of their own, where that is known.
    pub(super) fn floats(&self, convention: Convention) -> Option<usize> {
        let registers = convention.float_arguments();
        if convention == Convention::SysV {
            return Some(usize::try_from(self.floats?).ok()?.min(registers.len()));
        }
        let first = registers.first();
        (!first.is_some_and(|register| self.on_some_way.contains(*register))).then_some(0)
    }
}

/// Whether nothing tells the arguments of the call `stmt`, and it reaches a variadic library
/// function that takes them in registers.
fn is_open(image: &Image, stmt: &Stmt) -> bool {
    stmt.call().is_some_and(|call| {
        call.args.is_none()
            && !call.convention.arguments().is_empty()
            && !call.convention.further_on_stack()
    }) && vlk_prototypes::prototypes::called(image, stmt)
        .is_some_and(|prototype| prototype.variadic)
}

/// The register whose low bits `value` holds.
fn low_bits(value: &Expr) -> Option<RegisterIndex> {
    let Expr::Bin {
        op: BinOp::And,
        lhs,
        rhs,
        ..
    } = value
    else {
        return None;
    };
    match (&**lhs, &**rhs) {
        (Expr::Reg { index, .. }, Expr::Const(..)) => Some(*index),
        _ => None,
    }
}

/// The register that `stmt` moves to another one, as it is or its low bits.
fn moved(stmt: &Stmt) -> Option<RegisterIndex> {
    match &stmt.kind {
        StmtKind::Assign {
            value: Expr::Reg { index, .. },
            ..
        } => Some(*index),
        StmtKind::Assign {
            value: Expr::SignExtend { value, .. },
            ..
        } => low_bits(value),
        StmtKind::Assign { value, .. } => low_bits(value),
        _ => None,
    }
}

/// The register whose low bits `stmt` moves to the register of a `result`.
fn narrowed(stmt: &Stmt, result: Option<&RegisterIndex>) -> Option<RegisterIndex> {
    match &stmt.kind {
        StmtKind::Assign { dest, value } if result == Some(&dest.index) => low_bits(value),
        _ => None,
    }
}

/// Whether the function has such calls and keeps a frame pointer, and no block reads a value
/// that another left in a register, but a result: unoptimized code puts every value back in
/// memory, so none is an argument twice from one register. A value that depends on a condition
/// waits in one until it is moved to that of its argument.
pub(super) fn unoptimized_with_open_calls(ir: &FunctionIr, image: &Image) -> bool {
    let blocks = &ir.code.blocks;
    let stmts = || blocks.iter().flat_map(|block| &block.stmts);
    if !stmts().any(|stmt| is_open(image, stmt)) {
        return false;
    }
    let stack = vlk_arch::arch::stack_pointer(ir.isa);
    let frame = vlk_arch::arch::frame_pointer(ir.isa);
    let apart = |register| [stack, frame].contains(&register);
    let convention = ir.declaration.convention;
    let arguments = convention.arguments();
    let result = convention.results().first();
    let mut holds: Registers = arguments.iter().copied().collect();
    for stmt in stmts() {
        if let StmtKind::Assign { dest, .. } = &stmt.kind {
            holds.insert(dest.index);
        }
    }
    let mut framed = false;
    blocks.iter().enumerate().all(|(index, block)| {
        let mut set = Registers::default();
        block.stmts.iter().all(|stmt| {
            let mut reads = FxHashSet::default();
            let mut addresses = FxHashSet::default();
            // An argument between others may have needed blocks of its own.
            let through = stmt.call().and_then(|call| call.through.as_ref());
            let operands = stmt.operands().into_iter();
            let operands = operands.filter(|_| stmt.call().is_none()).chain(through);
            for operand in operands {
                vlk_ir::ir::visit::collect_used(operand, &mut reads);
            }
            if let StmtKind::Store { addr, .. } = &stmt.kind {
                vlk_ir::ir::visit::collect_used(addr, &mut addresses);
            }
            let first = index == 0;
            framed |= first
                && matches!(&stmt.kind, StmtKind::Assign { dest, .. } if dest.index == frame)
                && reads.contains(&stack);
            // The first block saves what the function was entered with, a narrow parameter
            // through another register.
            let stores = !addresses.is_empty() && addresses.iter().all(|register| apart(*register));
            let narrows = || narrowed(stmt, result).is_some_and(|from| arguments.contains(&from));
            let saves = first && (stores || narrows());
            let waited = moved(stmt).filter(|_| !first);
            let kept = saves
                || matches!(stmt.kind, StmtKind::Ret { .. })
                || reads.iter().all(|register| {
                    apart(*register)
                        || result == Some(register)
                        || !holds.contains(*register)
                        || set.contains(*register)
                        || waited == Some(*register)
                });
            vlk_ir::ir::visit::for_each_write(stmt, |register| set.insert(register));
            kept
        })
    }) && framed
}

/// What the registers hold at each such call, by its block and its address: copies of a call
/// that several ways shared have one address.
pub(super) fn held_at_calls(
    ir: &FunctionIr,
    image: &Image,
    flow: &Cfg,
    consumed: &Consumed,
) -> FxHashMap<(usize, u64), Held> {
    let open = |stmt: &Stmt| is_open(image, stmt);
    let mut found = FxHashMap::default();
    let blocks = &ir.code.blocks;
    if !blocks.iter().flat_map(|block| &block.stmts).any(open) {
        return found;
    }
    let convention = ir.declaration.convention;
    let counter = Some(Convention::SysV)
        .filter(|counting| convention == *counting)
        .and_then(|convention| convention.call_extra().first().copied());
    let rules = Rules {
        convention,
        counter,
        consumed,
    };
    // Unoptimized code puts the parameters in memory, so none is left for a call.
    let entered = if consumed.unoptimized {
        Held::default()
    } else {
        Held::entered(convention)
    };
    let mut analysis = cfg::analysis(
        |held: &mut Held, _, stmt| held.step(rules, stmt),
        |known: &mut Held, other: &Held| known.join(other),
    );
    let entries = cfg::forward(&mut analysis, blocks, flow, [(0, entered)]);
    cfg::visit(&mut analysis, blocks, &entries, |held, place, stmt| {
        if let Some(at) = stmt.at.filter(|_| open(stmt)) {
            found.insert((place.block, at), held.clone());
        }
    });
    found
}
