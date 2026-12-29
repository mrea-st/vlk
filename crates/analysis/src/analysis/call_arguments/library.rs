//! What the registers hold at a call of a variadic library function that nothing tells the
//! arguments of.

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::cfg::{self, Cfg};
use vlk_ir::ir::{Expr, FunctionIr, Operation, Stmt, StmtKind};
use vlk_loader::loader::Image;
use vlk_types::types::{Convention, Registers};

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
struct Rules {
    convention: Convention,
    /// The register that tells how many floats a call passes.
    counter: Option<RegisterIndex>,
    unoptimized: bool,
}

impl Held {
    fn entered(convention: Convention) -> Self {
        let registers = convention.arguments().iter();
        Self {
            on_some_way: (registers.chain(convention.float_arguments()).copied()).collect(),
            ..Self::default()
        }
    }

    fn step(&mut self, rules: Rules, stmt: &Stmt) {
        let Rules {
            convention,
            counter,
            unoptimized,
        } = rules;
        if stmt.call().is_some() {
            *self = Self::default();
            return;
        }
        let assigned = match &stmt.kind {
            StmtKind::Assign { dest, value } => Some((dest.index, value)),
            _ => None,
        };
        if assigned.is_some_and(|(register, _)| convention.arguments().contains(&register)) {
            for register in vlk_ir::ir::visit::statement_reads(stmt) {
                self.on_every_way.remove(register);
                if unoptimized {
                    self.on_some_way.remove(register);
                }
            }
        }
        vlk_ir::ir::visit::for_each_write(stmt, |register| {
            self.on_every_way.insert(register);
            self.on_some_way.insert(register);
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

/// Whether the function has such calls and keeps a frame pointer, and no block reads a value
/// that another left in a register, but a result: unoptimized code puts every value back in
/// memory, so none is an argument twice from one register.
pub(super) fn unoptimized_with_open_calls(ir: &FunctionIr, image: &Image) -> bool {
    let blocks = &ir.code.blocks;
    let stmts = || blocks.iter().flat_map(|block| &block.stmts);
    if !stmts().any(|stmt| is_open(image, stmt)) {
        return false;
    }
    let stack = vlk_arch::arch::stack_pointer(ir.isa);
    let frame = vlk_arch::arch::frame_pointer(ir.isa);
    let apart = |register| [stack, frame].contains(&register);
    let arguments = ir.declaration.convention.arguments();
    let result = ir.declaration.convention.results().first();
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
            for operand in stmt.operands() {
                vlk_ir::ir::visit::collect_used(operand, &mut reads);
            }
            if let StmtKind::Store { addr, .. } = &stmt.kind {
                vlk_ir::ir::visit::collect_used(addr, &mut addresses);
            }
            let first = index == 0;
            framed |= first
                && matches!(&stmt.kind, StmtKind::Assign { dest, .. } if dest.index == frame)
                && reads.contains(&stack);
            // The first block saves what the function was entered with.
            let saves =
                first && !addresses.is_empty() && addresses.iter().all(|register| apart(*register));
            let kept = saves
                || matches!(stmt.kind, StmtKind::Ret { .. })
                || reads.iter().all(|register| {
                    apart(*register)
                        || result == Some(register)
                        || !holds.contains(*register)
                        || set.contains(*register)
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
    unoptimized: bool,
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
        unoptimized,
    };
    let mut analysis = cfg::analysis(
        |held: &mut Held, _, stmt| held.step(rules, stmt),
        |known: &mut Held, other: &Held| known.join(other),
    );
    let entries = cfg::forward(
        &mut analysis,
        blocks,
        flow,
        [(0, Held::entered(convention))],
    );
    cfg::visit(&mut analysis, blocks, &entries, |held, place, stmt| {
        if let Some(at) = stmt.at.filter(|_| open(stmt)) {
            found.insert((place.block, at), held.clone());
        }
    });
    found
}
