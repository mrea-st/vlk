//! Which calls through pointers pass the address of memory for their result in a register that
//! is no argument.

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::visit::{for_each_read, reads_register};
use vlk_ir::ir::{BinOp, Block, Call, Expr, FunctionIr, Stmt, StmtKind};
use vlk_loader::loader::Image;
use vlk_types::types::CallKind;

use super::entries::{Entries, Places};
use super::{Source, frame_registers, pass};

/// The calls through pointers in `ir` that the code may set that register for, by address, and
/// whether it surely does: to an address of a local or from the one the function was given
/// itself, which nothing else reads.
pub(in crate::analysis) fn result_addresses(
    image: &Image,
    ir: &FunctionIr,
) -> FxHashMap<u64, bool> {
    let blocks = &ir.code.blocks;
    let mut found = FxHashMap::default();
    let convention = ir.declaration.convention;
    let Some(register) = convention.indirect_result() else {
        return found;
    };
    let candidate = |stmt: &Stmt| {
        let through = |call: &Call| {
            let own = call.kind != CallKind::Syscall && call.convention == convention;
            let through = call.through.as_ref().filter(|_| own);
            through.is_some_and(|through| !reads_register(through, register))
        };
        stmt.call().is_some_and(through) && crate::lift::called(image, stmt).is_none()
    };
    let stmts = || blocks.iter().flat_map(|block| &block.stmts);
    if !stmts().any(candidate) {
        return found;
    }
    let mut registers = vec![register];
    registers.extend(stmts().filter_map(|stmt| match &stmt.kind {
        StmtKind::Assign { dest, value } if dest.index == register => {
            base(value).filter(|from| *from != register)
        }
        _ => None,
    }));
    registers[1..].sort_unstable();
    registers.dedup();
    let entries = Entries::of(image, blocks, &registers, Places::Each);
    let mut derived = Derived::default();
    let mut read = FxHashSet::default();
    // What another call leaves in the register was not set for a later one.
    let mut passed = FxHashSet::default();
    let mut calls = Vec::new();
    for (index, block) in blocks.iter().enumerate() {
        let Some(mut sources) = entries.sources(index) else {
            continue;
        };
        for (position, stmt) in block.stmts.iter().enumerate() {
            if let StmtKind::Assign { dest, value } = &stmt.kind
                && registers.contains(&dest.index)
                && let Some(from) = base(value)
                && let Some(place) = registers.iter().position(|each| *each == from)
            {
                derived.insert((index, position), (from, sources[place].clone()));
            }
            if candidate(stmt) {
                calls.extend(stmt.at.map(|at| (at, sources[0].clone())));
            } else if stmt.call().is_some() {
                passed.extend(sources[0].iter().copied());
            } else {
                for_each_read(stmt, |each| {
                    if each == register {
                        read.extend(sources[0].iter().copied());
                    }
                });
            }
            pass(image, &registers, &mut sources, stmt, (index, position));
        }
    }
    let known = Known {
        image,
        blocks,
        register,
        frame: frame_registers(blocks, image.isa),
        derived,
    };
    for (at, sources) in calls {
        let own = |source: &&Source| !passed.contains(*source);
        let unread = |source: &Source| !read.contains(source);
        let possible = |source: &Source| match source {
            // The function takes the address itself, and may leave it for the call.
            Source::Entered => !unread(source),
            _ if known.address(*source, STEPS) => true,
            _ => unread(source) && known.may_be_address(*source),
        };
        let sure = |source: &Source| {
            unread(source) && !passed.contains(source) && known.address(*source, STEPS)
        };
        if sources.iter().all(sure) {
            found.insert(at, true);
        } else if sources.iter().filter(own).any(possible) {
            found.insert(at, false);
        }
    }
    found
}

/// How many writes an address is followed through.
const STEPS: usize = 4;

/// The register `expr` is, or is a constant from.
pub(super) fn base(expr: &Expr) -> Option<RegisterIndex> {
    match expr {
        Expr::Reg { index, .. } => Some(*index),
        Expr::Bin {
            op: BinOp::Add | BinOp::Sub,
            lhs,
            rhs,
            ..
        } if matches!(rhs.as_ref(), Expr::Const(..)) => base(lhs),
        _ => None,
    }
}

/// The writes of what is another register or a constant from it, with that one and where its
/// value comes from.
type Derived = FxHashMap<(usize, usize), (RegisterIndex, Vec<Source>)>;

struct Known<'a> {
    image: &'a Image,
    blocks: &'a [Block],
    register: RegisterIndex,
    frame: Vec<RegisterIndex>,
    derived: Derived,
}

impl Known<'_> {
    fn value(&self, source: Source) -> Option<&Expr> {
        let Source::Write(block, position) = source else {
            return None;
        };
        match &self.blocks[block].stmts[position].kind {
            StmtKind::Assign { value, .. } => Some(value),
            _ => None,
        }
    }

    /// Whether what `source` leaves is no number that lies outside the program, and no function
    /// of another one.
    fn may_be_address(&self, source: Source) -> bool {
        self.value(source).is_some_and(|value| match value {
            Expr::Const(value, _) => self.image.sections.at(*value).is_some(),
            Expr::Load { .. } => {
                let slot = vlk_prototypes::prototypes::pointer_slot(self.image.isa, value);
                slot.is_none_or(|slot| !self.image.imports.contains_key(&slot))
            }
            _ => true,
        })
    }

    /// Whether `source`, through no more than `steps` other writes, leaves an address of a local
    /// or one from that the function was given for its own result.
    fn address(&self, source: Source, steps: usize) -> bool {
        let Source::Write(block, position) = source else {
            return false;
        };
        let value = self.value(source).and_then(base);
        if value.is_some_and(|register| self.frame.contains(&register)) {
            return true;
        }
        let derived = self.derived.get(&(block, position));
        derived.is_some_and(|(from, sources)| {
            let known = |source: &Source| match source {
                Source::Entered => *from == self.register,
                source => self.address(*source, steps - 1),
            };
            steps > 0 && sources.iter().all(known)
        })
    }
}
