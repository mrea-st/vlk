//! The register that holds Go's running goroutine, which belongs to the thread and not to
//! the function: what a function puts there reaches those it calls and returns to.

use super::expr::Ctx;
use super::lines::Body;
use super::names::{Names, vacant_name};
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::cfg::{Cfg, Place};
use vlk_ir::ir::visit::{collect_reads, statement_writes_register};
use vlk_ir::ir::{Block, FunctionIr, Stmt, StmtKind};

pub(super) struct Goroutine {
    register: RegisterIndex,
    /// The helpers that read and write it.
    pub(super) read: String,
    pub(super) write: String,
    /// Whether the function computes with what it holds, and so has a variable for it.
    held: bool,
}

impl Goroutine {
    pub(super) fn of(ir: &FunctionIr, reserved: &mut Names<'_>) -> Option<Self> {
        let register = ir.declaration.convention.goroutine()?;
        let mut read = rustc_hash::FxHashSet::default();
        for value in ir
            .code
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .flat_map(Stmt::operands)
        {
            collect_reads(value, &mut read);
        }
        Some(Self {
            register,
            read: vacant_name("vlk_goroutine", reserved),
            write: vacant_name("vlk_set_goroutine", reserved),
            held: read.contains(&register),
        })
    }

    pub(super) fn is(&self, register: RegisterIndex) -> bool {
        self.register == register
    }

    /// The lines of `stmt` where it puts another goroutine there.
    pub(super) fn set(&self, stmt: &Stmt, ctx: &Ctx<'_>) -> Option<Body> {
        let StmtKind::Assign { dest, value, .. } = &stmt.kind else {
            return None;
        };
        if !self.is(dest.index) {
            return None;
        }
        let value = super::argument(value, ctx).address_integer().text;
        if !self.held {
            return Some(Body::of(format!("{}({value});", self.write)));
        }
        let name = ctx.register(self.register, 64);
        let mut lines = Body::of(format!("{name} = {value};"));
        lines.line(0, format!("{}({name});", self.write), None);
        Some(lines)
    }

    /// Whether the function computes with what the statement at `from` leaves there. Those
    /// it calls and returns to find it without its help.
    pub(super) fn read_after(&self, blocks: &[Block], cfg: &Cfg, from: Place) -> bool {
        if !self.held {
            return false;
        }
        let mut seen = vec![false; blocks.len()];
        let mut pending = vec![(from.block, from.position + 1)];
        while let Some((block, start)) = pending.pop() {
            let mut written = false;
            for stmt in &blocks[block].stmts[start..] {
                let mut read = rustc_hash::FxHashSet::default();
                for value in stmt.operands() {
                    collect_reads(value, &mut read);
                }
                if read.contains(&self.register) {
                    return true;
                }
                written = statement_writes_register(stmt, self.register);
                if written {
                    break;
                }
            }
            if !written {
                for &next in &cfg.successors[block] {
                    if !std::mem::replace(&mut seen[next], true) {
                        pending.push((next, 0));
                    }
                }
            }
        }
        false
    }

    /// The line after a call that put another one there.
    pub(super) fn read_again(&self, ctx: &Ctx<'_>) -> String {
        format!("{} = {}();", ctx.register(self.register, 64), self.read)
    }
}
