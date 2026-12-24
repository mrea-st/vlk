//! What calls return in the x86-64 vector registers past their first 16 bytes. No convention
//! has a caller read there what a call left, but as a result: so what is read after a call
//! tells what it returns, where the code of the callee does not.

use vlk_arch::arch::x86::{vector_part, vector_slot};
use vlk_base::target::Isa;
use vlk_ir::ir::cfg::{Cfg, backward};
use vlk_ir::ir::visit::{for_each_read, for_each_write};
use vlk_ir::ir::{Block, Call, CallOutput, Expr, Operation, Stmt, StmtKind};
use vlk_program::program::Program;
use vlk_types::types::Registers;

use super::wide_values;

/// Adds to the outputs of each call the slots of the vectors of more than 16 bytes it returns:
/// those the code of a Go function shows, and those read after a call of what no code is
/// known of.
pub(super) fn hand_on(program: &Program, blocks: &mut [Block]) {
    let isa = program.image().isa;
    if isa != Isa::X86_64 {
        return;
    }
    let stmts = || blocks.iter().flat_map(|block| &block.stmts);
    let wide = |stmt: &Stmt| {
        let mut read = false;
        for_each_read(stmt, |register| {
            read |= wide_values::vector_alone(isa, register);
        });
        read
    };
    if !stmts().any(|stmt| matches!(&stmt.kind, StmtKind::Call(_))) || !stmts().any(wide) {
        return;
    }
    let cfg = Cfg::normal(blocks);
    let leaving = |entering: &[Registers], block: usize| {
        let successors = cfg.successors[block].iter();
        successors.fold(Registers::default(), |live, next| {
            live.union(entering[*next])
        })
    };
    let entering = backward(&cfg, &Registers::default(), |block, entering, live| {
        *live = leaving(entering, block);
        let stmts = &blocks[block].stmts;
        for position in (0..stmts.len()).rev() {
            before(stmts, position, live);
        }
    });
    let mut found = Vec::new();
    for (block, body) in blocks.iter().enumerate() {
        let mut live = leaving(&entering, block);
        for (position, stmt) in body.stmts.iter().enumerate().rev() {
            let returned = returned(program, stmt, live);
            if !returned.is_empty() {
                found.push((block, position, returned));
            }
            before(&body.stmts, position, &mut live);
        }
    }
    for (block, position, returned) in found {
        let StmtKind::Call(call) = &mut blocks[block].stmts[position].kind else {
            continue;
        };
        let mut outputs = std::mem::take(&mut call.outputs);
        for slot in returned {
            if !outputs.iter().any(|output| output.register == slot) {
                outputs.push(CallOutput::whole(slot));
            }
        }
        call.set_outputs(outputs);
        keep_outputs(&mut blocks[block].stmts, position);
    }
}

/// The slots of the vectors `stmt` returns, where it is a call after which `live` are read.
fn returned(program: &Program, stmt: &Stmt, live: Registers) -> Vec<u16> {
    let StmtKind::Call(Call {
        convention, target, ..
    }) = &stmt.kind
    else {
        return Vec::new();
    };
    if convention.is_system_call() || convention.go_write_barrier() {
        return Vec::new();
    }
    let image = program.image();
    if vlk_prototypes::prototypes::called(image, stmt).is_some() {
        return Vec::new();
    }
    let isa = image.isa;
    if let Some(callee) = crate::lift::called(image, stmt)
        && image.functions.contains_key(&callee)
        && !super::import_arguments::undeclared(image, callee)
    {
        let values = target.and_then(|target| wide_values::of_go(program, target));
        let results = values.iter().flat_map(|values| &values.results);
        return results
            .filter(|(_, ty)| ty.vector_bytes().is_some())
            .flat_map(|(low, ty)| wide_values::slots(isa, *low, ty))
            .collect();
    }
    let mut read: Vec<u16> = live
        .iter()
        .filter(|slot| wide_values::vector_alone(isa, *slot))
        .filter_map(|slot| vector_slot(vector_part(slot)?.0, 0))
        // One whose first bytes the callee keeps holds what it held before the call.
        .filter(|low| *low >= vlk_arch::arch::x86::ZMM16 || convention.clobbered().contains(low))
        .collect();
    read.sort_unstable();
    read.dedup();
    read.into_iter()
        .flat_map(|low| vlk_arch::arch::vector_slots(isa, low, 64))
        .filter(|slot| live.contains(*slot))
        .collect()
}

/// Takes `live`, the vector slots read after the statement at `position` of `stmts`, to those
/// read before it.
fn before(stmts: &[Stmt], position: usize, live: &mut Registers) {
    let stmt = &stmts[position];
    if changed_by_call(stmts, position) {
        return;
    }
    if matches!(&stmt.kind, StmtKind::Call(call) if !call.convention.is_system_call()) {
        *live = Registers::default();
        return;
    }
    for_each_write(stmt, |register| live.remove(register));
    for_each_read(stmt, |register| {
        if vector_part(register).is_some() {
            live.insert(register);
        }
    });
}

fn unset(stmt: &Stmt) -> Option<u16> {
    match &stmt.kind {
        StmtKind::Assign {
            dest,
            value:
                Expr::Apply {
                    op: Operation::Undefined,
                    ..
                },
        } => Some(dest.index),
        _ => None,
    }
}

/// Whether the statement at `position` only tells that the call before it may have changed a
/// register.
fn changed_by_call(stmts: &[Stmt], position: usize) -> bool {
    unset(&stmts[position]).is_some()
        && matches!(
            stmts[..position].iter().rfind(|stmt| unset(stmt).is_none()),
            Some(Stmt {
                kind: StmtKind::Call(_),
                ..
            })
        )
}

/// Drops, after the call at `position`, what tells that it may have changed the registers it
/// returns values in.
pub(super) fn keep_outputs(stmts: &mut Vec<Stmt>, position: usize) {
    let outputs: Registers = stmts[position]
        .call_outputs()
        .iter()
        .map(|output| output.register)
        .collect();
    let after = stmts[position + 1..].iter();
    let end = position + 1 + after.take_while(|stmt| unset(stmt).is_some()).count();
    let told = stmts.drain(position + 1..end).collect::<Vec<_>>();
    let told = told
        .into_iter()
        .filter(|stmt| unset(stmt).is_none_or(|register| !outputs.contains(register)));
    stmts.splice(position + 1..position + 1, told);
}
