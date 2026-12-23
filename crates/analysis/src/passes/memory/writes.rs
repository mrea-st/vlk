//! What a statement may write of the memory a pass keeps in mind.

use vlk_ir::ir::cfg::Place;
use vlk_ir::ir::frame::{Address, State, Value};
use vlk_ir::ir::memory::{CallReach, MayWrite, call_reach, disjoint, may_write};
use vlk_ir::ir::{Expr, Stmt, StmtKind};
use vlk_types::types::Convention;

#[derive(Clone, Copy, Debug)]
pub(crate) enum Writes<'a> {
    Nothing,
    Bytes {
        addr: &'a Expr,
        at: Value,
        bytes: u8,
    },
    /// What the convention of a callee lets it write of the caller's stack, where the
    /// stack pointer is at `sp`, and any memory but the frame.
    Callee {
        sp: Address,
        reach: CallReach,
    },
    /// Any memory but the function's own frame.
    Shared,
    Anything,
}

impl<'a> Writes<'a> {
    /// What `stmt`, the statement at `place`, may write in a function of `convention`,
    /// where `state` is known before it. What orders memory for other threads counts as
    /// writing what they may write.
    pub fn of(stmt: &'a Stmt, place: Place, state: &State, convention: Convention) -> Self {
        let private = || {
            let mut after = state.clone();
            after.step(place, stmt);
            !after.escaped()
        };
        match &stmt.kind {
            StmtKind::Store { addr, width, .. } => Self::Bytes {
                addr,
                at: state.value(addr),
                bytes: *width,
            },
            _ if vlk_ir::ir::va_list::is_list_access(stmt) => Self::Anything,
            StmtKind::Machine { .. } => match may_write(stmt) {
                MayWrite::Nothing => Self::Nothing,
                MayWrite::Bytes(addr, bytes) => Self::Bytes {
                    addr,
                    at: state.value(addr),
                    bytes,
                },
                MayWrite::Anything if private() => Self::Shared,
                MayWrite::Anything => Self::Anything,
            },
            StmtKind::Call(_) if private() => {
                let sp = state.stack_pointer();
                let past = |addr: &Expr| {
                    let addr = state.value(addr).in_frame()?;
                    let sp = sp.filter(|sp| sp.base == addr.base)?;
                    addr.offset.checked_sub(sp.offset)
                };
                match (sp, call_reach(stmt, convention, past)) {
                    (Some(sp), Some(reach)) => Self::Callee { sp, reach },
                    _ => Self::Anything,
                }
            }
            StmtKind::Call(_) | StmtKind::Unsupported { .. } => Self::Anything,
            _ => Self::Nothing,
        }
    }

    /// Whether `bytes` at `at`, a place in the frame, are left alone.
    pub fn leaves(&self, at: Address, bytes: u8) -> bool {
        match *self {
            Self::Nothing => true,
            Self::Bytes {
                at: written,
                bytes: width,
                ..
            } => match written.in_frame() {
                Some(written) => at.apart(bytes, written, width),
                None => !written.may_point() && at.below_entry(bytes),
            },
            Self::Callee { sp, reach } => reach.leaves(sp, at, bytes),
            Self::Shared => at.below_entry(bytes),
            Self::Anything => false,
        }
    }

    /// Whether a load of `bytes` through `addr`, which is `at`, reads the same after it.
    pub fn leaves_load(&self, addr: &Expr, at: Value, bytes: u8) -> bool {
        if let Some(at) = at.in_frame()
            && self.leaves(at, bytes)
        {
            return true;
        }
        match *self {
            Self::Nothing => true,
            Self::Bytes {
                addr: written,
                at: place,
                bytes: width,
            } => {
                disjoint(addr, bytes, written, width)
                    || place
                        .in_frame()
                        .is_some_and(|place| !at.may_point() && place.below_entry(width))
            }
            Self::Callee { .. } | Self::Shared | Self::Anything => false,
        }
    }
}
