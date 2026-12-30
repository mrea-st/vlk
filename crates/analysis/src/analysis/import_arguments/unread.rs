//! Addresses of stack arguments that the frame keeps, but nothing reads there.

use rustc_hash::FxHashSet;
use vlk_base::target::Isa;
use vlk_ir::ir::cfg::Cfg;
use vlk_ir::ir::frame::{Address, Base, Frame, Rules, State};
use vlk_ir::ir::{Block, Expr, Stmt, StmtKind};
use vlk_types::types::Convention;

/// What the code does with places in its frame, apart from storing to them.
#[derive(Default)]
struct Used {
    loads: Vec<(Address, u8)>,
    /// Those whose address goes elsewhere, from where all past it may be read.
    given: Vec<Address>,
}

impl Used {
    fn add(&mut self, state: &State, expr: &Expr) {
        if let Some(at) = state.value(expr).in_frame() {
            self.given.push(at);
            return;
        }
        if let Expr::Load { addr, width, .. } = expr
            && let Some(at) = state.value(addr).in_frame()
        {
            self.loads.push((at, *width));
            return;
        }
        for child in vlk_ir::ir::visit::children(expr) {
            self.add(state, child);
        }
    }

    fn add_from(&mut self, state: &State, stmt: &Stmt, convention: Convention) {
        match &stmt.kind {
            StmtKind::Store { addr, value, .. } => {
                if state.value(addr).in_frame().is_none() {
                    self.add(state, addr);
                }
                self.add(state, value);
            }
            // The state follows an address that a register gets.
            StmtKind::Assign { value, .. } if state.value(value).in_frame().is_some() => {}
            _ => {
                for operand in stmt.operands() {
                    self.add(state, operand);
                }
            }
        }
        if stmt.call().is_some() {
            let arguments = convention.arguments().iter();
            let given = arguments.filter_map(|register| state.register(*register).in_frame());
            self.given.extend(given);
        }
    }

    fn reads(&self, place: Address, width: u8) -> bool {
        (self.loads.iter()).any(|(at, bytes)| !at.apart(*bytes, place, width))
            || (self.given.iter()).any(|at| at.base != place.base || at.offset <= place.offset)
    }
}

/// The stores in `blocks`, by their block and position, of an address past the entry stack
/// pointer, as a list of arguments starts at, to places in the frame that nothing reads.
pub(super) fn unread_lists(
    isa: Isa,
    convention: Convention,
    blocks: &[Block],
) -> FxHashSet<(usize, usize)> {
    let frame = Frame::following(
        blocks,
        &Cfg::normal(blocks),
        Rules::new(isa, convention, None),
        convention.arguments().iter().copied(),
    );
    let list = |at: Address| at.base == Base::Stack && at.offset >= 0;
    let mut used = Used::default();
    let mut stores = Vec::new();
    frame.visit(blocks, |state, at, stmt| {
        used.add_from(state, stmt, convention);
        if let StmtKind::Store {
            addr, value, width, ..
        } = &stmt.kind
            && state.value(value).in_frame().is_some_and(list)
            && let Some(place) = state.value(addr).in_frame()
        {
            stores.push(((at.block, at.position), place, *width));
        }
    });
    let unread = (stores.into_iter()).filter(|(_, place, width)| !used.reads(*place, *width));
    unread.map(|(at, _, _)| at).collect()
}
