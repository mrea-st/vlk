mod abi;
mod abi_objects;
mod addresses;
mod aggregates;
mod body;
mod calls;
pub mod classes;
mod com_calls;
mod cost;
mod expr;
mod extended_values;
mod float_conversions;
mod forwarding;
mod frame_registers;
pub(crate) mod function;
mod globals;
mod go_values;
mod goroutine;
mod helpers;
mod host_addresses;
mod initializers;
mod int;
mod interface;
mod jumps;
mod layouts;
mod lines;
pub mod listing;
mod locals;
mod machine;
mod names;
mod naming;
mod places;
mod provenance;
mod registers;
mod results;
mod rewrites;
pub mod seh;
mod stack_bytes;
mod stmt;
mod string_functions;
mod string_loops;
pub mod structure;
mod support;
mod symbols;
mod transfers;
mod unaligned;
mod unit;
mod variables;
mod variadic;
mod vector_helpers;
mod vector_values;
mod virtual_calls;
mod written;
mod x86_system;

pub use abi::prints_declaration;
pub use addresses::instruction_addresses;
use body::{render_node, render_nodes, via_comment};
pub(crate) use function::declaration;
pub use function::{
    code_mentions, element_size, render, render_owned, render_with_dependencies,
    render_with_symbols, structure_definition,
};
pub use globals::Data;
use names::{vacant_name, variable_name};
use stmt::{argument, conformed, narrow_write, render_stmt, returned};
pub use symbols::{FunctionSymbols, Symbols, callee_names};
pub use unit::{Common, Joined, Printed, Unit, Variable, close, join, joined, knowing, pieces};
pub use written::{Given, Write, Written, loses};

/// An x86 segment base supplied by the target execution context.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum SegmentBase {
    Fs,
    Gs,
}

/// The external C binding for one required entry segment base.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SegmentBaseRead {
    pub segment: SegmentBase,
    pub provider: String,
}

/// Data the printed code declares and leaves its caller to define.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Global {
    pub name: String,
    pub address: u64,
}

/// Where in the frame of its caller a function starts, as its body reads it.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum EntryState {
    /// `uint64_t name(void)`, the stack pointer.
    StackPointer,
    /// `uint64_t *name(void)`, where the return address is stored.
    ReturnSlot,
    /// `extern uint8_t *name`, the stack pointer and this many bytes.
    Stack(i64),
}

/// The external C binding for a part of the entry state.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EntryRead {
    pub state: EntryState,
    pub provider: String,
}

/// Printed code and the target state it requires from its caller.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Rendered {
    pub code: String,
    pub globals: Vec<Global>,
    pub entry_reads: Vec<EntryRead>,
    pub segment_bases: Vec<SegmentBaseRead>,
    /// Memory and string effects replaced by standard function calls.
    pub inline_functions: Vec<InlineFunction>,
}

/// One recovered memory operation in the selected C body.
#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize)]
pub struct InlineFunction {
    pub function: String,
    /// Constant byte extent, or absent for a runtime count.
    pub bytes: Option<u64>,
}

use expr::condition;
use rustc_hash::FxHashMap;
use vlk_arch::arch::stack_pointer;

use crate::render::expr::{Ctx, render_expr, render_value};
use crate::render::locals::Locals;
#[cfg(test)]
use crate::render::locals::stack_locals;
use crate::render::structure::{Node, structure_best};
use vlk_analysis::analysis::refs::Reference;
use vlk_analysis::types::widths::registers_read_narrow;
use vlk_ir::ir::frame::displacements;
use vlk_ir::ir::{BinOp, Call, Expr, FunctionIr, Stmt, StmtKind};
use vlk_types::types::{CType, type_of};

/// The loaded, non-executable ranges, where a constant address names data: in order, those
/// that overlap as one. What other objects define has a range for each datum.
pub fn data_ranges(image: &vlk_loader::loader::Image) -> Vec<(u64, u64)> {
    let mut ranges: Vec<(u64, u64)> = image
        .sections
        .iter()
        .filter(|section| {
            section.loaded && !section.executable && !image.undefined.contains(&section.vaddr)
        })
        .map(|section| (section.vaddr, section.size))
        .chain(
            image
                .data_sizes
                .range(image.undefined.clone())
                .map(|(start, size)| (*start, *size)),
        )
        .collect();
    ranges.sort_unstable();
    ranges.dedup_by(|(start, size), (first, whole)| {
        let overlaps = *start - *first < *whole;
        if overlaps {
            *whole = (*whole).max((*start - *first).saturating_add(*size));
        }
        overlaps
    });
    ranges
}

#[cfg(test)]
mod tests;

/// How many of the `size` bytes from `offset` on the frame of `ir` it uses, counted from there.
pub fn stack_bytes_used(ir: &vlk_ir::ir::FunctionIr, offset: i64, size: u64) -> u64 {
    let layout = vlk_analysis::passes::frame_objects::layout(ir, displacements(ir), &|_| None);
    let accesses = layout.accesses.iter();
    let ends = accesses.filter_map(|(slot, _, width, _)| {
        let within = u64::try_from((*slot)?.checked_sub(offset)?).ok()?;
        let end = within.checked_add(u64::from(*width))?;
        (within < size).then_some(if *width == 0 { size } else { end })
    });
    ends.max().unwrap_or(0)
}

/// Inspect frame storage using the same layout that the renderer uses.
pub fn project_locals(
    ir: &vlk_ir::ir::FunctionIr,
) -> Vec<(i64, String, vlk_types::types::CType, u64)> {
    let types = vlk_analysis::types::variables::types(ir);
    let frames = displacements(ir);
    let roles = naming::roles::infer(ir, &Symbols::default());
    let layout = vlk_analysis::passes::frame_objects::layout(ir, frames, &|_| None);
    let symbols = Symbols::default();
    let mut names = naming::roles::reserved(ir, &symbols);
    let locals = locals::stack_locals_with_roles(ir, &layout, &types, &symbols, &roles, &mut names);
    let mut seen = rustc_hash::FxHashSet::default();
    locals
        .declarations
        .iter()
        .flat_map(|local| std::iter::once(local).chain(&local.fields))
        .filter(|local| seen.insert(local.slot))
        .map(|local| {
            (
                local.slot,
                local.name.clone(),
                local
                    .ty
                    .clone()
                    .unwrap_or_else(|| vlk_types::types::CType::int(local.width, local.signed)),
                if local.views.is_empty() {
                    u64::try_from(local.size)
                        .unwrap_or(0)
                        .max(u64::from(local.width))
                } else {
                    0
                },
            )
        })
        .collect()
}
