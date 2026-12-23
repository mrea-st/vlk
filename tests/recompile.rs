//! Fixture functions whose IR computes on registers, or on memory without calls, are
//! printed, compiled and run against the interpreter.

mod aggregates;
mod arm64_results;
mod atomic_layouts;
mod atomic_spelling;
mod atomic_values;
mod bit_counts;
mod body_types;
mod build;
mod call_arithmetic;
mod calls;
mod casts;
mod com;
mod comparison_inputs;
mod compile_fail;
mod constant_spills;
mod constants;
mod counted_loops;
mod crackmes;
mod debug_locals;
mod division;
mod floats;
mod forward_exits;
mod forwarding;
mod frame_arrays;
mod frame_values;
mod globals;
mod go_calls;
mod go_locals;
mod go_runtime;
mod go_stack;
mod go_values;
mod harness;
mod i386;
mod identical_exits;
mod ignored_result;
mod initializers;
mod integer_storage;
mod local_expressions;
mod long_branches;
mod main_signatures;
mod member_pointers;
mod members;
mod memory_driver;
mod pe;
mod physical_stack;
mod pointer_assignments;
mod prelude;
mod record_transfers;
mod register_locals;
mod saved_registers;
mod scaled_registers;
mod segments;
mod shifts;
mod short_circuit;
mod source_functions;
mod stack_arrays;
mod switches;
mod syntax;
mod type_library;
mod unsupported;
mod vector_elements;
mod vector_extensions;
mod vector_values;
mod virtual_calls;
mod word_pairs;
mod x64_flags;
mod x64_half_moves;
mod x64_inputs;

use crate::common;
use crate::support::execution;
use short_circuit::{SC_COUNTER, SC_RIGHT, sc_ir, sc_load, sc_store};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;
use vlk::eval::trials;
use vlk::eval::{self, Outcome};
use vlk::ir::{BinOp, Block, Call, Cond, Expr, FunctionIr, Operation, Stmt, StmtKind};
use vlk::loader::Image;
use vlk::render::SegmentBase;
use vlk::service::Binary;
use vlk::target::Isa;

use vlk::types::{
    AbiLocation, AbiPiece, Access, CType, Convention, DeclaredSignature, Definition, Member, Param,
    Passing, Precision, RegisterClass, SignatureAbi, ValueAbi,
};

use aggregates::{aggregate_inputs, integer_object_ir, scalar_stack_ir};
use build::{assign, byte_mask, call, optimized_candidate, printed_candidate, slot, synthetic_ir};
use execution::*;

/// The fewest functions each comparison must run, a little under what it runs
/// today: a change that leaves out many more fails, while the ordinary drift
/// of discovery and typing does not.
const REGISTERS_FLOOR: usize = 5000;

const MEMORY_FLOOR: usize = 2300;

#[test]
fn printed_code_computes_what_the_ir_does() {
    compare(Mode::Registers, "recompile", REGISTERS_FLOOR);
}

#[test]
fn printed_code_reads_and_writes_memory_as_the_ir_does() {
    compare(Mode::Memory, "recompile_memory", MEMORY_FLOOR);
}
