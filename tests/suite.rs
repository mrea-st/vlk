//! The integration tests, one module for each file of this directory, in one
//! crate: a crate for each would link all of vlk again.

mod common;
mod support;

mod abi_probes;
mod agent_questions;
mod aggregates32;
mod aggregates64;
mod analysis_cache;
mod api;
mod api_hashes;
mod archives;
mod argument_places;
mod arm32;
mod arm32_be32;
mod arm32_float;
mod arm32_system;
mod calling_conventions;
mod cgo;
mod chained_fixups;
mod codeview;
mod command_line;
mod comparison;
mod compilers;
mod condition_select;
mod control_flow;
mod cpp_classes;
mod crackmes;
mod crt_prototypes;
mod disassembly;
mod discovery;
mod divisions;
mod documented_commands;
mod elf_targets;
mod emulation;
mod execution;
mod function_pointer_types;
mod gcc_probes;
mod golden;
mod hard_float;
mod i386;
mod inline_functions;
mod instruction_addresses;
mod interfaces;
mod iocs;
mod library_signatures;
mod listings;
mod loader;
mod macos_native;
mod mba;
mod mcp;
mod memory;
mod metrics;
mod mips;
mod objc_metadata;
mod object_relocations;
mod output_polish;
mod outside_calls;
mod packed_input;
mod pairs32;
mod parallel;
mod pe;
mod pe_seh;
mod powerpc;
mod powerpc64;
mod project;
mod raw_input;
mod raw_linux;
mod recompile;
mod robustness;
mod section_stores;
mod serve;
mod signatures;
mod similar;
mod single_request;
mod soft_float;
mod string_arguments;
mod string_decoding;
mod string_functions;
mod structure_layouts;
mod symbolic;
mod targets;
mod unpack;
mod upx_builtin;
mod variadic;
mod wasm;
mod wide_vectors;
mod x86_system;
mod x87;
mod xrefs;

/// Cargo builds only what a module here names, so a file left out would
/// never run.
#[test]
fn every_test_file_is_a_module() {
    let named: Vec<&str> = include_str!("suite.rs")
        .lines()
        .filter_map(|line| line.strip_prefix("mod ")?.strip_suffix(';'))
        .collect();
    for entry in std::fs::read_dir(common::root().join("tests")).expect("the tests") {
        let path = entry.expect("an entry").path();
        if path.extension().is_none_or(|extension| extension != "rs") {
            continue;
        }
        let name = path
            .file_stem()
            .and_then(|name| name.to_str())
            .expect("a name");
        // The validator needs a feature the other tests are built without.
        if !["suite", "validate"].contains(&name) {
            assert!(named.contains(&name), "tests/suite.rs has no `mod {name};`");
        }
    }
}
