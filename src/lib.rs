//! A decompiler that turns machine code back into C that compiles.
//!
//! [`service::Binary`] opens a file, or bytes in memory, and answers questions about it;
//! [`service::Session`] keeps several files open. [`operations`] is the same as requests with
//! JSON results, which the command line, scripts and the MCP server share. The other modules,
//! hidden from this documentation, are the parts these are made of: they change in any release.
//!
//! The feature `cli`, on by default, builds the command line with its script engine and servers.
//! A program that uses the library alone turns the default features off and needs no C compiler.
//!
//! The x86 decoder counts on arithmetic that wraps, which a build with overflow checks stops
//! where the bytes of an instruction cross a 4 GiB boundary in memory. A program that is
//! built with them, as debug builds are, turns them off for that package:
//!
//! ```toml
//! [profile.dev.package.iced-x86]
//! overflow-checks = false
//! ```

#![cfg_attr(not(test), deny(clippy::missing_assert_message))]
#[cfg(test)]
extern crate self as vlk;

pub use vlk_base::error;
pub mod operations;
pub mod service;

#[doc(hidden)]
pub mod api_hashes;
#[doc(hidden)]
pub mod card;
#[doc(hidden)]
pub mod compare;
#[doc(hidden)]
pub mod disasm;
#[doc(hidden)]
pub mod iocs;
#[cfg(feature = "cli")]
#[doc(hidden)]
pub mod mcp;
#[doc(hidden)]
pub mod memory;
#[doc(hidden)]
pub mod project;
#[cfg(feature = "cli")]
#[doc(hidden)]
pub mod relay;
mod replace;
#[cfg(feature = "cli")]
#[doc(hidden)]
pub mod script;
#[cfg(feature = "cli")]
#[doc(hidden)]
pub mod serve;
mod shape;
#[doc(hidden)]
pub mod similar;
#[doc(hidden)]
pub mod string_decoding;
#[doc(hidden)]
pub mod xrefs;

#[doc(hidden)]
pub use vlk_analysis::{analysis, lift, ssa};
pub(crate) use vlk_analysis::{observer, passes};
#[doc(hidden)]
pub use vlk_arch::arch;
#[doc(hidden)]
pub use vlk_base::{addr, target};
#[doc(hidden)]
pub use vlk_eval::{emulation, eval, symbolic, unpack};
#[doc(hidden)]
pub use vlk_ir::ir;
#[doc(hidden)]
pub use vlk_loader::loader;
#[doc(hidden)]
pub use vlk_program::program;
#[doc(hidden)]
pub use vlk_prototypes::prototypes;
#[doc(hidden)]
pub use vlk_render::render;
#[doc(hidden)]
pub use vlk_sigs::sigs;
#[doc(hidden)]
pub use vlk_types::types;
#[cfg(feature = "validate")]
#[doc(hidden)]
pub use vlk_validate as validate;

pub(crate) use vlk_base::{deadline, parallel, timing};
pub(crate) use vlk_loader::tables;
