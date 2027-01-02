mod aggregates;
mod argument_stubs;
pub mod arm_linkage;
mod bytes;
pub mod classes;
mod codeview;
mod container;
pub mod discover;
pub mod dwarf;
mod dyld_cache;
mod float_abi;
pub mod go;
mod image;
pub mod image_reads;
mod img4;
mod input;
pub mod language;
pub mod library;
mod linkage;
mod load;
mod macho;
pub mod names;
mod objc;
pub mod origin;
pub mod packed;
pub mod pe;
mod plt;
#[cfg(kani)]
mod proofs;
mod qualifiers;
mod relocate;
mod sections;
mod segments;
pub mod seh;
mod swift;
mod symbols;
#[cfg(test)]
mod tests;
mod universal;
mod unread;
pub mod unwind;
pub mod wasm;
mod x87;

pub use argument_stubs::{ArgumentStub, Held};
pub use bytes::{Bytes, Source, hex, spaced_hex};
pub use container::Container;
pub use discover::Scan;
pub use image::{ArmMode, Function, Image, Module, NameSource, Pointer, Section, upsert};
pub use input::{ByteOrder, RawArchitecture, RawOptions};
#[cfg(kani)]
pub(crate) use load::MAX_EXPORTS;
pub(crate) use load::limited_exports;
pub use load::{Input, debug_path, isa_of, load, load_input, load_unpacked};
#[cfg(test)]
pub(crate) use load::{load_file, named};
pub use objc::Method;
pub use sections::Sections;
pub use universal::{Architecture, Slice, architectures};
pub use unread::Unread;
pub use x87::X87Precision;

pub fn demangle_name(name: &str) -> String {
    symbols::demangle(name).unwrap_or_else(|| name.to_owned())
}
