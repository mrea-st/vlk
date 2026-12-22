pub mod arm_linkage;
mod bytes;
pub mod classes;
mod codeview;
mod container;
pub mod discover;
pub mod dwarf;
mod dyld_cache;
mod float_abi;
mod functions;
pub mod go;
mod image;
pub mod image_reads;
mod img4;
mod input;
pub mod language;
pub mod library;
mod load;
mod macho;
mod objc;
pub mod packed;
mod plt;
#[cfg(kani)]
mod proofs;
mod relocate;
pub mod seh;
mod swift;
mod symbols;
#[cfg(test)]
mod tests;
mod universal;
pub mod unwind;
pub mod wasm;
mod x87;

pub use bytes::hex;
pub use container::Container;
pub use discover::Scan;
pub use functions::{Functions, VirtualTables};
pub use image::{
    ArmMode, Authentication, Function, I386Scan, Image, Module, NameSource, ParameterKinds,
    Pointer, PointerKey, Section, Summary, upsert,
};
pub use input::{ByteOrder, RawArchitecture, RawOptions};
#[cfg(kani)]
pub(crate) use load::MAX_EXPORTS;
pub(crate) use load::limited_exports;
pub use load::{debug_path, isa_of, load, load_unpacked};
#[cfg(test)]
pub(crate) use load::{load_file, named};
pub use universal::{Architecture, Slice};
pub use x87::X87Precision;

pub fn demangle_name(name: &str) -> String {
    symbols::demangle(name).unwrap_or_else(|| name.to_owned())
}
