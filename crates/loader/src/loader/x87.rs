//! How many bits of the significand x87 arithmetic keeps in a program, which its
//! system and its runtime set before any function runs.

use super::{Image, Scan};
use vlk_base::target::{Format, Isa};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum X87Precision {
    /// All 64.
    Extended,
    /// The 53 of a double, with the exponents of the 80-bit format.
    Double,
}

/// The precision in effect when a function of `image` starts, where the image
/// tells it; `program` when it is one, and no library or object.
pub(super) fn on_entry(
    image: &Image,
    program: bool,
    scan: Option<&dyn Scan>,
) -> Option<X87Precision> {
    match (image.isa, image.format) {
        (Isa::X86_64, Format::Elf) | (Isa::I386 | Isa::X86_64, Format::MachO) => {
            Some(X87Precision::Extended)
        }
        (Isa::I386, Format::Elf) => elf(
            image.bytes.get(7).copied(),
            image.sections.iter().map(|section| section.name.as_str()),
        ),
        (Isa::I386 | Isa::X86_64, Format::Pe) if program => scan?.start_precision(image),
        _ => None,
    }
}

/// Linux starts a process with all bits and FreeBSD with those of a double. The
/// others say who they are in a note, and differ between versions.
fn elf<'a>(
    os_abi: Option<u8>,
    mut sections: impl Iterator<Item = &'a str>,
) -> Option<X87Precision> {
    let other = |name: &str| {
        [".note.netbsd", ".note.openbsd", ".note.dragonfly"]
            .iter()
            .any(|note| name.starts_with(note))
    };
    match os_abi? {
        9 => Some(X87Precision::Double),
        0 | 3 if !sections.any(other) => Some(X87Precision::Extended),
        _ => None,
    }
}

#[cfg(test)]
mod tests;
