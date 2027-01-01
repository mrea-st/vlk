//! The stubs that set arguments themselves before they lead to a function.
//!
//! Those that send an Objective-C message set the selector, and the class
//! where that is the receiver, and jump to `objc_msgSend`. The variants of
//! `objc_retain` and `objc_release` take the object in the register their
//! name ends with.

use super::{Image, NameSource, upsert};
use object::read::{File as ObjFile, Object, ObjectSection};
use vlk_arch::arch::RegisterIndex;
use vlk_arch::arch::aarch64::{added, branch_target, page};

pub(super) const SEND: &str = "_objc_msgSend";
const RECEIVER: RegisterIndex = 0;
const SELECTOR: RegisterIndex = 1;
const MAX_INSTRUCTIONS: usize = 10;

/// What a stub puts in a register.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Held {
    Address(u64),
    /// The pointer at this address.
    Pointer(u64),
    Register(RegisterIndex),
}

/// A stub that sets arguments of the function it leads to.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ArgumentStub {
    /// The argument registers it sets.
    pub arguments: Vec<(RegisterIndex, Held)>,
    /// The function, or the pointer it is called through.
    pub function: Held,
}

impl ArgumentStub {
    /// The stub that sends a message whose instructions `words` start with, at
    /// `address`, and its size. Where it leads is not looked at.
    pub(super) fn read(words: impl IntoIterator<Item = u32>, address: u64) -> Option<(Self, u64)> {
        Self::any(words, address).filter(|(stub, _)| stub.selector().is_some())
    }

    /// The same for a stub that may set no argument.
    pub(super) fn any(words: impl IntoIterator<Item = u32>, address: u64) -> Option<(Self, u64)> {
        let mut registers = [None::<Held>; 32];
        for (index, word) in words.into_iter().take(MAX_INSTRUCTIONS).enumerate() {
            let pc = address.wrapping_add(4 * index as u64);
            let rd = (word & 31) as usize;
            let rn = (word >> 5 & 31) as usize;
            let function = if let Some(page) = page(word, pc) {
                registers[rd] = Some(Held::Address(page));
                continue;
            } else if let (Some(offset), Some(Held::Address(base))) = (added(word), registers[rn]) {
                registers[rd] = Some(Held::Address(base.wrapping_add(offset)));
                continue;
            } else if word & 0xffc0_0000 == 0xf940_0000 {
                // ldr (unsigned offset, 64-bit)
                let Some(Held::Address(base)) = registers[rn] else {
                    return None;
                };
                let offset = u64::from(word >> 10 & 0xfff) * 8;
                registers[rd] = Some(Held::Pointer(base.wrapping_add(offset)));
                continue;
            } else if jumps_through(word) {
                registers[rn]?
            } else if word & 0x8000_0000 == 0 {
                Held::Address(branch_target(word, pc)?)
            } else {
                return None;
            };
            let arguments = [RECEIVER, SELECTOR];
            let stub = Self {
                arguments: arguments
                    .into_iter()
                    .filter_map(|register| Some((register, registers[register as usize]?)))
                    .collect(),
                function,
            };
            return Some((stub, 4 * (index as u64 + 1)));
        }
        None
    }

    /// Where the selector comes from.
    pub(super) fn selector(&self) -> Option<Held> {
        self.arguments
            .iter()
            .find(|(register, _)| *register == SELECTOR)
            .map(|(_, held)| *held)
    }
}

/// Whether `word` is `br`, or a `br` that authenticates.
pub(super) fn jumps_through(word: u32) -> bool {
    word & 0xffff_fc1f == 0xd61f_0000
        || word & 0xffff_f800 == 0xd71f_0800
        || word & 0xffff_f81f == 0xd61f_081f
}

/// The stubs of the file's section for those that send a message: the address
/// of each and its size.
pub(super) fn of_file(file: &ObjFile, image: &Image) -> Vec<(u64, ArgumentStub, u64)> {
    let mut stubs = Vec::new();
    if file.architecture() != object::Architecture::Aarch64
        || file.format() != object::BinaryFormat::MachO
    {
        return stubs;
    }
    for section in file.sections() {
        let (Ok("__objc_stubs" | "__objc_clsstubs"), Ok(bytes)) = (section.name(), section.data())
        else {
            continue;
        };
        let words = bytes.as_chunks::<4>().0;
        let mut at = 0;
        while at < words.len() {
            let address = section.address().wrapping_add(4 * at as u64);
            let code = words[at..].iter().map(|word| u32::from_le_bytes(*word));
            let stub = ArgumentStub::read(code, address).filter(|(stub, _)| {
                let name = match stub.function {
                    Held::Register(_) => None,
                    Held::Pointer(slot) => image.imports.get(&slot),
                    Held::Address(address) => image
                        .functions
                        .get(&address)
                        .and_then(|function| function.name.as_ref()),
                };
                name.is_some_and(|name| name == SEND)
            });
            at += stub.as_ref().map_or(1, |(_, size)| *size as usize / 4);
            stubs.extend(stub.map(|(stub, size)| (address, stub, size)));
        }
    }
    stubs
}

/// Records `stubs`, each under a name that tells its selector.
pub(super) fn add(image: &mut Image, stubs: Vec<(u64, ArgumentStub, u64)>) {
    for (address, stub, size) in stubs {
        let selector = match stub.selector() {
            Some(Held::Address(text)) => Some(text),
            Some(Held::Pointer(slot)) => super::image_reads::word(image, slot, 8),
            _ => None,
        };
        let name = selector.and_then(|text| super::objc::selector(image, text));
        if let (Some(Held::Address(text)), Some(name)) = (stub.selector(), &name) {
            image.objc_selectors.insert(text, name.clone());
        }
        upsert(
            &mut image.functions,
            address,
            name.map(|name| format!("{SEND}${name}")),
            Some(size),
            NameSource::Plt,
        );
        image.argument_stubs.insert(address, stub);
    }
}

/// Gives the stubs of the variants of `objc_retain` and `objc_release` the
/// name of the function they are one of.
pub(super) fn find_variants(image: &mut Image) {
    if image.format != vlk_base::target::Format::MachO
        || image.isa != vlk_base::target::Isa::AArch64
    {
        return;
    }
    for (&address, function) in &mut image.functions {
        if !function.is_import_stub() {
            continue;
        }
        let Some((name, register)) = function.name.as_deref().and_then(variant) else {
            continue;
        };
        let name = name.to_owned();
        function.aliases.extend(function.name.replace(name));
        let stub = ArgumentStub {
            arguments: vec![(RECEIVER, Held::Register(register))],
            function: Held::Address(address),
        };
        image.argument_stubs.insert(address, stub);
    }
}

/// The function that `name` is a variant of, and the register it takes the
/// object in.
fn variant(name: &str) -> Option<(&str, RegisterIndex)> {
    let (function, register) = name.rsplit_once("_x")?;
    let register = register
        .parse()
        .ok()
        .filter(|register| (1..=28).contains(register))?;
    matches!(function, "_objc_retain" | "_objc_release").then_some((function, register))
}

#[cfg(test)]
mod tests {
    use super::*;

    const ADRP_X1: u32 = 0xb000_0001; // adrp x1, #0x1000
    const LDR_X1: u32 = 0xf940_0421; // ldr x1, [x1, #8]

    #[test]
    fn every_form_sets_the_selector_and_leads_to_the_send() {
        let sent = |words: &[u32]| ArgumentStub::read(words.iter().copied(), 0x4000).unwrap();
        let selector = (1, Held::Pointer(0x5008));
        // adrp x16, #0x2000; ldr x16, [x16, #0x10]; br x16
        let (long, size) = sent(&[ADRP_X1, LDR_X1, 0xd000_0010, 0xf940_0a10, 0xd61f_0200]);
        assert_eq!(long.arguments, [selector]);
        assert_eq!((long.function, size), (Held::Pointer(0x6010), 20));
        // adrp x17, #0x2000; add x17, x17, #0x10; ldr x16, [x17]; braa x16, x17
        let (signed, size) = sent(&[
            ADRP_X1,
            LDR_X1,
            0xd000_0011,
            0x9100_4231,
            0xf940_0230,
            0xd71f_0a11,
        ]);
        assert_eq!(signed.arguments, [selector]);
        assert_eq!((signed.function, size), (Held::Pointer(0x6010), 24));
        // b #0x100
        let (short, size) = sent(&[ADRP_X1, LDR_X1, 0x1400_0040]);
        assert_eq!((short.function, size), (Held::Address(0x4108), 12));
        // add x1, x1, #8
        let (shared, _) = sent(&[ADRP_X1, 0x9100_2021, 0x1400_0040]);
        assert_eq!(shared.arguments, [(1, Held::Address(0x5008))]);
        // adrp x0, #0x1000; ldr x0, [x0, #8]
        let (class, _) = sent(&[0xb000_0000, 0xf940_0400, ADRP_X1, LDR_X1, 0x1400_0040]);
        assert_eq!(class.arguments.len(), 2);
        assert_eq!(class.arguments[0], (0, Held::Pointer(0x5008)));
    }

    #[test]
    fn code_that_sets_no_selector_or_does_more_is_no_stub() {
        for words in [
            &[0xd000_0010, 0xf940_0a10, 0xd61f_0200][..], // no selector
            &[ADRP_X1, LDR_X1, 0x9400_0040],              // bl
            &[ADRP_X1, LDR_X1, 0xd65f_03c0],              // ret
            &[ADRP_X1, 0xf940_0041, 0x1400_0040],         // ldr x1, [x2]
            &[ADRP_X1, LDR_X1],
        ] {
            assert_eq!(ArgumentStub::read(words.iter().copied(), 0x4000), None);
        }
    }

    #[test]
    fn a_variant_names_its_register() {
        assert_eq!(variant("_objc_release_x19"), Some(("_objc_release", 19)));
        for other in [
            "_objc_retain",
            "_objc_retain_x0",
            "_objc_retain_x30",
            "_other_x1",
        ] {
            assert_eq!(variant(other), None);
        }
    }
}
