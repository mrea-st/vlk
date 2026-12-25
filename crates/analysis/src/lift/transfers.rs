//! Where the code of an image calls or jumps to, read from its instructions
//! alone: lifting asks who calls a function, so this cannot ask the lifter.
//! Data read as code may add a transfer; whoever uses one lifts the function
//! it is in, which shows whether it is there.

use rustc_hash::FxHashMap;
use vlk_program::program::Program;

use vlk_base::target::Isa;
use vlk_loader::loader::{Image, Pointer};

/// The addresses of the calls and jumps to each function, and to each slot an
/// import is called through.
pub(crate) fn transfers(image: &Image) -> FxHashMap<u64, Vec<u64>> {
    let mut out: FxHashMap<u64, Vec<u64>> = FxHashMap::default();
    let called = |target: &u64| {
        image.functions.contains_key(target)
            || image.imports.contains_key(target)
            || image.local_stubs.contains_key(target)
    };
    for section in image.sections.iter().filter(|section| section.executable) {
        let Some(bytes) = image.bytes_from(section.vaddr, section.size) else {
            continue;
        };
        let found = match image.isa {
            Isa::I386 | Isa::X86_64 => x86(image, bytes, section.vaddr),
            Isa::AArch64 => aarch64(image, bytes, section.vaddr),
            Isa::RiscV32
            | Isa::RiscV64
            | Isa::Mips32
            | Isa::Mips64
            | Isa::PowerPc
            | Isa::PowerPc64 => super::direct_transfers(image, bytes, section.vaddr),
            Isa::Arm32 => super::arm32_direct_transfers(image, bytes, section.vaddr),
            Isa::Wasm32 | Isa::Unsupported => Vec::new(),
        };
        for (site, target) in found.into_iter().filter(|(_, target)| called(target)) {
            out.entry(target).or_default().push(site);
        }
    }
    if image.isa.mips() {
        for (site, target) in super::mips32::function_loads(image) {
            out.entry(target).or_default().push(site);
        }
    }
    for (site, target) in &image.relocations {
        out.entry(*target).or_default().push(*site);
    }
    for (stub, target) in &image.local_stubs {
        if let Some(sites) = out.remove(stub) {
            out.entry(*target).or_default().extend(sites);
        }
    }
    out
}

/// The function whose address the linker puts in `slot`, or the slot where that is an import.
fn through_slot(image: &Image, slot: u64) -> Option<u64> {
    match image.read_pointer(slot) {
        Some(Pointer::Address(target)) if image.functions.contains_key(&target) => Some(target),
        _ => image.imports.contains_key(&slot).then_some(slot),
    }
}

/// Instructions start at any byte, so each is tried.
fn x86(image: &Image, bytes: &[u8], base: u64) -> Vec<(u64, u64)> {
    let wide = image.isa == Isa::X86_64;
    let mut out = Vec::new();
    for at in 0..bytes.len() {
        let site = base + at as u64;
        let relative = |length: usize, offset: i64| {
            let target = site.wrapping_add(length as u64).wrapping_add_signed(offset);
            if wide { target } else { target & 0xffff_ffff }
        };
        let word = |from: usize| {
            let bytes = bytes.get(at + from..at + from + 4)?;
            Some(i32::from_le_bytes(bytes.try_into().expect("four bytes")))
        };
        let target = match (bytes[at], bytes.get(at + 1)) {
            (0xe8 | 0xe9, _) => word(1).map(|offset| relative(5, offset.into())),
            (0xeb | 0x70..=0x7f, Some(&offset)) => Some(relative(2, (offset as i8).into())),
            (0x0f, Some(0x80..=0x8f)) => word(2).map(|offset| relative(6, offset.into())),
            // Through a slot the linker fills with the address of a function.
            (0xff, Some(0x15 | 0x25)) => word(2).and_then(|displacement| {
                let slot = if wide {
                    relative(6, displacement.into())
                } else {
                    u64::from(displacement as u32)
                };
                through_slot(image, slot)
            }),
            _ => None,
        };
        out.extend(target.map(|target| (site, target)));
    }
    out
}

fn aarch64(image: &Image, bytes: &[u8], base: u64) -> Vec<(u64, u64)> {
    let words = bytes.as_chunks::<4>().0.iter().enumerate();
    // The page each register was last given.
    let mut pages = [None; 32];
    words
        .filter_map(|(index, bytes)| {
            let word = u32::from_le_bytes(*bytes);
            let site = base + index as u64 * 4;
            if let Some(page) = vlk_arch::arch::aarch64::page(word, site) {
                pages[word as usize & 0x1f] = Some(page);
                return None;
            }
            // LDR of a slot the linker fills with the address of a function.
            if word & 0xffc0_0000 == 0xf940_0000 {
                let page: u64 = pages[(word >> 5) as usize & 0x1f]?;
                let slot = page.wrapping_add(u64::from(word >> 10 & 0xfff) * 8);
                return Some((site, through_slot(image, slot)?));
            }
            // The bits of the offset, in words, and where they start.
            let (bits, low) = if word & 0x7c00_0000 == 0x1400_0000 {
                (26, 0) // B and BL
            } else if word & 0xff00_0000 == 0x5400_0000 || word & 0x7e00_0000 == 0x3400_0000 {
                (19, 5) // B.cond, BC.cond, CBZ and CBNZ
            } else if word & 0x7e00_0000 == 0x3600_0000 {
                (14, 5) // TBZ and TBNZ
            } else {
                return None;
            };
            let offset = (word << (32 - bits - low)) as i32 >> (32 - bits);
            Some((site, site.wrapping_add_signed(i64::from(offset) * 4)))
        })
        .collect()
}

/// The functions the calls and jumps to `addr` lie in.
fn reached_from(program: &Program, addr: u64) -> impl Iterator<Item = u64> {
    let image = program.image();
    let index = program
        .facts()
        .branches_to
        .get_or_init(|| crate::lift::transfers(image));
    index
        .get(&addr)
        .into_iter()
        .flatten()
        .filter_map(|site| Some(image.function_containing(*site)?.addr))
}

/// Whether the function at `addr` calls itself or jumps to its start.
pub(crate) fn calls_itself(program: &Program, addr: u64) -> bool {
    reached_from(program, addr).any(|from| from == addr)
}

/// The functions that call or jump to the one at `addr`, in order.
pub fn callers(program: &Program, addr: u64) -> std::sync::Arc<[u64]> {
    program.facts().callers.get_or(addr, || {
        let callers: std::collections::BTreeSet<u64> = reached_from(program, addr)
            .filter(|caller| *caller != addr)
            .collect();
        callers.into_iter().collect()
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use vlk_loader::loader::NameSource;

    fn sites(isa: Isa, code: &[u8], target: u64) -> Vec<u64> {
        let mut image = Image::from_code(isa, 0x1000, code.to_vec());
        for addr in [0x1000, target] {
            let functions = &mut image.functions;
            vlk_loader::loader::upsert(functions, addr, None, Some(4), NameSource::Symtab);
        }
        transfers(&image).remove(&target).unwrap_or_default()
    }

    #[test]
    fn a_conditional_jump_to_a_function_calls_it() {
        for (isa, word) in [
            (Isa::AArch64, 0x5400_0080u32), // b.eq #16
            (Isa::AArch64, 0x3400_0080),    // cbz w0, #16
            (Isa::AArch64, 0xb500_0080),    // cbnz x0, #16
            (Isa::AArch64, 0x3700_0080),    // tbnz w0, #0, #16
            (Isa::AArch64, 0x1400_0004),    // b #16
            (Isa::AArch64, 0x9400_0004),    // bl #16
            (Isa::RiscV64, 0x0005_0863),    // beqz a0, 16
            (Isa::X86_64, 0x9090_0e74),     // je +14
            (Isa::I386, 0x9090_0eeb),       // jmp +14
        ] {
            let mut code = word.to_le_bytes().to_vec();
            code.resize(0x20, 0);
            assert_eq!(sites(isa, &code, 0x1010), [0x1000], "{isa:?} {word:#x}");
        }
        // beq cr0, 16
        let mut code = 0x4182_0010u32.to_be_bytes().to_vec();
        code.resize(0x20, 0);
        assert_eq!(sites(Isa::PowerPc, &code, 0x1010), [0x1000]);
    }

    #[test]
    fn a_call_through_an_import_slot_calls_the_import() {
        for (isa, displacement) in [(Isa::X86_64, 0xffau32), (Isa::I386, 0x2000)] {
            let mut code = vec![0xff, 0x15];
            code.extend(displacement.to_le_bytes());
            let mut image = Image::from_code(isa, 0x1000, code);
            image.imports.insert(0x2000, "free".to_owned());
            assert_eq!(transfers(&image)[&0x2000], [0x1000], "{isa:?}");
        }
        // adrp x8, 0x2000; ldr x8, [x8, #8]; blr x8
        let words = [0xb000_0008u32, 0xf940_0508, 0xd63f_0100];
        let code = words.iter().flat_map(|word| word.to_le_bytes()).collect();
        let mut image = Image::from_code(Isa::AArch64, 0x1000, code);
        image.imports.insert(0x2008, "free".to_owned());
        assert_eq!(transfers(&image)[&0x2008], [0x1004]);
    }
}
