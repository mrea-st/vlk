use object::read::{File as ObjFile, Object, ObjectSection};
use vlk_base::target::{FloatAbi, LongDouble};

/// The float ABI field of the MIPS ABI flags.
fn mips_recorded(file: &ObjFile<'_>) -> Option<u8> {
    file.section_by_name(".MIPS.abiflags")
        .and_then(|section| section.data().ok())
        .and_then(|data| data.get(7).copied())
}

/// Whether a MIPS32 file's float registers hold 64 bits each: release 6
/// code, and what its header or its ABI flags say is for such registers.
/// Code for either kind keeps to what holds for registers in pairs.
pub(super) fn mips_wide_registers(file: &ObjFile<'_>) -> bool {
    const FP_64: u8 = 6;
    const FP_64A: u8 = 7;
    file.architecture() == object::Architecture::Mips
        && matches!(file.flags(), object::FileFlags::Elf { e_flags, .. }
            if e_flags.contains(object::elf::EF_MIPS_FP64)
                || matches!(e_flags.0 & 0xf000_0000, 0x9000_0000 | 0xa000_0000)
                || matches!(mips_recorded(file), Some(FP_64 | FP_64A)))
}

/// Whether the processors a 32-bit ARM file is for have Thumb instructions only: Windows
/// runs no others, and those of the profile for microcontrollers know no others.
pub(super) fn thumb_only(file: &ObjFile<'_>) -> bool {
    use object::BinaryFormat;
    matches!(file.format(), BinaryFormat::Coff | BinaryFormat::Pe)
        || attribute(file, "aeabi", TAG_CPU_ARCH_PROFILE) == Some(u64::from(b'M'))
}

/// The float ABI of a file. An ELF file records it: RISC-V in its header flags, ARM in
/// its header flags or build attributes, MIPS in its ABI flags or GNU
/// attributes, `PowerPC` in its GNU attributes. Where MIPS or `PowerPC`
/// records none, a file that calls the helpers doing float arithmetic in
/// software has no float registers to pass floats in. Of Apple's 32-bit ARM code that
/// for the watch alone passes floats in registers.
pub(super) fn of(file: &ObjFile<'_>) -> FloatAbi {
    if let ObjFile::MachO32(macho) = file
        && file.architecture() == object::Architecture::Arm
    {
        let subtype = macho.macho_header().cpusubtype.get(macho.endian()).id();
        return if subtype == object::macho::CPU_SUBTYPE_ARM_V7K {
            FloatAbi::Double
        } else {
            FloatAbi::Soft
        };
    }
    let object::FileFlags::Elf { e_flags, .. } = file.flags() else {
        return FloatAbi::Double;
    };
    match file.architecture() {
        object::Architecture::Riscv32 | object::Architecture::Riscv64 => {
            match e_flags.riscv_float_abi() {
                object::elf::EF_RISCV_FLOAT_ABI_SOFT => FloatAbi::Soft,
                object::elf::EF_RISCV_FLOAT_ABI_SINGLE => FloatAbi::Single,
                _ => FloatAbi::Double,
            }
        }
        object::Architecture::Arm => {
            if e_flags.0 & object::elf::EF_ARM_ABI_FLOAT_HARD != 0 {
                FloatAbi::Double
            } else if e_flags.0 & object::elf::EF_ARM_ABI_FLOAT_SOFT != 0 {
                FloatAbi::Soft
            } else if attribute(file, "aeabi", TAG_ABI_VFP_ARGS) == Some(1) {
                FloatAbi::Double
            } else {
                FloatAbi::Soft
            }
        }
        object::Architecture::Mips | object::Architecture::Mips64 => {
            let recorded = mips_recorded(file)
                .map(u64::from)
                .filter(|abi| *abi != 0)
                .or_else(|| attribute(file, "gnu", TAG_GNU_ABI_FP));
            match recorded {
                Some(3) => FloatAbi::Soft,
                Some(2) => FloatAbi::Single,
                None if calls_arithmetic_helpers(file) => FloatAbi::Soft,
                _ => FloatAbi::Double,
            }
        }
        object::Architecture::PowerPc | object::Architecture::PowerPc64 => {
            match attribute(file, "gnu", TAG_GNU_ABI_FP).map(|abi| abi & 3) {
                Some(2) => FloatAbi::Soft,
                Some(3) => FloatAbi::Single,
                None if calls_arithmetic_helpers(file) => FloatAbi::Soft,
                _ => FloatAbi::Double,
            }
        }
        _ => FloatAbi::Double,
    }
}

/// The format of `long double` where it is not one the instruction set tells: 64-bit
/// `PowerPC` records it beside the float ABI.
pub(super) fn long_double(
    file: &ObjFile<'_>,
    isa: vlk_base::target::Isa,
    format: vlk_base::target::Format,
) -> Option<LongDouble> {
    let recorded = (file.architecture() == object::Architecture::PowerPc64)
        .then(|| attribute(file, "gnu", TAG_GNU_ABI_FP))
        .flatten();
    match recorded.map(|abi| (abi >> 2) & 3) {
        Some(3) => Some(LongDouble::Quad),
        // A double.
        Some(2) => None,
        _ => vlk_arch::arch::long_double(isa, format),
    }
}

fn attribute(file: &ObjFile<'_>, vendor: &str, tag: u64) -> Option<u64> {
    let section = file.section_by_name(if vendor == "aeabi" {
        ".ARM.attributes"
    } else {
        ".gnu.attributes"
    })?;
    file_attribute(section.data().ok()?, file.is_little_endian(), vendor, tag)
}

/// Whether the file names a helper that adds, subtracts, multiplies or
/// divides floats, which code built for a float unit does with its own
/// instructions.
fn calls_arithmetic_helpers(file: &ObjFile<'_>) -> bool {
    use object::read::ObjectSymbol;
    file.symbols().chain(file.dynamic_symbols()).any(|symbol| {
        symbol.name().is_ok_and(|name| {
            matches!(
                name,
                "__addsf3"
                    | "__subsf3"
                    | "__mulsf3"
                    | "__divsf3"
                    | "__adddf3"
                    | "__subdf3"
                    | "__muldf3"
                    | "__divdf3"
            )
        })
    })
}

const TAG_CPU_ARCH_PROFILE: u64 = 7;
const TAG_ABI_VFP_ARGS: u64 = 28;
const TAG_GNU_ABI_FP: u64 = 4;

/// The integer value of a file-wide attribute in the vendor's subsection
/// of an ELF attributes section.
fn file_attribute(data: &[u8], little: bool, vendor: &str, wanted: u64) -> Option<u64> {
    let word = |bytes: &[u8]| -> Option<usize> {
        usize::try_from(super::image_reads::field(bytes, 0, 4, little)?).ok()
    };
    let mut rest = data.strip_prefix(b"A")?;
    while !rest.is_empty() {
        let length = word(rest)?;
        let subsection = rest.get(4..length)?;
        rest = rest.get(length..)?;
        let end = subsection.iter().position(|byte| *byte == 0)?;
        if &subsection[..end] != vendor.as_bytes() {
            continue;
        }
        let mut entries = &subsection[end + 1..];
        while !entries.is_empty() {
            let scope = entries[0];
            let size = word(entries.get(1..)?)?;
            let attributes = entries.get(5..size)?;
            entries = entries.get(size..)?;
            if scope == 1 {
                return find(attributes, vendor == "aeabi", wanted);
            }
        }
    }
    None
}

fn find(mut attributes: &[u8], arm: bool, wanted: u64) -> Option<u64> {
    while !attributes.is_empty() {
        let tag = uleb(&mut attributes)?;
        // Odd tags hold strings and even ones integers, except for the pair
        // of Tag_compatibility and, in the ARM ABI, the tags below it, all
        // integers but the two naming a processor.
        let text = if arm && tag < 32 {
            matches!(tag, 4 | 5)
        } else {
            tag % 2 == 1
        };
        if tag == 32 {
            uleb(&mut attributes)?;
            string(&mut attributes)?;
        } else if text {
            string(&mut attributes)?;
        } else {
            let value = uleb(&mut attributes)?;
            if tag == wanted {
                return Some(value);
            }
        }
    }
    None
}

fn uleb(bytes: &mut &[u8]) -> Option<u64> {
    super::unwind::lsda::encoding::uleb(64, |_| {
        let (&byte, rest) = bytes.split_first()?;
        *bytes = rest;
        Some(u64::from(byte))
    })
}

fn string(bytes: &mut &[u8]) -> Option<()> {
    let end = bytes.iter().position(|byte| *byte == 0)?;
    *bytes = &bytes[end + 1..];
    Some(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn section(vendor: &str, attributes: &[u8]) -> Vec<u8> {
        let mut file = vec![1];
        file.extend((5 + attributes.len() as u32).to_le_bytes());
        file.extend(attributes);
        let mut subsection = vendor.as_bytes().to_vec();
        subsection.push(0);
        subsection.extend(file);
        let mut data = vec![b'A'];
        data.extend((4 + subsection.len() as u32).to_le_bytes());
        data.extend(subsection);
        data
    }

    #[test]
    fn attributes_are_read_past_strings_and_other_vendors() {
        // Tag_CPU_name "7-A", Tag_compatibility 1 "x", Tag_ABI_VFP_args 1.
        let attributes = [5, b'7', b'-', b'A', 0, 32, 1, b'x', 0, 28, 1];
        let mut data = section("other", &[28, 0]);
        data.extend_from_slice(&section("aeabi", &attributes)[1..]);
        assert_eq!(file_attribute(&data, true, "aeabi", 28), Some(1));
        assert_eq!(file_attribute(&data, true, "aeabi", 26), None);
        // Tag_ABI_PCS_GOT_use 1 and Tag_conformance "2.09" before it.
        let attributes = [67, b'2', b'.', b'0', b'9', 0, 17, 1, 28, 1];
        assert_eq!(
            file_attribute(&section("aeabi", &attributes), true, "aeabi", 28),
            Some(1)
        );
        // A GNU subsection reads tag 5 as a string, as every odd tag.
        let gnu = section("gnu", &[5, b'a', 0, 4, 2]);
        assert_eq!(file_attribute(&gnu, true, "gnu", 4), Some(2));
        assert_eq!(file_attribute(&gnu[..gnu.len() - 1], true, "gnu", 4), None);
    }

    #[test]
    fn an_attribute_value_past_64_bits_is_rejected() {
        let widest = [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x01];
        let gnu = section("gnu", &[[4].as_slice(), &widest].concat());
        assert_eq!(file_attribute(&gnu, true, "gnu", 4), Some(u64::MAX));
        let mut wider = widest;
        wider[9] = 0x02;
        let gnu = section("gnu", &[[4].as_slice(), &wider].concat());
        assert_eq!(file_attribute(&gnu, true, "gnu", 4), None);
    }
}
