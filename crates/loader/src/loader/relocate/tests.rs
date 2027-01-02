use rustc_hash::FxHashMap;

use super::{macho_aarch64_type, patch_aarch64};
use object::elf;
use vlk_analysis::lift::riscv64::decode::Xlen;

fn patched(instruction: u32, pc: u64, value: u64, r_type: elf::RelocationType) -> u32 {
    let mut bytes = instruction.to_le_bytes().to_vec();
    patch_aarch64(&mut bytes, 0, pc, value, r_type).expect("a modeled relocation");
    u32::from_le_bytes(bytes.try_into().expect("four bytes"))
}

#[test]
fn page_and_offset_relocations_address_the_target() {
    // adrp x8, 0 -> adrp x8, page 1; add x8, x8, #0 -> add x8, x8, #0x28.
    assert_eq!(
        patched(0x9000_0008, 0x10, 0x1028, elf::R_AARCH64_ADR_PREL_PG_HI21),
        0xb000_0008
    );
    assert_eq!(
        patched(0x9100_0108, 0x14, 0x1028, elf::R_AARCH64_ADD_ABS_LO12_NC),
        0x9100_a108
    );
    for (kind, expected) in [
        (elf::R_AARCH64_LDST8_ABS_LO12_NC, 0xffc00),
        (elf::R_AARCH64_LDST16_ABS_LO12_NC, 0x7fc00),
        (elf::R_AARCH64_LDST32_ABS_LO12_NC, 0x3fc00),
        (elf::R_AARCH64_LDST64_ABS_LO12_NC, 0x1fc00),
        (elf::R_AARCH64_LDST128_ABS_LO12_NC, 0xfc00),
    ] {
        assert_eq!(
            patched(0x8000_0001, 0, 0x13ff, kind),
            0x8000_0001 | expected
        );
    }
    // ldr x8, [x8] scales the offset by its 8-byte access.
    assert_eq!(
        patched(0xf940_0108, 0x14, 0x1028, elf::R_AARCH64_LDST64_ABS_LO12_NC),
        0xf940_1508
    );
}

#[test]
fn a_call_relocation_encodes_the_displacement() {
    // bl 0 at 0x20 calling 0x8: two words back.
    assert_eq!(
        patched(0x9400_0000, 0x20, 0x8, elf::R_AARCH64_CALL26),
        0x97ff_fffa
    );
}

/// The displacement the instruction at the start of `bytes` holds
/// after a RISC-V relocation of `r_type` to `value`.
fn riscv_patched(bytes: &mut [u8], pc: u64, value: u64, r_type: elf::RelocationType) -> i64 {
    super::patch_riscv(bytes, 0, pc, value, r_type, &FxHashMap::default());
    vlk_analysis::lift::riscv64::decode::decode(bytes, Xlen::Rv64)
        .unwrap()
        .imm
}

#[test]
fn riscv_branches_and_jumps_encode_the_displacement() {
    for displacement in [-4096i64, -2050, -2, 2, 14, 2046, 4094] {
        // beq a0, a1, .
        let mut branch = 0x00b5_0063u32.to_le_bytes();
        let target = 0x10_0000u64.wrapping_add_signed(displacement);
        assert_eq!(
            riscv_patched(&mut branch, 0x10_0000, target, elf::R_RISCV_BRANCH),
            displacement
        );
    }
    for displacement in [-1048576i64, -4098, -2, 2, 2048, 4096, 1048574] {
        // jal ra, .
        let mut jump = 0x0000_00efu32.to_le_bytes();
        let target = 0x20_0000u64.wrapping_add_signed(displacement);
        assert_eq!(
            riscv_patched(&mut jump, 0x20_0000, target, elf::R_RISCV_JAL),
            displacement
        );
    }
    for displacement in [-256i64, -2, 2, 30, 254] {
        // c.beqz a0, .
        let mut branch = 0xc101u16.to_le_bytes();
        let target = 0x1000u64.wrapping_add_signed(displacement);
        assert_eq!(
            riscv_patched(&mut branch, 0x1000, target, elf::R_RISCV_RVC_BRANCH),
            displacement
        );
    }
    for displacement in [-2048i64, -2, 2, 34, 1024, 2046] {
        // c.j .
        let mut jump = 0xa001u16.to_le_bytes();
        let target = 0x1000u64.wrapping_add_signed(displacement);
        assert_eq!(
            riscv_patched(&mut jump, 0x1000, target, elf::R_RISCV_RVC_JUMP),
            displacement
        );
    }
}

#[test]
fn riscv_address_pairs_reach_the_target() {
    let decode = |bytes: &[u8]| vlk_analysis::lift::riscv64::decode::decode(bytes, Xlen::Rv64);
    for displacement in [
        -0x12345i64,
        -0x801,
        -0x800,
        -1,
        0,
        0x7ff,
        0x800,
        0x7654_3210,
    ] {
        let pc = 0x4000_0000u64;
        let target = pc.wrapping_add_signed(displacement);
        // auipc ra, 0; jalr ra, 0(ra)
        let mut call = [0x0000_0097u32.to_le_bytes(), 0x0000_80e7u32.to_le_bytes()].concat();
        super::patch_riscv(
            &mut call,
            0,
            pc,
            target,
            elf::R_RISCV_CALL_PLT,
            &FxHashMap::default(),
        );
        let reached = decode(&call).unwrap().imm + decode(&call[4..]).unwrap().imm;
        assert_eq!(reached, displacement);
        // auipc a0, 0; addi a0, a0, 0; sd a1, 0(a0), the last two
        // completing the address of the first.
        let high_parts = FxHashMap::from_iter([(pc, target)]);
        let mut pair = [
            0x0000_0517u32.to_le_bytes(),
            0x0005_0513u32.to_le_bytes(),
            0x00b5_3023u32.to_le_bytes(),
        ]
        .concat();
        super::patch_riscv(
            &mut pair,
            0,
            pc,
            target,
            elf::R_RISCV_PCREL_HI20,
            &high_parts,
        );
        super::patch_riscv(
            &mut pair,
            4,
            pc + 4,
            pc,
            elf::R_RISCV_PCREL_LO12_I,
            &high_parts,
        );
        super::patch_riscv(
            &mut pair,
            8,
            pc + 8,
            pc,
            elf::R_RISCV_PCREL_LO12_S,
            &high_parts,
        );
        let high = decode(&pair).unwrap().imm;
        assert_eq!(high + decode(&pair[4..]).unwrap().imm, displacement);
        assert_eq!(high + decode(&pair[8..]).unwrap().imm, displacement);
    }
    // lui a0, 0; addi a0, a0, 0 with an absolute address.
    for address in [0u64, 0x7ff, 0x800, 0x1234_5678, 0x7fff_f7ff] {
        let mut pair = [0x0000_0537u32.to_le_bytes(), 0x0005_0513u32.to_le_bytes()].concat();
        super::patch_riscv(
            &mut pair,
            0,
            0,
            address,
            elf::R_RISCV_HI20,
            &FxHashMap::default(),
        );
        super::patch_riscv(
            &mut pair,
            4,
            4,
            address,
            elf::R_RISCV_LO12_I,
            &FxHashMap::default(),
        );
        assert_eq!(
            (decode(&pair).unwrap().imm + decode(&pair[4..]).unwrap().imm) as u64,
            address
        );
    }
}

#[test]
fn riscv_sums_and_differences_change_the_stored_value() {
    let mut data = 0x1000u32.to_le_bytes();
    super::patch_riscv(
        &mut data,
        0,
        0,
        0x234,
        elf::R_RISCV_ADD32,
        &FxHashMap::default(),
    );
    super::patch_riscv(
        &mut data,
        0,
        0,
        0x34,
        elf::R_RISCV_SUB32,
        &FxHashMap::default(),
    );
    assert_eq!(u32::from_le_bytes(data), 0x1200);
    let mut byte = [0xc5u8];
    super::patch_riscv(
        &mut byte,
        0,
        0,
        0x2a,
        elf::R_RISCV_SET6,
        &FxHashMap::default(),
    );
    assert_eq!(byte, [0xea]);
    super::patch_riscv(
        &mut byte,
        0,
        0,
        0x0a,
        elf::R_RISCV_SUB6,
        &FxHashMap::default(),
    );
    assert_eq!(byte, [0xe0]);
    let mut short = [0u8; 2];
    super::patch_riscv(&mut short, 0, 0, 8, elf::R_RISCV_JAL, &FxHashMap::default());
    assert_eq!(short, [0, 0]);
}

#[test]
fn arm_moves_take_halves_of_the_address_plus_the_addend_they_hold() {
    use object::elf;
    let patched = |word: u32, r_type| {
        let mut bytes = word.to_le_bytes().to_vec();
        assert!(super::patch_arm(&mut bytes, 0, 0, 0x1234_5678, r_type, false).is_some());
        u32::from_le_bytes(bytes.try_into().unwrap())
    };
    // movw r1, #4 and movt r1, #4: the addend is in the field.
    assert_eq!(patched(0xe300_1004, elf::R_ARM_MOVW_ABS_NC), 0xe305_167c);
    assert_eq!(patched(0xe340_1004, elf::R_ARM_MOVT_ABS), 0xe341_1234);
    // movw r1, #0xfffc: a negative addend.
    assert_eq!(patched(0xe30f_1ffc, elf::R_ARM_MOVW_ABS_NC), 0xe305_1674);
    // Thumb movw r1, #4 and movt r1, #4, the first halfword in the low half.
    assert_eq!(
        patched(0x0104_f240, elf::R_ARM_THM_MOVW_ABS_NC),
        0x617c_f245
    );
    assert_eq!(patched(0x0104_f2c0, elf::R_ARM_THM_MOVT_ABS), 0x2134_f2c1);
    let mut word = 8u32.to_le_bytes().to_vec();
    assert!(super::patch_arm(&mut word, 0, 0x100, 0x1000, elf::R_ARM_REL32, false).is_some());
    assert_eq!(word, 0xf08u32.to_le_bytes());
    // A big-endian word holds its addend big-endian.
    let mut word = 8u32.to_be_bytes().to_vec();
    assert!(super::patch_arm(&mut word, 0, 0x100, 0x1000, elf::R_ARM_REL32, true).is_some());
    assert_eq!(word, 0xf08u32.to_be_bytes());
    // An exception index entry: the low 31 bits take the distance, a
    // negative addend included, and the top bit stays.
    let prel31 = |word: u32, pc, big| {
        let mut bytes = if big {
            word.to_be_bytes()
        } else {
            word.to_le_bytes()
        }
        .to_vec();
        assert!(super::patch_arm(&mut bytes, 0, pc, 0x1000, elf::R_ARM_PREL31, big).is_some());
        let bytes = bytes.try_into().unwrap();
        if big {
            u32::from_be_bytes(bytes)
        } else {
            u32::from_le_bytes(bytes)
        }
    };
    assert_eq!(prel31(8, 0x100, false), 0xf08);
    assert_eq!(prel31(0x8000_0008, 0x100, true), 0x8000_0f08);
    assert_eq!(prel31(0x7fff_fffc, 0x2000, false), 0x7fff_effc);
    let mut other = 0u32.to_le_bytes().to_vec();
    assert!(super::patch_arm(&mut other, 0, 0, 0, elf::R_ARM_ABS32, false).is_none());
}

#[test]
fn powerpc_address_halves_fill_the_field_they_name() {
    use object::elf;
    // lis 4, 0; lwz 6, 0(4): the relocations are at the second halfword.
    let mut bytes = [0x3c, 0x80, 0, 0, 0x80, 0xc4, 0, 0].to_vec();
    super::patch_powerpc(&mut bytes, 2, 2, 0x1234_9678, elf::R_PPC_ADDR16_HA);
    super::patch_powerpc(&mut bytes, 6, 6, 0x1234_9678, elf::R_PPC_ADDR16_LO);
    assert_eq!(bytes, [0x3c, 0x80, 0x12, 0x35, 0x80, 0xc4, 0x96, 0x78]);
}

#[test]
fn mach_o_instruction_relocations_take_the_elf_types_that_do_the_same() {
    use object::macho;
    let typed = |r_type, word: u32| macho_aarch64_type(r_type, || Some(word));
    assert_eq!(
        typed(macho::ARM64_RELOC_BRANCH26, 0x9400_0000),
        Some(elf::R_AARCH64_CALL26)
    );
    assert_eq!(
        typed(macho::ARM64_RELOC_PAGE21, 0x9000_0008),
        Some(elf::R_AARCH64_ADR_PREL_PG_HI21)
    );
    assert_eq!(
        typed(macho::ARM64_RELOC_GOT_LOAD_PAGEOFF12, 0xf940_0108),
        Some(elf::R_AARCH64_LD64_GOT_LO12_NC)
    );
    // add x8, x8, #0; ldrb w0, [x8]; ldrh w0, [x8]; ldr w0, [x8];
    // ldr x0, [x8]; str q0, [x8]: the page offset scales by the access.
    for (word, expected) in [
        (0x9100_0108, elf::R_AARCH64_ADD_ABS_LO12_NC),
        (0x3940_0100, elf::R_AARCH64_LDST8_ABS_LO12_NC),
        (0x7940_0100, elf::R_AARCH64_LDST16_ABS_LO12_NC),
        (0xb940_0100, elf::R_AARCH64_LDST32_ABS_LO12_NC),
        (0xf940_0100, elf::R_AARCH64_LDST64_ABS_LO12_NC),
        (0x3d80_0100, elf::R_AARCH64_LDST128_ABS_LO12_NC),
    ] {
        assert_eq!(
            typed(macho::ARM64_RELOC_PAGEOFF12, word),
            Some(expected),
            "{word:#x}"
        );
    }
    // A page offset in an instruction of another kind, and a pointer, are
    // not instruction relocations of these kinds.
    assert_eq!(typed(macho::ARM64_RELOC_PAGEOFF12, 0xd503_201f), None);
    assert_eq!(typed(macho::ARM64_RELOC_UNSIGNED, 0), None);
}

/// A shared object whose data at 0x10200 holds 0x40 in the first word and 0x7000 in
/// the second, with a relocation of each given type for each word in turn; the
/// second dynamic symbol is at 0x11230.
fn shared_object(
    machine: u16,
    word: usize,
    order: object::Endianness,
    types: &[u32],
    explicit: bool,
) -> Vec<u8> {
    let wide = word == 8;
    let big = order == object::Endianness::Big;
    let mut bytes = vec![0; 0x800];
    let word = if wide { 8 } else { 4 };
    let mut put = |at: &mut usize, size: usize, value: u64| {
        super::write_field(&mut bytes, *at, size, big, value).unwrap();
        *at += size;
    };
    for (at, value) in [(0x200, 0x40), (0x200 + word, 0x7000)] {
        put(&mut { at }, word, value);
    }
    let (header, program, section) = if wide { (64, 56, 64) } else { (52, 32, 40) };
    let mut at = 16;
    for (size, value) in [
        (2, 3),
        (2, u64::from(machine)),
        (4, 1),
        (word, 0),
        (word, header),
        (word, 0x600),
        (4, 0),
        (2, header),
        (2, program),
        (2, 1),
        (2, section),
        (2, 4),
        (2, 1),
    ] {
        put(&mut at, size, value);
    }
    put(&mut at, 4, 1);
    if wide {
        put(&mut at, 4, 6);
    }
    for value in [0, 0x10000, 0x10000, 0x600, 0x600] {
        put(&mut at, word, value);
    }
    let mut at = 0x300 + if wide { 24 } else { 16 };
    put(&mut at, 4, 0);
    if wide {
        for (size, value) in [(1, 0x11), (1, 0), (2, 1), (8, 0x11230), (8, 0)] {
            put(&mut at, size, value);
        }
    } else {
        for (size, value) in [(4, 0x11230), (4, 0), (1, 0x11), (1, 0), (2, 1)] {
            put(&mut at, size, value);
        }
    }
    let mut at = 0x400;
    for (index, r_type) in types.iter().enumerate() {
        put(&mut at, word, 0x10200 + (index * word) as u64);
        let symbol = 1u64 << if wide { 32 } else { 8 };
        put(&mut at, word, symbol | u64::from(*r_type));
        if explicit {
            put(&mut at, word, 0x40);
        }
    }
    let table = (at - 0x400) as u64;
    let entry = table / types.len() as u64;
    let symbol = if wide { 24 } else { 16 };
    for (index, (kind, offset, size, link, entry)) in [
        (0, 0, 0, 0, 0),
        (3, 0x500, 1, 0, 0),
        (11, 0x300, symbol * 2, 1, symbol),
        (if explicit { 4 } else { 9 }, 0x400, table, 2, entry),
    ]
    .into_iter()
    .enumerate()
    {
        let mut at = 0x600 + index * section as usize;
        for (size, value) in [
            (4, 0),
            (4, kind),
            (word, 2),
            (word, 0x10000 + offset),
            (word, offset),
            (word, size),
            (4, link),
            (4, 0),
            (word, 1),
            (word, entry),
        ] {
            put(&mut at, size, value);
        }
    }
    bytes[..7].copy_from_slice(&[
        0x7f,
        b'E',
        b'L',
        b'F',
        if wide { 2 } else { 1 },
        if big { 2 } else { 1 },
        1,
    ]);
    bytes
}

#[test]
fn dynamic_relocations_fill_words_in_the_byte_order_of_the_file() {
    let filled = |machine, wide, big, types: &[u32], explicit| {
        let order = if big {
            object::Endianness::Big
        } else {
            object::Endianness::Little
        };
        let bytes = shared_object(machine, if wide { 8 } else { 4 }, order, types, explicit);
        let file = object::File::parse(bytes.as_slice()).unwrap();
        let mut relocated = std::borrow::Cow::Borrowed(bytes.as_slice());
        super::apply_dynamic(&file, &mut relocated);
        let word = if wide { 8 } else { 4 };
        let read = |at| super::field(&relocated, at, word, !big).unwrap();
        [read(0x200), read(0x200 + word)]
    };
    // PowerPC64: an address and a slot, then a relative word.
    for big in [false, true] {
        assert_eq!(filled(21, true, big, &[38, 21], true), [0x11270, 0x11270]);
        assert_eq!(filled(21, true, big, &[22], true), [0x40, 0x7000]);
    }
    // ARM: the address takes the addend it holds, the slot holds the address of
    // the code that binds it.
    for big in [false, true] {
        assert_eq!(filled(40, false, big, &[2, 22], false), [0x11270, 0x11230]);
        assert_eq!(filled(40, false, big, &[23], false), [0x40, 0x7000]);
    }
    assert_eq!(filled(3, false, false, &[1, 7], false), [0x11270, 0x11230]);
    assert_eq!(filled(8, false, true, &[3, 127], false), [0x11270, 0x11230]);
}

/// Where the loader calls a function for the value or gives a thread its place, the
/// word in the file is not the one the code reads.
#[test]
fn places_whose_value_the_file_does_not_tell_are_reported() {
    let little = object::Endianness::Little;
    let unknown = |bytes: &[u8]| -> Vec<u64> {
        let file = object::File::parse(bytes).unwrap();
        let mut filled = std::borrow::Cow::Borrowed(bytes);
        super::apply_dynamic(&file, &mut filled)
            .into_iter()
            .collect()
    };
    let types = |kinds: [elf::RelocationType; 2]| kinds.map(|kind| kind.0);
    let i386 = [elf::R_386_IRELATIVE, elf::R_386_GLOB_DAT];
    let mut bytes = shared_object(3, 4, little, &types(i386), false);
    assert_eq!(unknown(&bytes), [0x10200]);
    // The same without dynamic symbols, as a static file has it.
    let section = |index: usize| 0x600 + index * 40;
    bytes[section(2) + 4..][..4].fill(0);
    bytes[section(3) + 24..][..4].fill(0);
    assert_eq!(unknown(&bytes), [0x10200, 0x10204]);
    let thread = [elf::R_X86_64_GLOB_DAT, elf::R_X86_64_TPOFF64];
    let bytes = shared_object(62, 8, little, &types(thread), true);
    assert_eq!(unknown(&bytes), [0x10208]);
}

#[test]
fn the_descriptors_of_a_linked_file_are_those_its_loader_fills() {
    let types = [elf::R_X86_64_TLSDESC.0, elf::R_X86_64_GLOB_DAT.0];
    let bytes = shared_object(62, 8, object::Endianness::Little, &types, true);
    let image = loaded(&bytes, "descriptors");
    assert_eq!(
        image.thread_descriptors,
        std::collections::BTreeSet::from([0x10200])
    );
}

#[test]
fn a_literal_that_only_moves_with_the_image_is_not_written() {
    let types = [elf::R_ARM_RELATIVE.0, elf::R_ARM_GLOB_DAT.0];
    let bytes = shared_object(40, 4, object::Endianness::Little, &types, false);
    let image = loaded(&bytes, "literals");
    assert_eq!(
        image.literal_relocations,
        std::collections::BTreeSet::from([0x10204])
    );
}

#[test]
fn aarch64_fields_take_the_distance_or_the_part_of_the_value_they_name() {
    // b.eq, tbz w0, #0, ldr x0 (literal) and adr x0, each to 0x10 before them.
    assert_eq!(
        patched(0x5400_0000, 0x20, 0x10, elf::R_AARCH64_CONDBR19),
        0x54ff_ff80
    );
    assert_eq!(
        patched(0x3600_0000, 0x20, 0x10, elf::R_AARCH64_TSTBR14),
        0x3607_ff80
    );
    assert_eq!(
        patched(0x5800_0000, 0x20, 0x10, elf::R_AARCH64_LD_PREL_LO19),
        0x58ff_ff80
    );
    assert_eq!(
        patched(0x1000_0000, 0x20, 0x11, elf::R_AARCH64_ADR_PREL_LO21),
        0x30ff_ff80
    );
    // movz x0, #0 and movk x0, #0, lsl #16.
    let value = 0x1234_5678_9abc_def0;
    assert_eq!(
        patched(0xd280_0000, 0, value, elf::R_AARCH64_MOVW_UABS_G0_NC),
        0xd29b_de00
    );
    assert_eq!(
        patched(0xf2a0_0000, 0, value, elf::R_AARCH64_MOVW_UABS_G1_NC),
        0xf2b3_5780
    );
    // A negative value makes the movz a movn of the inverse.
    assert_eq!(
        patched(0xd280_0000, 0, (-2i64) as u64, elf::R_AARCH64_MOVW_SABS_G0),
        0x9280_0020
    );
}

#[test]
fn powerpc_halves_of_a_distance_and_predicted_branches_are_filled() {
    let filled = |word: u32, r_type| {
        let mut bytes = word.to_be_bytes().to_vec();
        super::patch_powerpc(&mut bytes, 0, 0x1000, 0x2_9010, r_type).unwrap();
        u32::from_be_bytes(bytes.try_into().unwrap())
    };
    assert_eq!(filled(0, elf::R_PPC_REL16_HA) >> 16, 3);
    assert_eq!(filled(0, elf::R_PPC_REL16_HI) >> 16, 2);
    assert_eq!(filled(0, elf::R_PPC_REL16_LO) >> 16, 0x8010);
    assert_eq!(filled(0x4182_0000, elf::R_PPC_REL14_BRTAKEN), 0x4182_8010);
}

#[test]
fn a_riscv_number_in_base_128_keeps_its_length() {
    let mut bytes = [0x80, 0x80, 0];
    let places = FxHashMap::default();
    let mut patch = |value, r_type| {
        super::patch_riscv(&mut bytes, 0, 0, value, r_type, &places).unwrap();
        bytes
    };
    assert_eq!(patch(0x1234, elf::R_RISCV_SET_ULEB128), [0xb4, 0xa4, 0]);
    assert_eq!(patch(0x1200, elf::R_RISCV_SUB_ULEB128), [0xb4, 0x80, 0]);
}

/// An object with one function of `code` and the relocations given, each at an
/// offset and against the function or an undefined symbol.
fn object_file(
    format: object::BinaryFormat,
    architecture: object::Architecture,
    order: object::Endianness,
    code: &[u32],
    relocations: &[(u64, object::RelocationFlags, bool)],
) -> Vec<u8> {
    use object::write::{Object, Relocation, StandardSection, Symbol, SymbolSection};
    let mut object = Object::new(format, architecture, order);
    let text = object.section_id(StandardSection::Text);
    let bytes: Vec<u8> = code
        .iter()
        .flat_map(|word| match order {
            object::Endianness::Little => word.to_le_bytes(),
            object::Endianness::Big => word.to_be_bytes(),
        })
        .collect();
    object.append_section_data(text, &bytes, 4);
    let mut symbol = |name: &str, section| {
        object.add_symbol(Symbol {
            name: name.into(),
            value: 0,
            size: bytes.len() as u64,
            kind: object::SymbolKind::Text,
            scope: object::SymbolScope::Linkage,
            weak: false,
            section,
            flags: object::SymbolFlags::None,
        })
    };
    let own = symbol("own", SymbolSection::Section(text));
    let other = symbol("other", SymbolSection::Undefined);
    for &(offset, flags, defined) in relocations {
        let symbol = if defined { own } else { other };
        object
            .add_relocation(
                text,
                Relocation {
                    offset,
                    symbol,
                    addend: 0,
                    flags,
                },
            )
            .unwrap();
    }
    object.write().unwrap()
}

fn loaded(bytes: &[u8], name: &str) -> crate::loader::Image {
    let path = std::env::temp_dir().join(format!("vlk-{name}-{}", std::process::id()));
    std::fs::write(&path, bytes).unwrap();
    let image = crate::loader::load_file(&path);
    std::fs::remove_file(&path).unwrap();
    image.unwrap()
}

#[test]
fn a_relocation_without_a_model_is_recorded() {
    let elf = |r_type| object::RelocationFlags::Elf { r_type };
    let bytes = object_file(
        object::BinaryFormat::Elf,
        object::Architecture::Aarch64,
        object::Endianness::Little,
        // b.eq, add x0, x0, #0 twice, ret
        &[0x5400_0000, 0x9100_0000, 0x9100_0000, 0xd65f_03c0],
        &[
            (0, elf(elf::R_AARCH64_CONDBR19), true),
            (4, elf(elf::R_AARCH64_TLSLE_ADD_TPREL_LO12_NC), true),
            (8, elf(elf::R_AARCH64_TLSDESC_CALL), false),
        ],
    );
    let image = loaded(&bytes, "unresolved");
    let start = crate::loader::named(&image, "own").addr;
    assert_eq!(
        image.unresolved_relocations,
        std::collections::BTreeMap::from([(start + 4, "type 551 against own".to_owned())])
    );
}

#[test]
fn coff_aarch64_addresses_take_the_addend_the_instructions_hold() {
    let coff = |typ| object::RelocationFlags::Coff { typ };
    let bytes = object_file(
        object::BinaryFormat::Coff,
        object::Architecture::Aarch64,
        object::Endianness::Little,
        // adrp x0, 8 and ldr x0, [x0, #8], then ret
        &[0x9000_0040, 0xf940_0400, 0xd65f_03c0],
        &[
            (0, coff(object::pe::IMAGE_REL_ARM64_PAGEBASE_REL21), true),
            (4, coff(object::pe::IMAGE_REL_ARM64_PAGEOFFSET_12L), true),
        ],
    );
    let image = loaded(&bytes, "coff-page");
    let start = crate::loader::named(&image, "own").addr;
    assert_eq!(image.unresolved_relocations, Default::default());
    let bytes = image.read_vaddr(start, 8).unwrap();
    let words = [&bytes[..4], &bytes[4..]].map(|word| u32::from_le_bytes(word.try_into().unwrap()));
    let offset = (start as u32 + 8) & 0xfff;
    assert_eq!(words, [0x9000_0000, 0xf940_0000 | (offset >> 3) << 10]);
}

#[test]
fn the_parts_of_an_address_are_listed_and_those_of_a_distance_are_not() {
    use object::{Architecture, Endianness};
    let addresses = |architecture, order, code: &[u32], relocations: &[(u64, _, bool)]| {
        let relocations: Vec<_> = relocations
            .iter()
            .map(|&(at, r_type, own)| (at, object::RelocationFlags::Elf { r_type }, own))
            .collect();
        let bytes = object_file(
            object::BinaryFormat::Elf,
            architecture,
            order,
            code,
            &relocations,
        );
        let image = loaded(&bytes, &format!("parts-{architecture:?}"));
        assert!(image.relocated.complete);
        let start = crate::loader::named(&image, "own").addr;
        image
            .relocated
            .addresses
            .iter()
            .map(|(field, address)| {
                assert_eq!(*address, start);
                field - start
            })
            .collect::<Vec<u64>>()
    };
    // lis r3, own@ha; addi r3, r3, own@l; addis r4, r4, (own - .)@ha; blr
    let powerpc = addresses(
        Architecture::PowerPc,
        Endianness::Big,
        &[0x3c60_0000, 0x3863_0000, 0x3c84_0000, 0x4e80_0020],
        &[
            (2, elf::R_PPC_ADDR16_HA, true),
            (6, elf::R_PPC_ADDR16_LO, true),
            (10, elf::R_PPC_REL16_HA, true),
        ],
    );
    assert_eq!(powerpc, [2, 6]);
    // lui v0, %hi(own); addiu v0, v0, %lo(own); jr ra; nop
    let mips = addresses(
        Architecture::Mips,
        Endianness::Big,
        &[0x3c02_0000, 0x2442_0000, 0x03e0_0008, 0],
        &[(0, elf::R_MIPS_HI16, true), (4, elf::R_MIPS_LO16, true)],
    );
    assert_eq!(mips, [0, 4]);
    // lui v0, %highest(own); daddiu v0, v0, %higher(own); lui v1, %hi(own);
    // daddiu v1, v1, %lo(own); jr ra; nop
    let mips64 = addresses(
        Architecture::Mips64,
        Endianness::Big,
        &[
            0x3c02_0000,
            0x6442_0000,
            0x3c03_0000,
            0x6463_0000,
            0x03e0_0008,
            0,
        ],
        &[
            (0, elf::R_MIPS_HIGHEST, true),
            (4, elf::R_MIPS_HIGHER, true),
            (8, elf::R_MIPS_HI16, true),
            (12, elf::R_MIPS_LO16, true),
        ],
    );
    assert_eq!(mips64, [0, 4, 8, 12]);
    // lui a0, %hi(own); lui a1, %tprel_hi(own); ret
    let riscv = addresses(
        Architecture::Riscv64,
        Endianness::Little,
        &[0x0000_0537, 0x0000_05b7, 0x0000_8067],
        &[
            (0, elf::R_RISCV_HI20, true),
            (4, elf::R_RISCV_TPREL_HI20, true),
        ],
    );
    assert_eq!(riscv, [0]);
}

#[test]
fn an_operand_after_a_byte_like_the_opcode_of_a_call_holds_an_address() {
    // sub ecx, offset other; ret
    let bytes = object_file(
        object::BinaryFormat::Elf,
        object::Architecture::I386,
        object::Endianness::Little,
        &[0x0000_e981, 0x90c3_0000],
        &[(
            2,
            object::RelocationFlags::Elf {
                r_type: elf::R_386_32,
            },
            false,
        )],
    );
    let image = loaded(&bytes, "operand");
    let field = crate::loader::named(&image, "own").addr + 2;
    let place = image.relocated.addresses[&field];
    assert_ne!(place, 0);
    assert_eq!(
        crate::loader::image_reads::word(&image, field, 4),
        Some(place)
    );
    assert!(image.relocations.is_empty());
}

#[test]
fn a_call_of_an_indirect_function_does_not_reach_its_resolver() {
    use object::write::{Object, Relocation, StandardSection, Symbol, SymbolSection};
    let mut object = Object::new(
        object::BinaryFormat::Elf,
        object::Architecture::X86_64,
        object::Endianness::Little,
    );
    let text = object.section_id(StandardSection::Text);
    // call chosen; ret; and at 8 the resolver: xor eax, eax; ret
    let code = [0xe8, 0, 0, 0, 0, 0xc3, 0xcc, 0xcc, 0x31, 0xc0, 0xc3];
    object.append_section_data(text, &code, 16);
    let mut symbol = |name: &str, value, size, kind: elf::SymbolType| {
        object.add_symbol(Symbol {
            name: name.into(),
            value,
            size,
            kind: object::SymbolKind::Text,
            scope: object::SymbolScope::Linkage,
            weak: false,
            section: SymbolSection::Section(text),
            flags: object::SymbolFlags::Elf {
                st_info: elf::SymbolInfo::new(elf::STB_GLOBAL, kind),
                st_other: elf::SymbolOther(0),
            },
        })
    };
    symbol("caller", 0, 6, elf::STT_FUNC);
    let chosen = symbol("chosen", 8, 3, elf::STT_GNU_IFUNC);
    let relocation = Relocation {
        offset: 1,
        symbol: chosen,
        addend: -4,
        flags: object::RelocationFlags::Elf {
            r_type: elf::R_X86_64_PLT32,
        },
    };
    object.add_relocation(text, relocation).unwrap();
    let image = loaded(&object.write().unwrap(), "indirect");
    let caller = crate::loader::named(&image, "caller").addr;
    let resolver = crate::loader::named(&image, "chosen.resolver").addr;
    assert_eq!(resolver, caller + 8);
    let target = image.relocations[&caller];
    assert_eq!(target, crate::loader::named(&image, "chosen").addr);
    assert_ne!(target, resolver);
}

#[test]
fn the_slots_of_an_indirect_function_have_its_name_and_no_known_value() {
    let types = [elf::R_X86_64_IRELATIVE.0, elf::R_X86_64_JUMP_SLOT.0];
    let mut bytes = shared_object(62, 8, object::Endianness::Little, &types, true);
    bytes[0x501..0x503].copy_from_slice(b"f\0");
    bytes[0x600 + 64 + 32] = 3;
    let symbol = 0x300 + 24;
    bytes[symbol] = 1;
    bytes[symbol + 4] = 0x1a;
    // The relative one names no symbol.
    bytes[0x40c] = 0;
    bytes[0x410..0x418].copy_from_slice(&0x11230u64.to_le_bytes());
    let file = object::File::parse(bytes.as_slice()).unwrap();
    let mut slots: Vec<_> = crate::loader::plt::imports(&file).into_iter().collect();
    slots.sort();
    assert_eq!(slots, [0x10200, 0x10208].map(|slot| (slot, "f".to_owned())));
    let mut filled = std::borrow::Cow::Borrowed(bytes.as_slice());
    let unknown: Vec<u64> = super::apply_dynamic(&file, &mut filled)
        .into_iter()
        .collect();
    assert_eq!(unknown, [0x10200, 0x10208]);
}

/// Puts `new` in the place of `old`, which `bytes` hold once.
fn exchange(bytes: &mut [u8], old: &[u8], new: &[u8]) {
    let places: Vec<usize> = bytes
        .windows(old.len())
        .enumerate()
        .filter_map(|(at, window)| (window == old).then_some(at))
        .collect();
    assert_eq!(places.len(), 1);
    bytes[places[0]..][..new.len()].copy_from_slice(new);
}

/// An object whose code holds the address of the common symbol `shared` of 0x120 bytes, of
/// alignment 16, whose section index is then `index`.
fn common_object(
    architecture: object::Architecture,
    order: object::Endianness,
    relocations: &[(u64, elf::RelocationType)],
    index: u16,
) -> Vec<u8> {
    use object::write::{Object, Relocation, StandardSection, Symbol, SymbolSection};
    let mut object = Object::new(object::BinaryFormat::Elf, architecture, order);
    let text = object.section_id(StandardSection::Text);
    object.append_section_data(text, &[0; 32], 16);
    let symbol = object.add_symbol(Symbol {
        name: b"shared".to_vec(),
        value: 16,
        size: 0x120,
        kind: object::SymbolKind::Data,
        scope: object::SymbolScope::Dynamic,
        weak: false,
        section: SymbolSection::Common,
        flags: object::SymbolFlags::None,
    });
    for &(offset, r_type) in relocations {
        let relocation = Relocation {
            offset,
            symbol,
            addend: 0,
            flags: object::RelocationFlags::Elf { r_type },
        };
        object.add_relocation(text, relocation).unwrap();
    }
    let mut bytes = object.write().unwrap();
    // Compilers give the symbol the type of an object.
    let entry = |kind: u8, index: u16| match order {
        object::Endianness::Little => [
            &[0x10 | kind, 0][..],
            &index.to_le_bytes(),
            &16u64.to_le_bytes(),
            &0x120u64.to_le_bytes(),
        ]
        .concat(),
        object::Endianness::Big => [
            &16u32.to_be_bytes()[..],
            &0x120u32.to_be_bytes(),
            &[0x10 | kind, 0],
            &index.to_be_bytes(),
        ]
        .concat(),
    };
    exchange(&mut bytes, &entry(5, 0xfff2), &entry(1, index));
    bytes
}

#[test]
fn the_common_symbols_of_one_machine_have_a_place_of_their_own() {
    use object::{Architecture, Endianness};
    let mips = &[(0, elf::R_MIPS_HI16), (4, elf::R_MIPS_LO16)][..];
    let x86 = &[(4, elf::R_X86_64_64)][..];
    for (architecture, order, relocations, index) in [
        (Architecture::Mips, Endianness::Big, mips, 0xff03),
        (Architecture::X86_64, Endianness::Little, x86, 0xff02),
    ] {
        let load = |index: u16| {
            let bytes = common_object(architecture, order, relocations, index);
            let image = loaded(&bytes, &format!("common-{architecture:?}-{index:x}"));
            let place = image
                .data_symbols
                .iter()
                .find(|(_, name)| *name == "shared");
            (place.map(|(at, _)| *at), image.relocated.addresses)
        };
        let common = load(0xfff2);
        assert!(common.0.is_some_and(|at| at % 16 == 0 && at != 16));
        assert_eq!(load(index), common, "{architecture:?}");
    }
    // The small undefined symbol of MIPS is one that another file defines.
    let load = |index: u16| {
        let bytes = common_object(Architecture::Mips, Endianness::Big, mips, index);
        let image = loaded(&bytes, &format!("undefined-{index:x}"));
        (image.data_symbols, image.relocated.addresses)
    };
    assert_eq!(load(0xff04), load(0));
}

#[test]
fn the_pointers_of_a_mach_o_object_hold_the_symbols_the_indirect_table_names() {
    let name = |name: &str| {
        let mut bytes = [0; 16];
        bytes[..name.len()].copy_from_slice(name.as_bytes());
        bytes
            .as_chunks::<4>()
            .0
            .iter()
            .map(|word| u32::from_le_bytes(*word))
            .collect::<Vec<u32>>()
    };
    let section = |section, segment, address, size, kind| {
        let place = 324 + address;
        [
            name(section),
            name(segment),
            vec![address, size, place, 2, 0, 0, kind, 0, 0],
        ]
        .concat()
    };
    let words = [
        // An i386 object with three load commands.
        vec![0xfeed_face, 7, 3, 1, 3, 192 + 24 + 80, 0],
        vec![1, 192, 0, 0, 0, 0, 0, 16, 324, 16, 7, 7, 2, 0],
        section("__text", "__TEXT", 0, 4, 0x8000_0400),
        section("__pointers", "__IMPORT", 4, 12, 6),
        // The symbols are at 340, the indirect table at 376, and the names at 388.
        vec![2, 24, 340, 3, 388, 19],
        vec![
            0xb, 80, 0, 0, 0, 1, 1, 2, 0, 0, 0, 0, 0, 0, 376, 3, 0, 0, 0, 0,
        ],
        // ret, and the pointers.
        vec![0x9090_90c3, 0, 0, 0],
        // _own in the first section, _table of 64 common bytes, and _out.
        vec![1, 0x010f, 0, 6, 0x0001, 64, 13, 0x0001, 0],
        vec![0, 1, 2],
    ]
    .concat();
    let mut bytes: Vec<u8> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
    assert_eq!(bytes.len(), 388);
    bytes.extend(b"\0_own\0_table\0_out\0\0");
    let image = loaded(&bytes, "pointers");
    let start = crate::loader::named(&image, "_own").addr;
    let table = *image
        .data_symbols
        .iter()
        .find(|(_, name)| *name == "_table")
        .unwrap()
        .0;
    let held = |at| {
        let bytes = image.read_vaddr(start + at, 4).unwrap();
        u64::from(u32::from_le_bytes(bytes.try_into().unwrap()))
    };
    assert_ne!(table, 0);
    assert_eq!([held(4), held(8), held(12)], [start, table, 0]);
    assert_eq!(image.relocated.addresses.get(&(start + 8)), Some(&table));
    let constant = |at| {
        let mut sections = image.constant_sections.iter();
        sections.any(|section| section.contains(&at))
    };
    assert_eq!([start + 8, start + 12].map(constant), [true, false]);
}

#[test]
fn a_powerpc_object_finds_its_table_by_calling_the_word_before_it() {
    use object::write::{Object, Relocation, StandardSection, Symbol, SymbolSection};
    let mut object = Object::new(
        object::BinaryFormat::Elf,
        object::Architecture::PowerPc,
        object::Endianness::Big,
    );
    let text = object.section_id(StandardSection::Text);
    // bl _GLOBAL_OFFSET_TABLE_-4; mflr 30; lwz 3, own@got(30); blr
    let code = [0x4800_0001u32, 0x7fc8_02a6, 0x807e_0000, 0x4e80_0020];
    let bytes: Vec<u8> = code.iter().flat_map(|word| word.to_be_bytes()).collect();
    object.append_section_data(text, &bytes, 4);
    for (name, section, offset, addend, r_type) in [
        (
            "_GLOBAL_OFFSET_TABLE_",
            SymbolSection::Undefined,
            0,
            -4,
            elf::R_PPC_LOCAL24PC,
        ),
        ("own", SymbolSection::Section(text), 10, 0, elf::R_PPC_GOT16),
    ] {
        let symbol = object.add_symbol(Symbol {
            name: name.into(),
            value: 0,
            size: 16,
            kind: object::SymbolKind::Text,
            scope: object::SymbolScope::Linkage,
            weak: false,
            section,
            flags: object::SymbolFlags::None,
        });
        let relocation = Relocation {
            offset,
            symbol,
            addend,
            flags: object::RelocationFlags::Elf { r_type },
        };
        object.add_relocation(text, relocation).unwrap();
    }
    let image = loaded(&object.write().unwrap(), "powerpc-table");
    assert_eq!(image.unresolved_relocations, Default::default());
    let own = crate::loader::named(&image, "own").addr;
    let word = |at| {
        let bytes = image.read_vaddr(at, 4).unwrap();
        u32::from_be_bytes(bytes.try_into().unwrap())
    };
    let table = image.global_pointer.unwrap();
    assert_eq!(word(table - 4), 0x4e80_0021);
    assert_eq!(image.relocations.get(&own), Some(&(table - 4)));
    let offset = u64::from(word(own + 8) & 0xffff);
    assert_eq!(u64::from(word(table + offset)), own);
}
