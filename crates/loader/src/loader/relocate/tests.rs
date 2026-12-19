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
        assert!(super::patch_arm(
            &mut bytes,
            0,
            0,
            0x1234_5678,
            r_type,
            false
        ));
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
    assert!(super::patch_arm(
        &mut word,
        0,
        0x100,
        0x1000,
        elf::R_ARM_REL32,
        false
    ));
    assert_eq!(word, 0xf08u32.to_le_bytes());
    // A big-endian word holds its addend big-endian.
    let mut word = 8u32.to_be_bytes().to_vec();
    assert!(super::patch_arm(
        &mut word,
        0,
        0x100,
        0x1000,
        elf::R_ARM_REL32,
        true
    ));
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
        assert!(super::patch_arm(
            &mut bytes,
            0,
            pc,
            0x1000,
            elf::R_ARM_PREL31,
            big
        ));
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
    assert!(!super::patch_arm(
        &mut other,
        0,
        0,
        0,
        elf::R_ARM_ABS32,
        false
    ));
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
