use super::*;

/// Where the instructions compared here lie.
const AT: u64 = 0x4000_0000;

fn arm(word: u32) -> Option<Instruction> {
    decode(&word.to_le_bytes(), ArmMode::Arm, false)
}

fn thumb(halves: &[u16], conditional: bool) -> Option<Instruction> {
    let bytes: Vec<u8> = halves.iter().flat_map(|half| half.to_le_bytes()).collect();
    decode(&bytes, ArmMode::Thumb, conditional)
}

/// The text the third-party decoder gives, with the operands of the pair of
/// decoders before this one.
fn before(bytes: &[u8], mode: ArmMode) -> Option<String> {
    use yaxpeax_arch::{Decoder, ReaderBuilder};
    use yaxpeax_arm::armv7;
    let decoder = armv7::InstDecoder::default()
        .allow_nonconforming(false)
        .with_thumb_mode(mode == ArmMode::Thumb);
    let mut reader = ReaderBuilder::<u32, u8>::read_at(bytes, 0);
    let instruction = decoder.decode(&mut reader).ok()?;
    let text = instruction.to_string();
    if text == "invalid" {
        return None;
    }
    let (rest, distance) = match text.split_once('$') {
        Some((rest, distance)) => (rest, Some(distance)),
        None => (text.as_str(), None),
    };
    let mut words = String::new();
    for word in rest.split_inclusive(|c: char| !c.is_ascii_alphanumeric()) {
        let name = word.trim_end_matches(|c: char| !c.is_ascii_alphanumeric());
        let number = match name {
            "sb" => "r9",
            "fp" => "r11",
            "ip" => "r12",
            name => name,
        };
        words.push_str(number);
        words.push_str(&word[name.len()..]);
    }
    if let Some(distance) = distance {
        // Its Thumb text counts from two places, neither the instruction's own address.
        let from = match (mode, bytes[1]) {
            (ArmMode::Thumb, 0xb0..=0xbf | 0xd0..=0xdf) => AT + 2,
            (ArmMode::Thumb, _) => AT + 4,
            _ => AT,
        };
        let (sign, digits) = distance.split_at(1);
        let digits = i64::from_str_radix(digits.trim_start_matches("0x"), 16).ok()?;
        let digits = if sign == "-" { -digits } else { digits };
        words.push_str(&format!("{:#x}", from.wrapping_add_signed(digits)));
    }
    Some(words)
}

/// The instruction with what the two decoders only spell differently spelled
/// one way: the names of widths and of the usual direction, shifts written as
/// moves, addresses written as sums, and numbers.
fn spelled(text: &str) -> String {
    let (name, operands) = text.split_once(' ').unwrap_or((text, ""));
    let name = name.trim_end_matches(".w");
    let mut name = match name {
        "stmia" => "stm",
        "ldmia" => "ldm",
        "srsia" => "srs",
        "rfeia" => "rfe",
        "movw" => "mov",
        "sevl" => return "hint 5".to_owned(),
        name => name,
    }
    .to_owned();
    let operands: Vec<&str> = operands.split_whitespace().collect();
    let operands = operands
        .join(" ")
        .replace("- ", "-")
        .replace("cpsr", "apsr");
    let mut operands: Vec<String> = operands
        .split(", ")
        .filter(|operand| !operand.is_empty())
        .map(|operand| {
            operand
                .split_inclusive([' ', '[', ']', '-'])
                .map(|word| {
                    let digits = word.trim_end_matches([' ', '[', ']', '-']);
                    let value = digits.strip_prefix("0x").map_or_else(
                        || digits.parse().ok(),
                        |hex| u64::from_str_radix(hex, 16).ok(),
                    );
                    value.map_or_else(
                        || word.to_owned(),
                        |value: u64| format!("{value}{}", &word[digits.len()..]),
                    )
                })
                .collect()
        })
        .collect();
    if let ("mov" | "movs", [_, _, shift]) = (name.as_str(), operands.as_mut_slice())
        && let Some((kind, amount)) = shift
            .split_once(' ')
            .map(|(kind, amount)| (kind.to_owned(), amount.to_owned()))
            .or_else(|| (shift == "rrx").then(|| ("rrx".to_owned(), String::new())))
    {
        name = name.replace("mov", &kind);
        *shift = amount;
        operands.retain(|operand| !operand.is_empty());
    }
    if let ("add" | "sub" | "adr", [_, base, offset]) = (name.as_str(), operands.as_mut_slice())
        && base == "pc"
        && offset.trim_start_matches('-').parse::<u64>().is_ok()
    {
        if name == "sub" {
            offset.insert(0, '-');
        }
        name = "adr".to_owned();
    }
    if name == "adr" {
        operands.retain(|operand| operand != "pc");
    }
    // The first source is left out where it is the destination.
    if let [first, second, _, ..] = operands.as_slice()
        && first == second
    {
        operands.remove(1);
    }
    format!("{name} {}", operands.join(", "))
}

/// Encodings on which the two decoders differ and the architecture manual
/// says why this one is right: those of `mode` whose bits under `mask` are
/// `value`.
struct Settled {
    mode: ArmMode,
    mask: u32,
    value: u32,
    reason: &'static str,
}

const fn a32(mask: u32, value: u32, reason: &'static str) -> Settled {
    Settled {
        mode: ArmMode::Arm,
        mask,
        value,
        reason,
    }
}

const fn t32(mask: u32, value: u32, reason: &'static str) -> Settled {
    Settled {
        mode: ArmMode::Thumb,
        mask,
        value,
        reason,
    }
}

/// Where both decode an instruction and the third-party decoder is wrong.
const WRONG: &[Settled] = &[
    a32(
        0x0fef_0000,
        0x028f_0000,
        "ADR: a sum past the top wraps, and S is no part of the name",
    ),
    a32(
        0x0fef_0000,
        0x024f_0000,
        "ADR: the difference is printed as a sum",
    ),
    a32(
        0xfe00_0000,
        0xfa00_0000,
        "BLX: the offset counts from 8 bytes past the instruction",
    ),
    a32(
        0x0fff_ff00,
        0x0320_f000,
        "hints: DBG, WFI, ESB and those not allocated are defined",
    ),
    a32(
        0x0e40_0000,
        0x0840_0000,
        "LDM, STM: S selects the user registers or returns",
    ),
    a32(
        0x0f80_0000,
        0x0980_0000,
        "LDM, STM: P and U set is increment before",
    ),
    a32(
        0x0f80_00f0,
        0x0180_0090,
        "LDA, STL: bits 11 to 8 tell them from LDREX and STREX",
    ),
    a32(0x0f10_f010, 0x0e10_f010, "MRC: register 15 is the flags"),
    a32(
        0x0fe0_0000,
        0x03e0_0000,
        "MVN: bits 19 to 16 are no operand",
    ),
    a32(
        0x0f90_02f0,
        0x0100_0200,
        "MRS, MSR: M and SYSm name the banked register",
    ),
    a32(0xfe50_0000, 0xf840_0000, "SRS: the mode has five bits"),
    a32(
        0x0fb0_f000,
        0x0320_f000,
        "MSR: the immediate is rotated by twice bits 11 to 8",
    ),
    t32(0xffef_f0e0, 0xea4f_0020, "LSR, ASR: a count of 0 is 32"),
    t32(0xffef_f0f0, 0xea4f_0010, "LSR: a count of 0 is 32"),
    t32(
        0xfff0_8000,
        0xf360_0000,
        "BFI, BFC: the width is msb - lsb + 1",
    ),
    t32(
        0xffff_ffff,
        0xf3af_800f,
        "hints: 15 is BTI only for the M profile",
    ),
    t32(
        0xffe0_f0c0,
        0xfac0_f080,
        "CRC32 is no saturating addition or reversal",
    ),
    t32(
        0xffe0_0080,
        0xe8c0_0080,
        "LDA, STL and their exclusives have operands",
    ),
    t32(0xfff0_f0f0, 0xfb50_f010, "SMMULR: R rounds"),
    t32(0xff70_f000, 0xf830_f000, "PLDW: W is bit 21"),
    t32(
        0xff70_f000,
        0xf930_f000,
        "a load of a signed halfword to register 15 is a hint",
    ),
    t32(
        0xffc0_d000,
        0xf380_8000,
        "MRS, MSR: M and SYSm name the banked or M-profile register",
    ),
];

/// What only this decoder takes, all of it defined.
const MISSING: &[Settled] = &[
    a32(0x0e00_0010, 0x0600_0010, "the media instructions"),
    a32(0x0f90_0df0, 0x0100_0040, "CRC32"),
    a32(0x0f90_02f0, 0x0100_0200, "MRS, MSR of a banked register"),
    a32(0x0fff_fff0, 0x012f_ff20, "BXJ"),
    a32(0x0ff0_00f0, 0x0160_0070, "SMC"),
    a32(0x0f7f_00f0, 0x014f_00d0, "LDRD from a literal"),
    a32(0x0fe0_0000, 0x0c40_0000, "MCRR of one register twice"),
    a32(0xfff1_fe20, 0xf100_0000, "CPS"),
    a32(0xfd70_f000, 0xf550_f000, "PLD"),
    a32(0xfd70_f000, 0xf510_f000, "PLDW"),
    a32(0xfd70_f000, 0xf450_f000, "PLI"),
    t32(0xec00_0800, 0xec00_0800, "coprocessors 8 to 15"),
    t32(
        0xffc0_d000,
        0xf380_8000,
        "MRS, MSR of a register of the M profile",
    ),
    t32(0xfff0_f000, 0xf7f0_a000, "UDF"),
];

/// Encodings that only the third-party decoder takes, though the manual leaves
/// them undefined or unpredictable: those that also meet `when`.
struct Refused {
    encoding: Settled,
    when: fn(u32) -> bool,
}

const fn refused(encoding: Settled, when: fn(u32) -> bool) -> Refused {
    Refused { encoding, when }
}

const fn field(word: u32, shift: u32) -> u32 {
    word >> shift & 15
}

/// The number that `imm3:imm2` of a T32 encoding makes.
const fn split_amount(word: u32) -> u32 {
    word >> 10 & 0x1c | word >> 6 & 3
}

const REFUSED: &[Refused] = &[
    refused(
        a32(
            0xfc00_0e00,
            0xfc00_0a00,
            "coprocessors 10 and 11 are the float and vector registers",
        ),
        |_| true,
    ),
    refused(
        a32(
            0x0c00_0e00,
            0x0c00_0800,
            "coprocessors 8 and 9 are the half-precision instructions",
        ),
        |word| word >> 24 & 15 != 15,
    ),
    refused(
        a32(
            0x0c00_0f00,
            0x0c00_0d00,
            "coprocessor 13 is the dot products",
        ),
        |word| word >> 24 & 15 != 15,
    ),
    refused(
        a32(
            0x0e60_0000,
            0x0860_0000,
            "LDM, STM of the user registers write no base back",
        ),
        |word| word & 0x0010_8000 != 0x0010_8000,
    ),
    refused(
        a32(0x0fff_0000, 0x0360_0000, "MSR: some field is written"),
        |_| true,
    ),
    refused(
        a32(0x0fbf_00f0, 0x0120_0000, "MSR: some field is written"),
        |_| true,
    ),
    refused(
        a32(0x0da0_0000, 0x01a0_0000, "MOV, MVN: bits 19 to 16 are zero"),
        |word| field(word, 16) != 0,
    ),
    refused(
        a32(0x0ff0_00f0, 0x0160_0070, "SMC: bits 19 to 8 are zero"),
        |word| word & 0xf_ff00 != 0,
    ),
    refused(
        a32(0x0ff0_00b0, 0x0120_00a0, "SMULW: bits 15 to 12 are zero"),
        |word| field(word, 12) != 0,
    ),
    refused(
        a32(0x0ff0_0090, 0x0160_0080, "SMUL: bits 15 to 12 are zero"),
        |word| field(word, 12) != 0,
    ),
    refused(
        t32(
            0xfbf0_8000,
            0xf360_0000,
            "BFI, BFC: msb is not below lsb, bits 26 and 5 are zero",
        ),
        |word| word & 0x0400_0020 != 0 || word & 31 < split_amount(word),
    ),
    refused(
        t32(
            0xfb70_8000,
            0xf340_0000,
            "SBFX, UBFX: the field ends in the register, bits 26 and 5 are zero",
        ),
        |word| word & 0x0400_0020 != 0 || split_amount(word) + (word & 31) > 31,
    ),
    refused(
        t32(
            0xfb50_8000,
            0xf300_0000,
            "SSAT, USAT: bits 26 and 5 are zero, and bit 4 for halfwords",
        ),
        |word| {
            let halfwords = word & 1 << 21 != 0 && split_amount(word) == 0;
            word & 0x0400_0020 != 0 || (halfwords && word & 0x10 != 0)
        },
    ),
    refused(
        t32(
            0xfff0_d000,
            0xf3a0_8000,
            "CPS: it changes something, and names what it enables",
        ),
        |word| {
            let (enable, mask, mode) = (word >> 9 & 3, word >> 5 & 7, word & 31);
            let changes = word & 0x100 != 0;
            word & 0xf_2800 != 0xf_0000
                || enable == 1
                || (enable >= 2) != (mask != 0)
                || (!changes && (enable == 0 || mode != 0))
        },
    ),
    refused(
        t32(
            0xfff0_d000,
            0xf3b0_8000,
            "CLREX and the barriers have fixed bits, and ThumbEE is gone",
        ),
        |word| {
            word & 0xf_2f00 != 0xf_0f00
                || !matches!(field(word, 4), 2 | 4..=6)
                || (field(word, 4) == 2 && field(word, 0) != 15)
        },
    ),
    refused(
        t32(
            0xff80_d000,
            0xf380_8000,
            "MRS, MSR of a banked register: bits 13, 7, 6 and 3 to 0 are zero",
        ),
        |word| word & 0x20 != 0 && word & 0x20cf != 0,
    ),
    refused(
        t32(
            0xffe0_d020,
            0xf380_8000,
            "MSR: bits 7 to 0 are zero and a field is named, or they name a register of the \
             M profile, bits 9 and 8 are zero and only the flags have a mask other than 2",
        ),
        |word| {
            let mask = word >> 10 & 3;
            let named = match word & 0xff {
                0 if word & 0xf00 != 0 => return false,
                0..=3 => mask != 0,
                5..=11 | 16..=20 | 0x88..=0x8b | 0x90 | 0x91 | 0x93 | 0x94 | 0x98 => mask == 2,
                _ => false,
            };
            !named || word & 0x300 != 0
        },
    ),
    refused(
        t32(0xffe0_0000, 0xeac0_0000, "PKH: S, T and bit 15 are zero"),
        |word| word & 0x0010_8010 != 0,
    ),
    refused(
        t32(
            0xfe40_0000,
            0xe800_0000,
            "RFE, SRS: the other bits are fixed",
        ),
        |word| {
            word >> 23 & 1 == word >> 24 & 1
                && if word & 1 << 20 != 0 {
                    word & 0xffff != 0xc000
                } else {
                    word & 0xf_ffe0 != 0xd_c000
                }
        },
    ),
    refused(
        t32(
            0xffe0_0080,
            0xe8c0_0080,
            "LDA, STL and their exclusives: a field without a register is all ones",
        ),
        |word| {
            let (load, exclusive) = (word & 1 << 20 != 0, word & 1 << 6 != 0);
            let pair = word >> 4 & 3 == 3;
            let status = !load && exclusive;
            let (n, t, t2, low) = (
                field(word, 16),
                field(word, 12),
                field(word, 8),
                field(word, 0),
            );
            (pair && !exclusive)
                || (pair == (t2 == 15))
                || (status == (low == 15))
                || n == 15
                || t == 15
                || (load && pair && t == t2)
                || (status && (low == n || low == t || (pair && low == t2)))
        },
    ),
    refused(
        t32(
            0xfe80_0800,
            0xf800_0000,
            "a register offset has bits 10 to 6 zero",
        ),
        |word| word & 0x7c0 != 0,
    ),
    refused(
        t32(
            0xfff0_0000,
            0xfb70_0000,
            "USAD8, USADA8: bits 7 to 4 are zero",
        ),
        |word| word & 0xf0 != 0,
    ),
];

/// Whether `word`, of which the third-party decoder makes `old` and this one
/// nothing, is one the manual calls unpredictable: a register where it may not
/// stand, or a bit against its fixed value, which that decoder does not see.
fn unpredictable(word: u32, old: &str, mode: ArmMode, bytes: &dyn Fn(u32) -> Vec<u8>) -> bool {
    let (name, operands) = old.split_once(' ').unwrap_or((old, ""));
    let mut registers: Vec<&str> = operands
        .split(|c: char| !c.is_ascii_alphanumeric())
        .filter(|word| *word == "sp" || *word == "lr" || *word == "pc" || word.starts_with('r'))
        .collect();
    let count = registers.len();
    registers.sort_unstable();
    registers.dedup();
    if registers.contains(&"pc") || registers.len() < count {
        return true;
    }
    if let Some((_, list)) = operands.split_once('{') {
        let listed = list.trim_end_matches(['}', ' ', '^']);
        let few = usize::from(mode == ArmMode::Thumb && word > 0xffff) + 1;
        if listed.is_empty() || listed.split(',').count() < few || listed.contains("sp") {
            return true;
        }
    }
    // IT with no condition, a CPS that changes nothing, a CMP of two low
    // registers in the encoding for high ones.
    if mode == ArmMode::Thumb
        && ((name.starts_with("it") && operands == "al")
            || (name.starts_with("cpsi") && operands.is_empty())
            || word & 0xffc0 == 0x4500)
    {
        return true;
    }
    let unseen: Vec<u32> = (0..if word > 0xffff { 32 } else { 16 })
        .map(|bit| 1 << bit)
        .filter(|bit| before(&bytes(word ^ bit), mode).as_deref() == Some(old))
        .collect();
    let named = spelled(old);
    (1..1u32 << unseen.len().min(14)).any(|choice| {
        let flipped = unseen
            .iter()
            .enumerate()
            .filter(|(index, _)| choice >> index & 1 != 0)
            .fold(word, |word, (_, bit)| word ^ bit);
        decode(&bytes(flipped), mode, false)
            .is_some_and(|instruction| spelled(&instruction.text(AT)) == named)
    })
}

/// Fails with one example for each pair of mnemonics on which the decoders
/// differ over `words` and no entry above settles it.
fn compare(words: impl Iterator<Item = u32>, mode: ArmMode, bytes: &dyn Fn(u32) -> Vec<u8>) {
    let mut open = std::collections::BTreeMap::new();
    let covers = |entry: &Settled, word| entry.mode == mode && word & entry.mask == entry.value;
    let settled = |list: &[Settled], word| list.iter().any(|entry| covers(entry, word));
    let refused = |word| {
        let mut entries = REFUSED.iter();
        entries.any(|entry| covers(&entry.encoding, word) && (entry.when)(word))
    };
    for word in words {
        let encoding = bytes(word);
        let old = before(&encoding, mode);
        let new = decode(&encoding, mode, false);
        // The extensions have decoders of their own, compared where they are.
        if let Some(Instruction {
            op: Op::Media(_) | Op::Float(_) | Op::Simd(_),
            ..
        }) = new
        {
            continue;
        }
        let new = new.map(|instruction| instruction.text(AT));
        let right = match (&old, &new) {
            (None, None) => true,
            (Some(old), Some(new)) => spelled(old) == spelled(new) || settled(WRONG, word),
            (None, Some(_)) => settled(MISSING, word),
            (Some(old), None) => refused(word) || unpredictable(word, old, mode, bytes),
        };
        if !right {
            let mnemonic = |text: &Option<String>| {
                let text = text.as_deref().unwrap_or("-");
                text.split(' ').next().unwrap_or_default().to_owned()
            };
            open.entry((mnemonic(&old), mnemonic(&new)))
                .or_insert_with(|| format!("{word:08x}  {old:?}  {new:?}"));
        }
    }
    let open: Vec<String> = open.into_values().collect();
    assert!(open.is_empty(), "{}", open.join("\n"));
}

/// A prime, so that every field of the encodings varies.
const STEP: usize = 4099;

#[test]
fn a32_encodings_decode_as_the_manual_defines_them() {
    // One condition, and the encodings without one.
    let words = (0..1u32 << 28).step_by(STEP);
    compare(
        words.flat_map(|word| [0xe000_0000 | word, 0xf000_0000 | word]),
        ArmMode::Arm,
        &|word| word.to_le_bytes().to_vec(),
    );
}

#[test]
fn t32_encodings_decode_as_the_manual_defines_them() {
    compare(
        (0..0xe800).chain((0xe800_0000..=u32::MAX).step_by(STEP)),
        ArmMode::Thumb,
        &|word| {
            let [a, b, c, d] = word.to_le_bytes();
            if word > 0xffff {
                vec![c, d, a, b]
            } else {
                vec![a, b]
            }
        },
    );
}

#[test]
fn every_settled_difference_says_why_and_can_match() {
    let refused = REFUSED.iter().map(|entry| &entry.encoding);
    for entry in WRONG.iter().chain(MISSING).chain(refused) {
        assert_eq!(entry.value & !entry.mask, 0, "{}", entry.reason);
    }
}

#[test]
fn an_immediate_carries_the_bit_its_rotation_brings_to_the_top() {
    // tst r0, #0x80000000 by a rotation; tst r0, #255 without one.
    for (word, carry) in [(0xe310_0102, Some(true)), (0xe310_00ff, None)] {
        let Op::Alu {
            operand: Operand::Immediate { carry: found, .. },
            ..
        } = arm(word).unwrap().op
        else {
            panic!("{word:x}");
        };
        assert_eq!(found, carry, "{word:x}");
    }
}

#[test]
fn an_it_block_leaves_the_flags_to_comparisons() {
    for (half, conditional, flags) in [
        (0x2001, false, true),
        (0x2001, true, false),
        // cmp r0, #1
        (0x2801, true, true),
    ] {
        let instruction = thumb(&[half], conditional).unwrap();
        assert_eq!(instruction.changes_flags(), flags, "{half:x}");
    }
}

#[test]
fn a_vector_transfer_names_the_alignment_of_its_address() {
    for (word, text) in [
        (0xf461_0a6f, "vld1.16 {d16, d17}, [r1:128]"),
        (0xf461_0a4f, "vld1.16 {d16, d17}, [r1]"),
        (0xf441_02ff, "vst1.64 {d16, d17, d18, d19}, [r1:256]"),
        (0xf4a1_041f, "vld1.16 {d0[0]}, [r1:16]"),
        (0xf4a1_083f, "vld1.32 {d0[0]}, [r1:32]"),
        (0xf4a1_091f, "vld2.32 {d0[0], d1[0]}, [r1:64]"),
        (0xf4a1_0b1f, "vld4.32 {d0[0], d1[0], d2[0], d3[0]}, [r1:64]"),
        (
            0xf4a1_0b2f,
            "vld4.32 {d0[0], d1[0], d2[0], d3[0]}, [r1:128]",
        ),
        (0xf4a1_0fdf, "vld4.32 {d0[], d1[], d2[], d3[]}, [r1:128]"),
        (0xf4a1_0f9f, "vld4.32 {d0[], d1[], d2[], d3[]}, [r1:64]"),
    ] {
        assert_eq!(arm(word).unwrap().text(0), text, "{word:x}");
    }
}

#[test]
fn a_multiple_transfer_names_where_it_starts() {
    for (word, text) in [
        (0xe880_0006, "stm r0, {r1, r2}"),
        (0xe980_0006, "stmib r0, {r1, r2}"),
        (0xe900_0006, "stmdb r0, {r1, r2}"),
        (0xe800_0006, "stmda r0, {r1, r2}"),
        (0xe990_0006, "ldmib r0, {r1, r2}"),
        (0xe810_0006, "ldmda r0, {r1, r2}"),
    ] {
        assert_eq!(arm(word).unwrap().text(0), text, "{word:x}");
    }
}

/// Bits 22 and 21 are a register's top bit and the direction there, no width.
#[test]
fn vector_transfers_decode_in_thumb_for_every_register() {
    for (halves, text) in [
        ([0xf961, 0x0a8d], "vld1.32 {d16, d17}, [r1]!"),
        ([0xf921, 0x0a8d], "vld1.32 {d0, d1}, [r1]!"),
        ([0xf941, 0x0a8d], "vst1.32 {d16, d17}, [r1]!"),
        ([0xf9e1, 0x080f], "vld1.32 {d16[0]}, [r1]"),
    ] {
        assert_eq!(thumb(&halves, false).unwrap().text(0), text);
    }
}

#[test]
fn a_special_register_has_a_name_or_the_encoding_is_none() {
    // SYSm 7 with M clear, and the M-profile register 4, name nothing.
    assert!(arm(0xe107_0200).is_none());
    assert!(thumb(&[0xf3e7, 0x8420], false).is_none());
    assert!(thumb(&[0xf380, 0x8804], false).is_none());
    for (halves, text) in [
        ([0xf3e0, 0x8230], "mrs r2, lr_irq"),
        ([0xf380, 0x8808], "msr msp, r0"),
        ([0xf3ef, 0x8308], "mrs r3, msp"),
    ] {
        assert_eq!(thumb(&halves, false).unwrap().text(0), text);
    }
}

#[test]
fn arm_code_changes_the_state_of_the_processor() {
    for (word, text) in [
        (0xf102_0013, "cps 0x13"),
        (0xf10e_0093, "cpsid i, 0x13"),
        (0xf108_0080, "cpsie i"),
        (0xf101_0200, "setend be"),
    ] {
        assert_eq!(arm(word).unwrap().text(0), text);
    }
}

/// The architecture has let register 13 stand there since version 8.
#[test]
fn the_stack_pointer_is_an_operand_like_another() {
    for (halves, text) in [
        ([0xf140, 0x0d07], "adc sp, r0, 0x7"),
        ([0xeb40, 0x000d], "adc.w r0, r0, sp"),
        ([0xfa9d, 0xf103], "sadd16 r1, sp, r3"),
        ([0xfb54, 0xd305], "smmla r3, r4, r5, sp"),
        ([0xfb54, 0x6d05], "smmla sp, r4, r5, r6"),
    ] {
        assert_eq!(thumb(&halves, false).unwrap().text(0), text);
    }
}
