use std::fmt;

use yaxpeax_arm::armv7::ConditionCode;

use super::{Lifter, float, media, simd};
use vlk_ir::ir::{BinOp, Expr};
use vlk_loader::loader::ArmMode;

#[derive(Clone, Copy)]
pub enum Instruction {
    Float(float::Instruction),
    Simd(simd::Instruction),
    Media(media::Instruction),
    /// SMMUL, SMMLA and SMMLS: the high word of a signed 64-bit product,
    /// added to or, when `subtract`, taken from `addend` in the high word,
    /// and rounded when `round`.
    HighMultiply {
        destination: u8,
        left: u8,
        right: u8,
        addend: Option<u8>,
        subtract: bool,
        round: bool,
    },
    Extend {
        destination: u8,
        addend: Option<u8>,
        source: u8,
        rotation: u8,
        width: u8,
        signed: bool,
    },
    Divide {
        destination: u8,
        left: u8,
        right: u8,
        signed: bool,
    },
    Bitfield {
        destination: u8,
        source: u8,
        start: u8,
        width: u8,
    },
    Reverse {
        destination: u8,
        source: u8,
    },
    /// BFI, and BFC without a `source`: bits `start` to `start + width` of
    /// the destination from the low bits of the source, or cleared.
    Insert {
        destination: u8,
        source: Option<u8>,
        start: u8,
        width: u8,
    },
    /// SXTB16, UXTB16 and their adding forms: bytes 0 and 2 of the rotated
    /// source, each extended to a halfword and added to that of `addend`.
    ExtendPair {
        destination: u8,
        addend: Option<u8>,
        source: u8,
        rotation: u8,
        signed: bool,
    },
    /// PKHBT, and PKHTB when `top`: one halfword of `kept` and the other of
    /// `shifted` shifted left, or arithmetically right when `top`.
    Pack {
        destination: u8,
        kept: u8,
        shifted: u8,
        shift: u8,
        top: bool,
    },
}

pub(super) fn condition(code: u8) -> ConditionCode {
    use ConditionCode::*;
    [EQ, NE, HS, LO, MI, PL, VS, VC, HI, LS, GE, LT, GT, LE, AL][usize::from(code.min(14))]
}

pub(super) fn decode(bytes: &[u8], mode: ArmMode) -> Option<Instruction> {
    let [a, b, c, d, ..] = bytes else {
        return None;
    };
    let word = match mode {
        ArmMode::Arm => u32::from_le_bytes([*a, *b, *c, *d]),
        ArmMode::Thumb => {
            u32::from(u16::from_le_bytes([*a, *b])) << 16 | u32::from(u16::from_le_bytes([*c, *d]))
        }
        ArmMode::Data => return None,
    };
    let thumb = mode == ArmMode::Thumb;
    if let Some(instruction) = simd::decode(word, thumb) {
        return Some(Instruction::Simd(instruction));
    }
    if let Some(instruction) = float::decode(word, thumb) {
        return Some(Instruction::Float(instruction));
    }
    if let Some(instruction) = media::decode(word, thumb) {
        return Some(Instruction::Media(instruction));
    }
    let register_number = |shift: u32| ((word >> shift) & 15) as u8;
    let insert = |destination: u8, source: u8, start: u32, end: u32| {
        let forbidden = destination == 15 || (thumb && (destination == 13 || source == 13));
        (!forbidden && end >= start).then(|| Instruction::Insert {
            destination,
            source: (source != 15).then_some(source),
            start: start as u8,
            width: (end - start + 1) as u8,
        })
    };
    let pack = |destination: u8, kept: u8, shifted: u8, shift: u32| {
        let forbidden = |register: u8| register == 15 || (thumb && register == 13);
        let top = word & (1 << if thumb { 5 } else { 6 }) != 0;
        (![destination, kept, shifted].into_iter().any(forbidden)).then_some(Instruction::Pack {
            destination,
            kept,
            shifted,
            shift: if top && shift == 0 { 32 } else { shift as u8 },
            top,
        })
    };
    if thumb && word & 0xfff0_8010 == 0xeac0_0000 {
        return pack(
            register_number(8),
            register_number(16),
            register_number(0),
            ((word >> 10) & 0x1c) | ((word >> 6) & 3),
        );
    }
    if mode == ArmMode::Arm && word >> 28 < 15 {
        if word & 0x0ff0_0030 == 0x0680_0010 {
            return pack(
                register_number(12),
                register_number(16),
                register_number(0),
                (word >> 7) & 31,
            );
        }
        if word & 0x0fe0_0070 == 0x07c0_0010 {
            return insert(
                register_number(12),
                register_number(0),
                (word >> 7) & 31,
                (word >> 16) & 31,
            );
        }
        if word & 0x0f80_03f0 == 0x0680_0070 {
            let signed = word & (1 << 22) == 0;
            if register_number(12) == 15 || register_number(0) == 15 {
                return None;
            }
            let width = match (word >> 20) & 3 {
                0 => {
                    return Some(Instruction::ExtendPair {
                        destination: register_number(12),
                        addend: (register_number(16) != 15).then_some(register_number(16)),
                        source: register_number(0),
                        rotation: ((word >> 10) & 3) as u8 * 8,
                        signed,
                    });
                }
                2 => 1,
                3 => 2,
                _ => return None,
            };
            return Some(Instruction::Extend {
                destination: register_number(12),
                addend: (register_number(16) != 15).then_some(register_number(16)),
                source: register_number(0),
                rotation: ((word >> 10) & 3) as u8 * 8,
                width,
                signed,
            });
        }
        if word & 0x0fd0_f0f0 == 0x0710_f010 {
            if register_number(16) == 15 || register_number(0) == 15 || register_number(8) == 15 {
                return None;
            }
            return Some(Instruction::Divide {
                destination: register_number(16),
                left: register_number(0),
                right: register_number(8),
                signed: word & (1 << 21) == 0,
            });
        }
        if word & 0x0ff0_0010 == 0x0750_0010 {
            let subtract = match (word >> 6) & 3 {
                0 => false,
                3 => true,
                _ => return None,
            };
            let addend = register_number(12);
            if [16, 0, 8]
                .into_iter()
                .any(|shift| register_number(shift) == 15)
                || (subtract && addend == 15)
            {
                return None;
            }
            return Some(Instruction::HighMultiply {
                destination: register_number(16),
                left: register_number(0),
                right: register_number(8),
                addend: (addend != 15).then_some(addend),
                subtract,
                round: word & (1 << 5) != 0,
            });
        }
        if word & 0x0fff_0ff0 == 0x06bf_0f30
            && register_number(12) != 15
            && register_number(0) != 15
        {
            return Some(Instruction::Reverse {
                destination: register_number(12),
                source: register_number(0),
            });
        }
        if word & 0x0fe0_0070 == 0x07e0_0050 {
            let start = ((word >> 7) & 31) as u8;
            let width = ((word >> 16) & 31) as u8 + 1;
            if register_number(12) == 15
                || register_number(0) == 15
                || u16::from(start) + u16::from(width) > 32
            {
                return None;
            }
            return Some(Instruction::Bitfield {
                destination: register_number(12),
                source: register_number(0),
                start,
                width,
            });
        }
    }
    if thumb && matches!(word >> 20, 0xfb5 | 0xfb6) && word & 0xe0 == 0 {
        let subtract = word >> 20 == 0xfb6;
        let addend = register_number(12);
        let bad = |register: u8| matches!(register, 13 | 15);
        if [16, 8, 0]
            .into_iter()
            .any(|shift| bad(register_number(shift)))
            || addend == 13
            || (subtract && addend == 15)
        {
            return None;
        }
        return Some(Instruction::HighMultiply {
            destination: register_number(8),
            left: register_number(16),
            right: register_number(0),
            addend: (addend != 15).then_some(addend),
            subtract,
            round: word & (1 << 4) != 0,
        });
    }
    if thumb && word & 0xfff0_8020 == 0xf360_0000 {
        return insert(
            register_number(8),
            register_number(16),
            ((word >> 10) & 0x1c) | ((word >> 6) & 3),
            word & 31,
        );
    }
    if thumb && word & 0xffe0_f0c0 == 0xfa20_f080 {
        let destination = register_number(8);
        let source = register_number(0);
        let base = register_number(16);
        if [destination, source]
            .iter()
            .any(|register| matches!(register, 13 | 15))
            || base == 13
        {
            return None;
        }
        return Some(Instruction::ExtendPair {
            destination,
            addend: (base != 15).then_some(base),
            source,
            rotation: ((word >> 4) & 3) as u8 * 8,
            signed: word & (1 << 20) == 0,
        });
    }
    if mode == ArmMode::Thumb && word & 0xffa0_f0c0 == 0xfa00_f080 {
        let destination = register_number(8);
        let source = register_number(0);
        let base = register_number(16);
        if [destination, source]
            .iter()
            .any(|register| matches!(register, 13 | 15))
            || base == 13
        {
            return None;
        }
        return Some(Instruction::Extend {
            destination,
            addend: (base != 15).then_some(base),
            source,
            rotation: ((word >> 4) & 3) as u8 * 8,
            width: if word & (1 << 22) != 0 { 1 } else { 2 },
            signed: word & (1 << 20) == 0,
        });
    }
    None
}

impl Instruction {
    pub(super) fn execute(self, lifter: &mut Lifter<'_>, pc: u64, thumb: bool) {
        match self {
            Self::Float(instruction) => instruction.execute(lifter, pc, thumb),
            Self::Simd(instruction) => instruction.execute(lifter, pc, thumb),
            Self::Media(instruction) => instruction.execute(lifter),
            Self::Extend {
                destination,
                addend,
                source,
                rotation,
                width,
                signed,
            } => {
                let mut value =
                    super::extend(Expr::reg(u16::from(source), 32), width, signed, rotation);
                if let Some(addend) = addend {
                    value = Expr::bin(BinOp::Add, Expr::reg(u16::from(addend), 32), value);
                }
                lifter.assign(destination, value);
            }
            Self::HighMultiply {
                destination,
                left,
                right,
                addend,
                subtract,
                round,
            } => {
                let word = |register| Expr::SignExtend {
                    value: Box::new(Expr::reg(u16::from(register), 32)),
                    width: 4,
                };
                let mut product = Expr::bin(BinOp::Mul, word(left), word(right));
                if let Some(addend) = addend {
                    let high = Expr::bin(
                        BinOp::Shl,
                        Expr::reg(u16::from(addend), 32),
                        Expr::constant(32),
                    );
                    let op = if subtract { BinOp::Sub } else { BinOp::Add };
                    product = Expr::bin(op, high, product);
                }
                if round {
                    product = Expr::bin(BinOp::Add, product, Expr::constant(0x8000_0000));
                }
                lifter.assign(
                    destination,
                    Expr::bin(BinOp::Shr, product, Expr::constant(32)),
                );
            }
            Self::Divide {
                destination,
                left,
                right,
                signed,
            } => {
                let value = super::divide(
                    Expr::reg(u16::from(left), 32),
                    Expr::reg(u16::from(right), 32),
                    signed,
                );
                lifter.assign(destination, value);
            }
            Self::Bitfield {
                destination,
                source,
                start,
                width,
            } => {
                lifter.assign(
                    destination,
                    super::bitfield(
                        Expr::reg(u16::from(source), 32),
                        u64::from(start),
                        u64::from(width),
                    ),
                );
            }
            Self::Reverse {
                destination,
                source,
            } => {
                let value = super::super::reverse_bytes(Expr::reg(u16::from(source), 32), 32, 4);
                lifter.assign(destination, value);
            }
            Self::Insert {
                destination,
                source,
                start,
                width,
            } => {
                let field = ((1u64 << width) - 1) << start;
                let kept = Expr::bin(
                    BinOp::And,
                    Expr::reg(u16::from(destination), 32),
                    Expr::constant(!field & 0xffff_ffff),
                );
                let value = match source {
                    Some(source) => Expr::bin(
                        BinOp::Or,
                        kept,
                        Expr::bin(
                            BinOp::And,
                            Expr::bin(
                                BinOp::Shl,
                                Expr::reg(u16::from(source), 32),
                                Expr::constant(u64::from(start)),
                            ),
                            Expr::constant(field),
                        ),
                    ),
                    None => kept,
                };
                lifter.assign(destination, value);
            }
            Self::ExtendPair {
                destination,
                addend,
                source,
                rotation,
                signed,
            } => {
                let half = |lane: u8| {
                    let byte = super::extend(
                        Expr::reg(u16::from(source), 32),
                        1,
                        signed,
                        (rotation + lane * 16) % 32,
                    );
                    let sum = match addend {
                        Some(addend) => Expr::bin(
                            BinOp::Add,
                            Expr::bin(
                                BinOp::Shr,
                                Expr::reg(u16::from(addend), 32),
                                Expr::constant(u64::from(lane) * 16),
                            ),
                            byte,
                        ),
                        None => byte,
                    };
                    Expr::bin(BinOp::And, sum, Expr::constant(0xffff))
                };
                lifter.assign(
                    destination,
                    Expr::bin(
                        BinOp::Or,
                        half(0),
                        Expr::bin(BinOp::Shl, half(1), Expr::constant(16)),
                    ),
                );
            }
            Self::Pack {
                destination,
                kept,
                shifted,
                shift,
                top,
            } => {
                let source = Expr::reg(u16::from(shifted), 32);
                let (moved, mask) = if top {
                    let signed = Expr::SignExtend {
                        value: Box::new(source),
                        width: 4,
                    };
                    let amount = Expr::constant(u64::from(shift.min(31)));
                    (Expr::bin(BinOp::Sar, signed, amount), 0xffff)
                } else {
                    let amount = Expr::constant(u64::from(shift));
                    (Expr::bin(BinOp::Shl, source, amount), 0xffff_0000)
                };
                lifter.assign(
                    destination,
                    Expr::bin(
                        BinOp::Or,
                        Expr::bin(
                            BinOp::And,
                            Expr::reg(u16::from(kept), 32),
                            Expr::constant(!mask & 0xffff_ffff),
                        ),
                        Expr::bin(BinOp::And, moved, Expr::constant(mask)),
                    ),
                );
            }
        }
    }
}

impl fmt::Display for Instruction {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Float(instruction) => instruction.fmt(f),
            Self::Simd(instruction) => instruction.fmt(f),
            Self::Media(instruction) => instruction.fmt(f),
            Self::Extend {
                destination,
                addend,
                source,
                rotation,
                width,
                signed,
            } => {
                if let Err(error) = write!(
                    f,
                    "{}xt{}{} r{destination}, ",
                    if *signed { "s" } else { "u" },
                    if addend.is_some() { "a" } else { "" },
                    if *width == 1 { "b" } else { "h" }
                ) {
                    return Err(error);
                }
                if let Some(addend) = addend
                    && let Err(error) = write!(f, "r{addend}, ")
                {
                    return Err(error);
                }
                write!(f, "r{source}, ror #{rotation}")
            }
            Self::HighMultiply {
                destination,
                left,
                right,
                addend,
                subtract,
                round,
            } => {
                let name = match (addend, subtract) {
                    (None, _) => "smmul",
                    (Some(_), false) => "smmla",
                    (Some(_), true) => "smmls",
                };
                let round = if *round { "r" } else { "" };
                match addend {
                    Some(addend) => write!(
                        f,
                        "{name}{round} r{destination}, r{left}, r{right}, r{addend}"
                    ),
                    None => write!(f, "{name}{round} r{destination}, r{left}, r{right}"),
                }
            }
            Self::Divide {
                destination,
                left,
                right,
                signed,
            } => write!(
                f,
                "{}div r{destination}, r{left}, r{right}",
                if *signed { "s" } else { "u" }
            ),
            Self::Bitfield {
                destination,
                source,
                start,
                width,
            } => write!(f, "ubfx r{destination}, r{source}, #{start}, #{width}"),
            Self::Reverse {
                destination,
                source,
            } => write!(f, "rev r{destination}, r{source}"),
            Self::Insert {
                destination,
                source: Some(source),
                start,
                width,
            } => write!(f, "bfi r{destination}, r{source}, #{start}, #{width}"),
            Self::Insert {
                destination,
                source: None,
                start,
                width,
            } => write!(f, "bfc r{destination}, #{start}, #{width}"),
            Self::ExtendPair {
                destination,
                addend,
                source,
                rotation,
                signed,
            } => {
                let kind = if *signed { "s" } else { "u" };
                match addend {
                    Some(addend) => write!(
                        f,
                        "{kind}xtab16 r{destination}, r{addend}, r{source}, ror #{rotation}"
                    ),
                    None => write!(f, "{kind}xtb16 r{destination}, r{source}, ror #{rotation}"),
                }
            }
            Self::Pack {
                destination,
                kept,
                shifted,
                shift,
                top,
            } => {
                let (name, kind) = if *top { ("tb", "asr") } else { ("bt", "lsl") };
                write!(
                    f,
                    "pkh{name} r{destination}, r{kept}, r{shifted}, {kind} #{shift}"
                )
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn invalid_and_truncated_encodings_are_not_accepted() {
        for bytes in [&[][..], &[0x70, 0, 0xaf][..]] {
            assert!(decode(bytes, ArmMode::Arm).is_none());
            assert!(decode(bytes, ArmMode::Thumb).is_none());
        }
        for word in [
            0xf6af_0070u32,
            0xe6af_f070,
            0xe6af_007f,
            0xe710_ff10,
            0xe7ff_0fd0,
            0xee10_fa10,
        ] {
            assert!(
                decode(&word.to_le_bytes(), ArmMode::Arm).is_none(),
                "{word:08x}"
            );
        }
        assert!(decode(&[0x30, 0xfe, 0x00, 0x0a], ArmMode::Thumb).is_none());
        for bytes in [
            [0x51, 0xfa, 0x82, 0xfd],
            [0x51, 0xfa, 0x8f, 0xf0],
            [0x5d, 0xfa, 0x82, 0xf0],
            [0x51, 0xfa, 0xc2, 0xf0],
        ] {
            assert!(decode(&bytes, ArmMode::Thumb).is_none(), "{bytes:x?}");
        }
    }
    #[test]
    fn vmrs_after_a_call_is_unsupported() {
        use rustc_hash::FxHashSet;
        use vlk_base::target::Isa;
        use vlk_loader::loader::Image;

        for (words, supported) in [
            (vec![0xeef1_fa10, 0xe12f_ff1e], true),
            (vec![0xeeb4_0b41, 0xeef1_fa10, 0xe12f_ff1e], true),
            (
                vec![0xeeb4_0b41, 0xeb00_0100, 0xeef1_fa10, 0xe12f_ff1e],
                false,
            ),
        ] {
            let code: Vec<u8> = words
                .iter()
                .flat_map(|word: &u32| word.to_le_bytes())
                .collect();
            let size = code.len() as u64;
            let program = vlk_program::program::Program::new(Image::from_code(Isa::Arm32, 0, code));
            let blocks = super::super::lift(
                &program,
                0,
                program.image.read_vaddr(0, size).unwrap(),
                &FxHashSet::default(),
                &|_| Default::default(),
            )
            .unwrap();
            let unsupported = blocks
                .iter()
                .flat_map(|block| &block.stmts)
                .any(|stmt| matches!(stmt, vlk_ir::ir::Stmt::Unsupported { .. }));
            assert_eq!(!unsupported, supported, "{blocks:?}");
        }
    }

    #[test]
    fn bit_field_inserts_and_byte_pair_extensions_decode_in_both_modes() {
        let thumb = |word: u32| {
            let high = ((word >> 16) as u16).to_le_bytes();
            let low = (word as u16).to_le_bytes();
            decode(&[high[0], high[1], low[0], low[1]], ArmMode::Thumb)
        };
        let arm = |word: u32| decode(&word.to_le_bytes(), ArmMode::Arm);
        for (decoded, text) in [
            (arm(0xe7cf_0411), "bfi r0, r1, #8, #8"),
            (arm(0xe7df_041f), "bfc r0, #8, #24"),
            (thumb(0xf361_200f), "bfi r0, r1, #8, #8"),
            (thumb(0xf36f_0307), "bfc r3, #0, #8"),
            (arm(0xe6cf_1071), "uxtb16 r1, r1, ror #0"),
            (arm(0xe682_1471), "sxtab16 r1, r2, r1, ror #8"),
            (thumb(0xfa3f_f181), "uxtb16 r1, r1, ror #0"),
            (thumb(0xfa22_f1b1), "sxtab16 r1, r2, r1, ror #24"),
            (arm(0xe681_0810), "pkhbt r0, r1, r0, lsl #16"),
            (arm(0xe681_0052), "pkhtb r0, r1, r2, asr #32"),
            (thumb(0xeac1_4002), "pkhbt r0, r1, r2, lsl #16"),
            (thumb(0xeac4_0325), "pkhtb r3, r4, r5, asr #32"),
        ] {
            assert_eq!(
                decoded
                    .map(|instruction| instruction.to_string())
                    .as_deref(),
                Some(text)
            );
        }
        // SBFX and a field ending below its start are no inserts.
        assert!(
            thumb(0xf341_200f).is_none_or(|instruction| !instruction.to_string().starts_with("bf"))
        );
        assert!(arm(0xe7c7_0411).is_none());
        assert!(thumb(0xf361_2007).is_none());
        assert!(
            thumb(0xead1_4002)
                .is_none_or(|instruction| !instruction.to_string().starts_with("pkh"))
        );
    }
}
