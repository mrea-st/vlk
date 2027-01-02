use super::DecodeError;

/// Takes the position of each branch out of its target again. `little` is the byte order of
/// the instructions.
pub(super) fn decode(
    bytes: &mut [u8],
    filter: u8,
    target: u8,
    little: bool,
) -> Result<(), DecodeError> {
    // The packer leaves the last word of ARM code alone.
    let most = bytes.len().saturating_sub(1);
    match filter {
        0 => Ok(()),
        0x11..=0x16 => {
            all_calls(bytes, filter);
            Ok(())
        }
        0x24..=0x26 | 0x46 | 0x49 => calls(bytes, target, filter),
        0x50 => {
            words(&mut bytes[..most], 1, little, |word| {
                (word >> 24 == 0xeb).then_some(0x00ff_ffff)
            });
            Ok(())
        }
        0x52 => {
            words(&mut bytes[..most], 1, little, |word| {
                (word & 0x7c00_0000 == 0x1400_0000).then_some(0x03ff_ffff)
            });
            Ok(())
        }
        0xd0 => {
            words(bytes, 4, little, |word| {
                (word >> 26 == 18).then_some(0x03ff_fffc)
            });
            Ok(())
        }
        _ => Err(DecodeError::Unsupported(format!(
            "branch filter 0x{filter:02x}"
        ))),
    }
}

/// Restores the field that `field` gives for a branch, which counts `step` for each word.
fn words(bytes: &mut [u8], step: u32, little: bool, field: impl Fn(u32) -> Option<u32>) {
    let (words, _) = bytes.as_chunks_mut::<4>();
    for (index, word) in words.iter_mut().enumerate() {
        // Both orders change an instruction the same way, so this also puts it back.
        let ordered = |word: u32| if little { word } else { word.swap_bytes() };
        let instruction = ordered(u32::from_le_bytes(*word));
        if let Some(field) = field(instruction) {
            let position = (index as u32).wrapping_mul(step);
            let relative = instruction.wrapping_sub(position) & field;
            *word = ordered(instruction & !field | relative).to_le_bytes();
        }
    }
}

/// Whether a filter changed the x86 instruction `code`, which is a call or a jump.
fn covers(filter: u8, code: u8) -> bool {
    match (filter, code) {
        (0x11 | 0x14 | 0x24, 0xe9) | (0x12 | 0x15 | 0x25, 0xe8) => false,
        _ => code & 0xfe == 0xe8,
    }
}

/// Restores x86 calls and jumps whatever their targets are.
fn all_calls(bytes: &mut [u8], filter: u8) {
    let mut offset = 0;
    while offset + 5 <= bytes.len() {
        if !covers(filter, bytes[offset]) {
            offset += 1;
            continue;
        }
        let (_, rest) = bytes.split_at_mut(offset + 1);
        let field = rest
            .first_chunk_mut::<4>()
            .expect("four-byte branch address");
        let address = match filter {
            0x11..=0x13 => u32::from_le_bytes(*field),
            _ => u32::from_be_bytes(*field),
        };
        *field = address.wrapping_sub((offset + 1) as u32).to_le_bytes();
        offset += 5;
    }
}

/// Restores the x86 calls and jumps whose field starts with `target`.
fn calls(bytes: &mut [u8], target: u8, filter: u8) -> Result<(), DecodeError> {
    if bytes.len() > 1 << 24 {
        return Err(DecodeError::Unsupported(
            "x86 branch filter span exceeds 24 bits".to_owned(),
        ));
    }
    let (mut offset, mut restored) = (0, 0);
    while offset + 5 < bytes.len() {
        let code = bytes[offset];
        let branch = covers(filter, code)
            || filter == 0x49
                && code & 0xf0 == 0x80
                && offset > restored
                && bytes[offset - 1] == 0x0f;
        if branch && bytes[offset + 1] == target {
            let address = u32::from_be_bytes(
                bytes[offset + 1..offset + 5]
                    .try_into()
                    .expect("four-byte branch address"),
            ) & 0x00ffffff;
            let relative = address.wrapping_sub((offset + 1) as u32);
            bytes[offset + 1..offset + 5].copy_from_slice(&relative.to_le_bytes());
            offset += 5;
            restored = offset;
        } else {
            offset += 1;
        }
    }
    Ok(())
}

#[cfg(kani)]
mod proofs {
    fn decode_length<const N: usize>(filter: u8) {
        let mut bytes: [u8; N] = kani::any();
        let original = bytes;
        assert!(super::decode(&mut bytes, filter, kani::any(), true).is_ok());
        // x86 needs one call and its four address bytes, and most filters one byte after them;
        // the word filters leave the first word alone, since its distance is zero.
        let shortest = if matches!(filter, 0x50 | 0x52) { 9 } else { 6 };
        if N >= shortest {
            kani::cover!(bytes != original, "a branch is rewritten");
        }
    }

    // Every length up to twelve bytes, including those shorter than one rewritten branch.
    fn decode_every_length(filter: u8) {
        decode_length::<0>(filter);
        decode_length::<1>(filter);
        decode_length::<2>(filter);
        decode_length::<3>(filter);
        decode_length::<4>(filter);
        decode_length::<5>(filter);
        decode_length::<6>(filter);
        decode_length::<7>(filter);
        decode_length::<8>(filter);
        decode_length::<9>(filter);
        decode_length::<10>(filter);
        decode_length::<11>(filter);
        decode_length::<12>(filter);
    }

    /// The packer's direction, written from the instruction formats rather than from
    /// `decode`: the branch field of word `index` gains `index`. The last byte of the
    /// buffer never starts a filtered word.
    fn encode_words(bytes: &mut [u8], arm: bool) {
        let words = bytes.len().saturating_sub(1) / 4;
        for index in 0..words {
            let at = index * 4;
            let word = u32::from_le_bytes([bytes[at], bytes[at + 1], bytes[at + 2], bytes[at + 3]]);
            let encoded = if arm {
                if bytes[at + 3] != 0xeb {
                    continue;
                }
                (word & 0xff00_0000) | (word.wrapping_add(index as u32) & 0x00ff_ffff)
            } else {
                if word & 0x7c00_0000 != 0x1400_0000 {
                    continue;
                }
                (word & 0xfc00_0000) | (word.wrapping_add(index as u32) & 0x03ff_ffff)
            };
            bytes[at..at + 4].copy_from_slice(&encoded.to_le_bytes());
        }
    }

    /// Decoding undoes the packer's transform on every input of length `N`,
    /// and some input has a rewritten branch after the first word.
    fn round_trip<const N: usize>(filter: u8) {
        let original: [u8; N] = kani::any();
        let mut bytes = original;
        encode_words(&mut bytes, filter == 0x50);
        let encoded = bytes;
        assert!(super::decode(&mut bytes, filter, 0, true).is_ok());
        assert_eq!(bytes, original);
        if N >= 9 {
            kani::cover!(
                encoded != original,
                "a later word's branch field is encoded"
            );
        }
    }

    fn round_trip_every_length(filter: u8) {
        round_trip::<0>(filter);
        round_trip::<4>(filter);
        round_trip::<5>(filter);
        round_trip::<8>(filter);
        round_trip::<9>(filter);
        round_trip::<12>(filter);
        round_trip::<13>(filter);
    }

    #[kani::proof]
    #[kani::unwind(14)]
    fn x86_branch_filters() {
        for filter in [
            0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x24, 0x25, 0x26, 0x46, 0x49,
        ] {
            decode_every_length(filter);
        }
    }

    #[kani::proof]
    #[kani::unwind(14)]
    fn arm_branch_filter() {
        decode_every_length(0x50);
        round_trip_every_length(0x50);
    }

    #[kani::proof]
    #[kani::unwind(14)]
    fn aarch64_branch_filter() {
        decode_every_length(0x52);
        round_trip_every_length(0x52);
    }
}
