use super::{Frame, FrameKind};
use crate::loader::Image;
use vlk_base::target::Isa;

pub(super) fn frames(image: &Image) -> Vec<Frame> {
    match image.isa {
        Isa::X86_64 => {}
        Isa::Arm32 => return arm_frames(image, 2),
        Isa::AArch64 => return arm_frames(image, 4),
        _ => return Vec::new(),
    }
    let Some((base, entries)) = crate::loader::seh::exception_directory(image) else {
        return Vec::new();
    };
    let mut frames = Vec::new();
    for entry in entries.as_chunks::<12>().0 {
        let rva = |offset| {
            u64::from(u32::from_le_bytes(
                entry[offset..offset + 4]
                    .try_into()
                    .expect("each field is a four-byte slice of a twelve-byte entry"),
            ))
        };
        let (Some(start), Some(end), Some(unwind)) = (
            base.checked_add(rva(0)),
            base.checked_add(rva(4)),
            base.checked_add(rva(8)),
        ) else {
            continue;
        };
        if end <= start || rva(8) & 3 != 0 {
            continue;
        }
        let Some(section) = image.section_at(start) else {
            continue;
        };
        if !section.executable || end > section.vaddr.saturating_add(section.size) {
            continue;
        }
        let Some(header) = image.read_vaddr(unwind, 4) else {
            continue;
        };
        // Chained unwind records describe additional ranges of an existing function.
        if !matches!(header[0] & 7, 1 | 2)
            || header[0] >> 3 & !3 != 0
            || u64::from(header[1]) > end - start
        {
            continue;
        }
        let codes_size = 4 + u64::from(header[2]) * 2;
        let Some(section) = image.section_at(unwind) else {
            continue;
        };
        if unwind
            .checked_add(codes_size)
            .is_none_or(|end| end > section.vaddr.saturating_add(section.size))
            || image.read_vaddr(unwind, codes_size).is_none()
        {
            continue;
        }
        frames.push(Frame {
            start,
            size: end - start,
            kind: FrameKind::Entry,
        });
    }
    frames.sort_by_key(|frame| frame.start);
    frames.dedup_by_key(|frame| frame.start);
    frames
}

/// The functions of a 32-bit or 64-bit ARM image, whose exception directory gives each
/// one's start and either packed unwind data or the address of its unwind record, both
/// with the function's length in units of `unit` bytes. Packed data with the second
/// flag, or a 32-bit ARM record with its fragment bit, describes code split off a
/// function. A 32-bit ARM start has the Thumb bit set.
fn arm_frames(image: &Image, unit: u64) -> Vec<Frame> {
    let Some((base, entries)) = crate::loader::seh::exception_directory(image) else {
        return Vec::new();
    };
    let mut frames = Vec::new();
    for entry in entries.as_chunks::<8>().0 {
        let start = u32::from_le_bytes([entry[0], entry[1], entry[2], entry[3]]);
        let unwind = u32::from_le_bytes([entry[4], entry[5], entry[6], entry[7]]);
        let Some(start) = base.checked_add(u64::from(start & !1)) else {
            continue;
        };
        let (length, fragment) = match unwind & 3 {
            0 => {
                let Some(record) = base
                    .checked_add(u64::from(unwind))
                    .and_then(|address| image.read_vaddr(address, 4))
                else {
                    continue;
                };
                let header = u32::from_le_bytes([record[0], record[1], record[2], record[3]]);
                (header & 0x3_ffff, unit == 2 && header >> 22 & 1 != 0)
            }
            flag @ (1 | 2) => (unwind >> 2 & 0x7ff, flag == 2),
            _ => continue,
        };
        let size = u64::from(length) * unit;
        let Some(section) = image.section_at(start) else {
            continue;
        };
        if size == 0
            || !section.executable
            || start + size > section.vaddr.saturating_add(section.size)
        {
            continue;
        }
        frames.push(Frame {
            start,
            size,
            kind: if fragment {
                FrameKind::Fragment
            } else {
                FrameKind::Entry
            },
        });
    }
    frames.sort_by_key(|frame| frame.start);
    frames.dedup_by_key(|frame| frame.start);
    frames
}
