use super::{Frame, FrameKind};
use crate::loader::discover::read_word;
use crate::loader::{Image, seh};
use vlk_base::target::Isa;

pub(super) fn frames(image: &Image) -> Vec<Frame> {
    match image.isa {
        Isa::X86_64 => {}
        Isa::Arm32 => return arm_frames(image, 2),
        Isa::AArch64 => return arm_frames(image, 4),
        _ => return Vec::new(),
    }
    let Some((base, entries)) = seh::exception_directory(image) else {
        return Vec::new();
    };
    let mut frames = Vec::new();
    for [start, end, record] in seh::entries(entries) {
        let size = u64::from(end.saturating_sub(start));
        let (Some(start), Some(unwind)) = (
            base.checked_add(u64::from(start)),
            base.checked_add(u64::from(record)),
        ) else {
            continue;
        };
        if size == 0 || record & 3 != 0 || !in_code(image, start, size) {
            continue;
        }
        let Some(info) = seh::UnwindInfo::at(image, unwind) else {
            continue;
        };
        if u64::from(info.prologue) > size {
            continue;
        }
        frames.push(Frame {
            start,
            size,
            kind: if info.chained() {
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

fn in_code(image: &Image, start: u64, size: u64) -> bool {
    image
        .section_at(start)
        .is_some_and(|section| section.executable && start - section.vaddr + size <= section.size)
}

/// The functions of a 32-bit or 64-bit ARM image, whose exception directory gives each
/// one's start and either packed unwind data or the address of its unwind record, both
/// with the function's length in units of `unit` bytes. Packed data with the second
/// flag, or a 32-bit ARM record with its fragment bit, describes code split off a
/// function. A 32-bit ARM start has the Thumb bit set.
fn arm_frames(image: &Image, unit: u64) -> Vec<Frame> {
    let Some((base, entries)) = seh::exception_directory(image) else {
        return Vec::new();
    };
    let mut frames = Vec::new();
    for entry in entries.as_chunks::<8>().0 {
        let [start, unwind] =
            [0, 4].map(|at| read_word(entry, at).expect("each field lies in its entry"));
        let Some(start) = base.checked_add(u64::from(start & !1)) else {
            continue;
        };
        let (length, fragment) = match unwind & 3 {
            0 => {
                let Some(header) = base
                    .checked_add(u64::from(unwind))
                    .and_then(|address| read_word(image.read_vaddr(address, 4)?, 0))
                else {
                    continue;
                };
                (header & 0x3_ffff, unit == 2 && header >> 22 & 1 != 0)
            }
            flag @ (1 | 2) => (unwind >> 2 & 0x7ff, flag == 2),
            _ => continue,
        };
        let size = u64::from(length) * unit;
        if size == 0 || !in_code(image, start, size) {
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
