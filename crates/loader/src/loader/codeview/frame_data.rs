//! The frame data of 32-bit x86 code: how a debugger finds the caller's frame from each
//! place in a function that has no frame register.

use rustc_hash::FxHashMap;

use crate::loader::image_reads::field;

/// The frame from an address on.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct FrameData {
    pub start: u64,
    pub places: Places,
}

/// Where the registers point, counted from the stack pointer on entry.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub(super) struct Places {
    /// The virtual frame, `$T0`, from which the places of variables can be counted.
    pub frame: Option<i64>,
    pub esp: Option<i64>,
    pub ebp: Option<i64>,
}

/// Reads `entries`, whose addresses are relative to `base`. The programs that compute the
/// caller's registers are in `strings`.
pub(super) fn read(entries: &[u8], base: u64, strings: &[u8]) -> Vec<FrameData> {
    let read = |entry: &[u8; 32]| {
        let word = |at, width| field(entry, at, width, true);
        let program = usize::try_from(word(20, 4)?).ok()?;
        let taken = i64::try_from(word(8, 4)? + word(26, 2)?).ok()?;
        Some(FrameData {
            start: base.checked_add(word(0, 4)?)?,
            places: strings
                .get(program..)
                .and_then(|program| places(program, taken))
                .unwrap_or_default(),
        })
    };
    entries.as_chunks().0.iter().filter_map(read).collect()
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Origin {
    Zero,
    Ebp,
    /// `.raSearch`, the place above what is pushed and reserved.
    Search,
}

/// `add` bytes from `origin`, or what memory holds there.
#[derive(Clone, Copy)]
struct Value {
    origin: Origin,
    add: i64,
    read: bool,
}

/// Runs `program`, in postfix notation, as far as it finds the return address, which the
/// stack pointer on entry points at. `taken` bytes are pushed and reserved.
fn places(program: &[u8], taken: i64) -> Option<Places> {
    const LONGEST: usize = 512;
    let program = &program[..program.len().min(LONGEST)];
    let end = program.iter().position(|byte| *byte == 0)?;
    let value = |origin, add| {
        Some(Value {
            origin,
            add,
            read: false,
        })
    };
    let mut variables = FxHashMap::from_iter([
        ("$ebp", value(Origin::Ebp, 0)),
        (".raSearch", value(Origin::Search, 0)),
    ]);
    let mut stack: Vec<(&str, Option<Value>)> = Vec::new();
    for word in std::str::from_utf8(&program[..end])
        .ok()?
        .split_ascii_whitespace()
    {
        let result = match word {
            "=" => {
                let ((_, value), (name, _)) = (stack.pop()?, stack.pop()?);
                variables.insert(name, value);
                continue;
            }
            "^" => stack
                .pop()?
                .1
                .filter(|value| !value.read)
                .map(|value| Value {
                    read: true,
                    ..value
                }),
            "+" | "-" | "*" | "/" | "%" | "@" => {
                let ((_, right), (_, left)) = (stack.pop()?, stack.pop()?);
                left.zip(right).and_then(|(left, right)| {
                    if left.read || right.read || right.origin != Origin::Zero {
                        return None;
                    }
                    let add = match word {
                        "+" => left.add.checked_add(right.add)?,
                        "-" => left.add.checked_sub(right.add)?,
                        _ => return None,
                    };
                    Some(Value { add, ..left })
                })
            }
            _ => match word.parse() {
                Ok(number) => value(Origin::Zero, number),
                Err(_) => variables.get(word).copied().flatten(),
            },
        };
        stack.push((word, result));
    }
    let entry = variables.get("$eip").copied().flatten()?;
    if !entry.read {
        return None;
    }
    let below = |bytes: i64| entry.add.checked_add(bytes)?.checked_neg();
    let frame = variables.get("$T0").copied().flatten();
    Some(Places {
        frame: frame
            .filter(|frame| !frame.read && frame.origin == entry.origin)
            .and_then(|frame| frame.add.checked_sub(entry.add)),
        esp: (entry.origin == Origin::Search)
            .then(|| below(taken))
            .flatten(),
        ebp: (entry.origin == Origin::Ebp).then(|| below(0)).flatten(),
    })
}

/// The frame in the body of the function whose code is in `code`: the last that begins in
/// it, as each step of the prologue may have its own. `frames` are in order.
pub(super) fn of_body(frames: &[FrameData], code: std::ops::Range<u64>) -> Option<FrameData> {
    let next = frames.partition_point(|frame| frame.start < code.end);
    let last = frames[..next].last()?;
    (last.start >= code.start).then_some(*last)
}

#[cfg(test)]
mod tests {
    use super::{FrameData, Places, of_body, read};

    fn entry(start: u32, locals: u32, program: u32, saved: u16) -> Vec<u8> {
        let mut entry = [start, 0, locals, 0, 0, program]
            .map(u32::to_le_bytes)
            .concat();
        entry.extend([0, 0]);
        entry.extend(saved.to_le_bytes());
        entry.extend([0; 4]);
        entry
    }

    #[test]
    fn the_program_tells_where_the_registers_point() {
        let programs = [
            "$T0 .raSearch = $eip $T0 ^ = $esp $T0 4 + = ",
            "$T0 $ebp 4 + = $eip $T0 ^ = $ebp $T0 4 - ^ = ",
            "$T0 $ebp = $eip $T0 4 + ^ = $ebp $T0 ^ = $esp $T0 8 + = ",
            "$T1 $ebp 4 + = $T0 $T1 4 - 32 @ = $eip $T1 ^ = $ebp $T1 4 - ^ = ",
            "$T0 + = ",
        ];
        let mut strings = Vec::new();
        let [by_esp, above_ebp, at_ebp, aligned, broken] = programs.map(|program| {
            let at = strings.len() as u32;
            strings.extend(program.bytes().chain([0]));
            at
        });
        let entries = [
            entry(0x10, 0, by_esp, 0),
            entry(0x12, 16, by_esp, 8),
            entry(0x40, 0, above_ebp, 4),
            entry(0x50, 4, at_ebp, 4),
            entry(0x60, 0, aligned, 0),
            entry(0x70, 0, broken, 0),
            entry(0x80, 0, 900, 0),
        ];
        let frames = read(&entries.concat(), 0x1000, &strings);
        let frame = |start, frame, esp, ebp| FrameData {
            start,
            places: Places { frame, esp, ebp },
        };
        let expected = [
            frame(0x1010, Some(0), Some(0), None),
            frame(0x1012, Some(0), Some(-24), None),
            frame(0x1040, Some(0), None, Some(-4)),
            frame(0x1050, Some(-4), None, Some(-4)),
            frame(0x1060, None, None, Some(-4)),
            frame(0x1070, None, None, None),
            frame(0x1080, None, None, None),
        ];
        assert_eq!(frames, expected);
        assert_eq!(of_body(&frames, 0x1010..0x1030), Some(expected[1]));
        assert_eq!(of_body(&frames, 0x1020..0x1030), None);
        assert_eq!(of_body(&frames, 0x1000..0x1010), None);
    }
}
