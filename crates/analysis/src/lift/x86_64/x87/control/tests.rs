use super::{Decoded, Instruction, Mode, Modes, SignificandBits};
use iced_x86::{Decoder, DecoderOptions};
use rustc_hash::FxHashSet;
use vlk_ir::ir::Rounding;

/// push ebp; mov ebp, esp; sub esp, 16; fnstcw [ebp-6]
const STORED: [u8; 9] = [0x55, 0x89, 0xe5, 0x83, 0xec, 0x10, 0xd9, 0x7d, 0xfa];
/// movzx eax, word [ebp-6]; or ah, 12; mov [ebp-8], ax
const TRUNCATING: [u8; 11] = [
    0x0f, 0xb7, 0x45, 0xfa, 0x80, 0xcc, 0x0c, 0x66, 0x89, 0x45, 0xf8,
];
/// fldcw [ebp-8]; fistp dword [ebp-12]; fldcw [ebp-6]; ret
const CONVERTED: [u8; 10] = [0xd9, 0x6d, 0xf8, 0xdb, 0x5d, 0xf4, 0xd9, 0x6d, 0xfa, 0xc3];

/// The mode before each of the last `count` instructions of 32-bit `code`.
fn modes(code: &[u8], count: usize) -> Vec<Mode> {
    let decoded: Vec<Decoded<Instruction>> =
        Decoder::with_ip(32, code, 0x1000, DecoderOptions::NONE)
            .into_iter()
            .map(|instruction| Decoded {
                pc: instruction.ip(),
                next: instruction.next_ip(),
                instruction,
            })
            .collect();
    let target = |instruction: &Instruction| match instruction.near_branch_target() {
        0 => None,
        target => Some(target),
    };
    let found = Modes::find(&decoded, &FxHashSet::default(), &target, &|_| true);
    decoded[decoded.len() - count..]
        .iter()
        .map(|decoded| found.before(decoded.pc))
        .collect()
}

fn rounds(rounding: Rounding) -> Mode {
    Mode {
        rounding: Some(rounding),
        ..Mode::ENTRY
    }
}

#[test]
fn a_conversion_rounds_toward_zero_between_two_loads_of_the_word() {
    let code = [&STORED[..], &TRUNCATING, &CONVERTED].concat();
    assert_eq!(
        modes(&code, 3),
        [
            rounds(Rounding::TowardZero),
            rounds(Rounding::TowardZero),
            Mode::ENTRY
        ]
    );
    // movzx eax, word [ebp-6]; or eax, 0xc00 or 0x400 or 0x800; mov [ebp-8], ax
    for (bits, rounding) in [
        (0x0c, Rounding::TowardZero),
        (0x04, Rounding::Down),
        (0x08, Rounding::Up),
    ] {
        let set = [
            0x0f, 0xb7, 0x45, 0xfa, 0x0d, 0, bits, 0, 0, 0x66, 0x89, 0x45, 0xf8,
        ];
        let code = [&STORED[..], &set, &CONVERTED].concat();
        assert_eq!(modes(&code, 3)[0], rounds(rounding));
    }
}

#[test]
fn a_word_that_may_have_changed_tells_nothing() {
    // mov dword [ebp-8], ecx over the copy.
    let written = [0x89, 0x4d, 0xf8];
    let code = [&STORED[..], &TRUNCATING, &written, &CONVERTED].concat();
    assert_eq!(modes(&code, 3)[0], Mode::UNKNOWN);
    // lea edx, [ebp-8]; call 0x1000: the callee has its address.
    let taken = [0x8d, 0x55, 0xf8, 0xe8, 0, 0, 0, 0];
    let code = [&STORED[..], &TRUNCATING, &taken, &CONVERTED].concat();
    assert_eq!(modes(&code, 3)[0], Mode::UNKNOWN);
    // fldcw [eax]; ret
    assert_eq!(modes(&[0xd9, 0x28, 0xc3], 1), [Mode::UNKNOWN]);
}

#[test]
fn the_precision_of_a_word_is_told_apart_from_the_one_on_entry() {
    // fninit; ret
    let reset = Mode {
        rounding: Some(Rounding::NearestEven),
        bits: Some(SignificandBits::All),
    };
    assert_eq!(modes(&[0xdb, 0xe3, 0xc3], 1), [reset]);
    // mov word [ebp-8], 0x27f: 53 bits, as one constant.
    let double = [0x66, 0xc7, 0x45, 0xf8, 0x7f, 0x02];
    let code = [&STORED[..], &double, &CONVERTED].concat();
    assert_eq!(
        modes(&code, 3)[0],
        Mode {
            rounding: Some(Rounding::NearestEven),
            bits: Some(SignificandBits::Double),
        }
    );
    // Without a load of the word the one on entry holds throughout.
    assert_eq!(modes(&[0xd9, 0xe8, 0xc3], 2), [Mode::ENTRY, Mode::ENTRY]);
}

#[test]
fn an_aligned_frame_keeps_its_own_slots() {
    // push ebp; mov ebp, esp; and esp, -8; sub esp, 8; fnstcw [esp+6];
    // movzx eax, word [esp+6]; or ah, 12; mov [esp+4], ax
    let start = [
        0x55, 0x89, 0xe5, 0x83, 0xe4, 0xf8, 0x83, 0xec, 0x08, 0xd9, 0x7c, 0x24, 0x06, 0x0f, 0xb7,
        0x44, 0x24, 0x06, 0x80, 0xcc, 0x0c, 0x66, 0x89, 0x44, 0x24, 0x04,
    ];
    // fldcw [esp+4]; fistp dword [esp]; ret
    let end = [0xd9, 0x6c, 0x24, 0x04, 0xdb, 0x1c, 0x24, 0xc3];
    let truncates = rounds(Rounding::TowardZero);
    assert_eq!(modes(&[&start[..], &end].concat(), 2)[0], truncates);
    // mov [ebp+8], ecx: above the frame.
    let above = [0x89, 0x4d, 0x08];
    assert_eq!(modes(&[&start[..], &above, &end].concat(), 2)[0], truncates);
    // mov [ebp-8], ecx: perhaps in it.
    let below = [0x89, 0x4d, 0xf8];
    assert_eq!(
        modes(&[&start[..], &below, &end].concat(), 2)[0],
        Mode::UNKNOWN
    );
}

#[test]
fn a_function_that_takes_many_addresses_is_followed_in_the_end() {
    // lea eax, [ebp - 6 - 8n] for each n, the first the slot of the word; fldcw [ebp-6];
    // ret
    let taken = (0..1 << 14).flat_map(|index: i32| {
        let [a, b, c, d] = (-6 - 8 * index).to_le_bytes();
        [0x8d, 0x85, a, b, c, d]
    });
    let code: Vec<u8> = STORED
        .into_iter()
        .chain(taken)
        .chain([0xd9, 0x6d, 0xfa, 0xc3])
        .collect();
    assert_eq!(modes(&code, 1), [Mode::UNKNOWN]);
}
