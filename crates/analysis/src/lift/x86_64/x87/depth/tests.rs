use super::{Decoded, Depths, Instruction};
use iced_x86::{Decoder, DecoderOptions};
use rustc_hash::FxHashSet;

/// The depth before each instruction of `code`, 32-bit code.
fn depths(code: &[u8]) -> Vec<Option<u8>> {
    found(code, |found, address| found.before(address))
}

fn found<T: Default>(code: &[u8], of: impl Fn(&Depths, u64) -> T) -> Vec<T> {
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
    let found = Depths::find(&decoded, &FxHashSet::default(), &target, &|_| true);
    decoded
        .iter()
        .map(|decoded| {
            found
                .as_ref()
                .map(|found| of(found, decoded.pc))
                .unwrap_or_default()
        })
        .collect()
}

#[test]
fn pushes_and_pops_are_counted() {
    // fld1; fldz; faddp st(1), st; fstp st(0); ret
    let code = [0xd9, 0xe8, 0xd9, 0xee, 0xde, 0xc1, 0xdd, 0xd8, 0xc3];
    assert_eq!(depths(&code), [0, 1, 2, 1, 0].map(Some));
}

#[test]
fn a_call_returned_what_the_code_takes_off_the_stack() {
    // call 0x1100; fstp qword [esp]; call 0x1100; ret
    let code = [
        0xe8, 0xfb, 0, 0, 0, 0xdd, 0x1c, 0x24, 0xe8, 0xf3, 0, 0, 0, 0xc3,
    ];
    assert_eq!(depths(&code), [0, 1, 0, 0].map(Some));
    // call 0x1100; fstp st(0); fstp st(0); ret: both parts of a complex number.
    let code = [0xe8, 0xfb, 0, 0, 0, 0xdd, 0xd8, 0xdd, 0xd8, 0xc3];
    assert_eq!(depths(&code), [0, 2, 1, 0].map(Some));
}

#[test]
fn a_call_returned_what_the_other_way_to_a_place_leaves() {
    // test eax, eax; je +4; fldz; jmp +5; call 0x1100; fstp st(0); ret
    let code = [
        0x85, 0xc0, 0x74, 0x04, 0xd9, 0xee, 0xeb, 0x05, 0xe8, 0xf3, 0, 0, 0, 0xdd, 0xd8, 0xc3,
    ];
    assert_eq!(depths(&code), [0, 0, 0, 1, 0, 1, 0].map(Some));
}

#[test]
fn a_depth_the_code_does_not_settle_is_unknown() {
    // fstp st(0); ret: a value the function was entered with.
    assert_eq!(depths(&[0xdd, 0xd8, 0xc3]), [None, None]);
    // test eax, eax; je +2; fldz; ret: one value on one way only.
    assert_eq!(
        depths(&[0x85, 0xc0, 0x74, 0x02, 0xd9, 0xee, 0xc3]),
        [Some(0), Some(0), Some(0), None]
    );
    // fldz; jmp -4: the loop fills the stack.
    assert_eq!(depths(&[0xd9, 0xee, 0xeb, 0xfc]), [None, None]);
    // fld1; fincstp; ret
    assert_eq!(
        depths(&[0xd9, 0xe8, 0xd9, 0xf7, 0xc3]),
        [Some(0), Some(1), None]
    );
    // fldz; call 0x1100; ret: the callee is entered with a value.
    assert_eq!(
        depths(&[0xd9, 0xee, 0xe8, 0xf9, 0, 0, 0, 0xc3]),
        [Some(0), Some(1), None]
    );
}

#[test]
fn multimedia_registers_start_the_stack_at_the_first() {
    let at_first = |code: &[u8]| found(code, Depths::at_first);
    // cvtps2pi mm0, xmm1; dec ecx; jne -6; fstp st(0); cvtps2pi mm0, xmm1; emms; ret
    let code = [
        0x0f, 0x2d, 0xc1, 0x49, 0x75, 0xfa, 0xdd, 0xd8, 0x0f, 0x2d, 0xc1, 0x0f, 0x77, 0xc3,
    ];
    assert_eq!(
        at_first(&code),
        [true, true, true, true, false, false, true]
    );
    // fldz; cvtps2pi mm0, xmm1; ret
    assert_eq!(
        at_first(&[0xd9, 0xee, 0x0f, 0x2d, 0xc1, 0xc3]),
        [true, false, false]
    );
}
