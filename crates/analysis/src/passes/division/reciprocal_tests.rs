//! Quotients by constants of either sign as compilers write them for each
//! processor, recovered from the machine code.

use crate::analysis::analyze;
use vlk_base::target::Isa;
use vlk_loader::loader::{Function, Image};

fn analyzed(isa: Isa, code: Vec<u8>) -> String {
    let function = Function {
        addr: 0,
        size: Some(code.len() as u64),
        size_estimated: false,
        name: None,
        aliases: Vec::new(),
        library: None,
        sources: Vec::new(),
    };
    let program = vlk_program::program::Program::new(Image::from_code(isa, 0, code));
    analyze(&program, &function, None)
        .expect("the code lifts")
        .ir
        .render()
}

fn words(words: &[u32]) -> Vec<u8> {
    words.iter().flat_map(|word| word.to_le_bytes()).collect()
}

#[test]
fn a_quotient_of_a_32_bit_dividend_summed_at_64_bits_is_a_division() {
    // smull x8, w0, w8; asr x9, x8, #34; add x0, x9, x8, lsr #63; ret
    let tail = [0x9b28_7c08, 0x9362_fd09, 0x8b48_fd20, 0xd65f_03c0];
    for (name, constant, divisor) in [
        ("x / -10", vec![0x3201_e7e8], "#0xfffffff6"),
        ("x / 10", vec![0x528c_cce8, 0x72ac_ccc8], "#0xa"),
    ] {
        let mut code = constant;
        code.extend(tail);
        let ir = analyzed(Isa::AArch64, words(&code));
        assert!(ir.contains(&format!("/ {divisor}")), "{name}: {ir}");
        assert!(!ir.contains('*'), "{name}: {ir}");
    }
}

#[test]
fn a_quotient_computed_in_the_return_is_a_division() {
    // movw r1, #m; movt r1, #m; smmul r0, r0, r1; asr r1, r0, #2;
    // add r0, r1, r0, lsr #31; bx lr
    let ir = analyzed(
        Isa::Arm32,
        words(&[
            0xe309_1999,
            0xe349_1999,
            0xe750_f110,
            0xe1a0_1140,
            0xe081_0fa0,
            0xe12f_ff1e,
        ]),
    );
    assert!(ir.contains("/ #0xfffffff6"), "{ir}");
    // The same less the dividend: smmul r1, r0, r1; sub r0, r1, r0;
    // asr r1, r0, #1; add r0, r1, r0, lsr #31.
    let ir = analyzed(
        Isa::Arm32,
        words(&[
            0xe305_1555,
            0xe345_1555,
            0xe751_f110,
            0xe041_0000,
            0xe1a0_10c0,
            0xe081_0fa0,
            0xe12f_ff1e,
        ]),
    );
    assert!(ir.contains("/ #0xfffffffd"), "{ir}");
}

#[test]
fn a_quotient_of_a_dividend_read_from_the_stack_is_a_division() {
    let negative = vec![
        0xb8, 0x99, 0x99, 0x99, 0x99, // mov eax, 0x99999999
        0xf7, 0x6c, 0x24, 0x04, // imul dword [esp + 4]
        0x89, 0xd0, // mov eax, edx
        0xc1, 0xe8, 0x1f, // shr eax, 31
        0xc1, 0xfa, 0x02, // sar edx, 2
        0x01, 0xd0, // add eax, edx
        0xc3, // ret
    ];
    let ir = analyzed(Isa::I386, negative);
    assert!(ir.contains("/ #0xfffffff6"), "{ir}");
    let positive = vec![
        0x8b, 0x4c, 0x24, 0x04, // mov ecx, [esp + 4]
        0xba, 0x93, 0x24, 0x49, 0x92, // mov edx, 0x92492493
        0x89, 0xc8, // mov eax, ecx
        0xf7, 0xea, // imul edx
        0x01, 0xd1, // add ecx, edx
        0x89, 0xc8, // mov eax, ecx
        0xc1, 0xe8, 0x1f, // shr eax, 31
        0xc1, 0xf9, 0x02, // sar ecx, 2
        0x01, 0xc1, // add ecx, eax
        0x89, 0xc8, // mov eax, ecx
        0xc3, // ret
    ];
    let ir = analyzed(Isa::I386, positive);
    assert!(ir.contains("/ #0x7"), "{ir}");
}
