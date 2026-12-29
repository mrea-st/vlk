use crate::testing::program;

#[test]
fn an_argument_is_needed_whole_where_a_function_it_reaches_reads_its_upper_half() {
    let functions: [(&[u32], bool); 11] = [
        // lsr x8, x0, #40; str x8, [x1]; ret
        (&[0xd368_fc08, 0xf900_0028, 0xd65f_03c0], true),
        // str w0, [x1]; ret
        (&[0xb900_0020, 0xd65f_03c0], false),
        // b 0
        (&[0x17ff_fffb], true),
        // b 0xc
        (&[0x17ff_fffd], false),
        // br x3
        (&[0xd61f_0060], false),
        // cbz w2, 0x28; b 0x2c; 0x28: b 0
        (&[0x3400_0042, 0x1400_0002, 0x17ff_fff6], true),
        // b 0x20
        (&[0x17ff_fffd], true),
        // cbz w2, 0x38; b 0x3c; 0x38: b 0xc
        (&[0x3400_0042, 0x1400_0002, 0x17ff_fff5], false),
        // b 0x30
        (&[0x17ff_fffd], false),
        // str x0, [sp, #-16]!; mov x0, sp; blr x3; add sp, sp, #16; ret
        (
            &[
                0xf81f_0fe0,
                0x9100_03e0,
                0xd63f_0060,
                0x9100_43ff,
                0xd65f_03c0,
            ],
            false,
        ),
        // str x0, [sp, #-16]!; ldr x8, [sp], #16; lsr x8, x8, #40; str x8, [x1]; ret
        (
            &[
                0xf81f_0fe0,
                0xf841_07e8,
                0xd368_fd08,
                0xf900_0028,
                0xd65f_03c0,
            ],
            true,
        ),
    ];
    let code = functions.map(|(words, _)| words);
    let mut expected = Vec::new();
    let mut addr = 0;
    for (words, needed) in functions {
        expected.push((addr, needed));
        addr += 4 * words.len() as u64;
    }
    for _ in 0..2 {
        let together = program(&code);
        for &(addr, needed) in &expected {
            assert_eq!(super::reads(&together, addr, 0), needed, "{addr:#x}");
            assert_eq!(super::reads(&program(&code), addr, 0), needed, "{addr:#x}");
        }
        expected.reverse();
    }
}
