use super::decode;

/// Encodings from an assembler, A32 and T32, with the text they decode to.
const ENCODINGS: [(u32, Option<u32>, &str); 52] = [
    (0xe612_1f13, Some(0xfa92_f103), "sadd16 r1, r2, r3"),
    (0xe612_1f33, Some(0xfaa2_f103), "sasx r1, r2, r3"),
    (0xe612_1f53, Some(0xfae2_f103), "ssax r1, r2, r3"),
    (0xe612_1f73, Some(0xfad2_f103), "ssub16 r1, r2, r3"),
    (0xe612_1f93, Some(0xfa82_f103), "sadd8 r1, r2, r3"),
    (0xe612_1ff3, Some(0xfac2_f103), "ssub8 r1, r2, r3"),
    (0xe622_1f13, Some(0xfa92_f113), "qadd16 r1, r2, r3"),
    (0xe632_1f93, Some(0xfa82_f123), "shadd8 r1, r2, r3"),
    (0xe652_1f13, Some(0xfa92_f143), "uadd16 r1, r2, r3"),
    (0xe662_1f93, Some(0xfa82_f153), "uqadd8 r1, r2, r3"),
    (0xe672_1ff3, Some(0xfac2_f163), "uhsub8 r1, r2, r3"),
    (0xe682_1fb3, Some(0xfaa2_f183), "sel r1, r2, r3"),
    (0xe6af_1012, Some(0xf302_010f), "ssat r1, #16, r2, lsl #0"),
    (0xe6a0_1192, Some(0xf302_01c0), "ssat r1, #1, r2, lsl #3"),
    (0xe6bf_1052, None, "ssat r1, #32, r2, asr #32"),
    (0xe6ef_1252, Some(0xf3a2_110f), "usat r1, #15, r2, asr #4"),
    (0xe6e0_1012, Some(0xf382_0100), "usat r1, #0, r2, lsl #0"),
    (0xe6a7_1f32, Some(0xf322_0107), "ssat16 r1, #8, r2"),
    (0xe6e7_1f32, Some(0xf3a2_0107), "usat16 r1, #7, r2"),
    (0xe103_1052, Some(0xfa83_f182), "qadd r1, r2, r3"),
    (0xe123_1052, Some(0xfa83_f1a2), "qsub r1, r2, r3"),
    (0xe143_1052, Some(0xfa83_f192), "qdadd r1, r2, r3"),
    (0xe163_1052, Some(0xfa83_f1b2), "qdsub r1, r2, r3"),
    (0xe101_4382, Some(0xfb12_4103), "smlabb r1, r2, r3, r4"),
    (0xe101_43a2, Some(0xfb12_4123), "smlatb r1, r2, r3, r4"),
    (0xe101_43c2, Some(0xfb12_4113), "smlabt r1, r2, r3, r4"),
    (0xe161_03c2, Some(0xfb12_f113), "smulbt r1, r2, r3"),
    (0xe121_4382, Some(0xfb32_4103), "smlawb r1, r2, r3, r4"),
    (0xe121_43c2, Some(0xfb32_4113), "smlawt r1, r2, r3, r4"),
    (0xe121_03a2, Some(0xfb32_f103), "smulwb r1, r2, r3"),
    (0xe121_03e2, Some(0xfb32_f113), "smulwt r1, r2, r3"),
    (0xe144_1382, Some(0xfbc2_1483), "smlalbb r1, r4, r2, r3"),
    (0xe144_13a2, Some(0xfbc2_14a3), "smlaltb r1, r4, r2, r3"),
    (0xe701_4312, Some(0xfb22_4103), "smlad r1, r2, r3, r4"),
    (0xe701_4332, Some(0xfb22_4113), "smladx r1, r2, r3, r4"),
    (0xe701_4352, Some(0xfb42_4103), "smlsd r1, r2, r3, r4"),
    (0xe701_4372, Some(0xfb42_4113), "smlsdx r1, r2, r3, r4"),
    (0xe701_f312, Some(0xfb22_f103), "smuad r1, r2, r3"),
    (0xe701_f332, Some(0xfb22_f113), "smuadx r1, r2, r3"),
    (0xe701_f352, Some(0xfb42_f103), "smusd r1, r2, r3"),
    (0xe701_f372, Some(0xfb42_f113), "smusdx r1, r2, r3"),
    (0xe744_1312, Some(0xfbc2_14c3), "smlald r1, r4, r2, r3"),
    (0xe744_1332, Some(0xfbc2_14d3), "smlaldx r1, r4, r2, r3"),
    (0xe744_1352, Some(0xfbd2_14c3), "smlsld r1, r4, r2, r3"),
    (0xe744_1372, Some(0xfbd2_14d3), "smlsldx r1, r4, r2, r3"),
    (0xe781_f312, Some(0xfb72_f103), "usad8 r1, r2, r3"),
    (0xe781_4312, Some(0xfb72_4103), "usada8 r1, r2, r3, r4"),
    (0xe10f_1000, Some(0xf3ef_8100), "mrs r1, apsr"),
    (0xe128_f002, Some(0xf382_8800), "msr APSR_nzcvq, r2"),
    (0xe124_f002, Some(0xf382_8400), "msr APSR_g, r2"),
    (0xe12c_f002, Some(0xf382_8c00), "msr APSR_nzcvqg, r2"),
    (0xe328_f20f, None, "msr APSR_nzcvq, #0xf0000000"),
];

#[test]
fn assembler_encodings_decode_to_their_text() {
    for (arm, thumb, text) in ENCODINGS {
        let decoded = |word, thumb| decode(word, thumb).map(|instruction| instruction.to_string());
        assert_eq!(decoded(arm, false).as_deref(), Some(text), "{arm:#010x}");
        if let Some(thumb) = thumb {
            assert_eq!(decoded(thumb, true).as_deref(), Some(text), "{thumb:#010x}");
        }
    }
}

#[test]
fn reserved_and_unpredictable_encodings_are_refused() {
    for (word, thumb) in [
        // A parallel addition with the reserved prefix, and op 101.
        (0xe602_1f13, false),
        (0xe612_1fb3, false),
        // One with bits 11 to 8 not all ones, which the manual requires.
        (0xe612_1e13, false),
        // The program counter as a destination or a source.
        (0xe612_ff13, false),
        (0xe6af_f012, false),
        (0xe10f_1052, false),
        // A multiply without an addend that names one.
        (0xe161_13c2, false),
        (0xe121_13a2, false),
        // The same register for both halves of a long result.
        (0xe141_1382, false),
        (0xe741_1312, false),
        // MSR writing neither the flags nor GE, and MRS of the SPSR.
        (0xe120_f002, false),
        (0xe14f_1000, false),
        // T32 prefix 11, the stack pointer, and SSAT16 with bits 5 and 4 set.
        (0xfa92_f133, true),
        (0xfa9d_f103, true),
        (0xf322_0137, true),
        // The unconditional space.
        (0xf612_1f13, false),
    ] {
        assert!(decode(word, thumb).is_none(), "{word:#010x}");
    }
}
