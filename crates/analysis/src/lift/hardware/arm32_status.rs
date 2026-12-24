//! Functions that read and write the floating-point status register, its
//! condition flags and its saturation flag, run on an Armv7 processor beside
//! the C printed for them: from the same arguments and status register they
//! must return the same values and leave the same rounding, flushing and
//! NaN handling.

use std::fmt::Write as _;
use std::fs;
use std::path::Path;

/// Each function's body, before a return; r0 to r3 hold the arguments.
const FUNCTIONS: &[&str] = &[
    // Saturation, then the whole register.
    "vmov d0, r0, r1\nvmov d1, r2, r3\nvqadd.s8 d0, d0, d1\nvmrs r0, fpscr",
    "vmov d0, r0, r1\nvmov d1, r2, r3\nvqsub.u16 q1, q0, q0\nvqsub.u16 d4, d0, d1\nvmov r1, s8\nvmrs r0, fpscr\nadd r0, r0, r1",
    "vmov d0, r0, r1\nvmov d1, r2, r3\nvqshl.s8 d2, d0, d1\nvqrshl.u16 d3, d1, d0\nvmrs r0, fpscr\nvmov r1, r2, d2\neor r0, r0, r1\nvmov r1, r2, d3\neor r0, r0, r2",
    "vmov d0, r0, r1\nvmov d1, r2, r3\nvqrdmulh.s16 d2, d0, d1\nvqdmulh.s32 d3, d1, d0\nvmrs r0, fpscr\nvmov r1, r2, d2\nadd r0, r0, r2",
    "vmov d0, r0, r1\nvmov d1, r2, r3\nvmov d2, r1, r0\nvmov d3, r3, r2\nvqdmlal.s16 q1, d0, d1\nvqdmlsl.s32 q1, d1, d0\nvmrs r0, fpscr\nvmov r1, r2, d3\nadd r0, r0, r1",
    "vmov d0, r0, r1\nvmov d1, r2, r3\nvqdmull.s16 q2, d0, d1\nvqmovun.s32 d6, q0\nvqmovn.u16 d7, q0\nvqmovn.s64 d8, q2\nvmrs r0, fpscr\nvmov r1, r2, d6\nadd r0, r0, r1\nvmov r1, r2, d8\nadd r0, r0, r2",
    "vmov d0, r0, r1\nvqabs.s8 d1, d0\nvqneg.s16 d2, d0\nvmrs r0, fpscr\nvmov r1, r2, d1\nadd r0, r0, r1",
    // Saturating shifts by an immediate, one to a function.
    "vmov d0, r0, r1\nvqshl.s8 d2, d0, #3\nvmrs r0, fpscr\nvmov r1, r2, d2\neor r0, r0, r1\neor r0, r0, r2",
    "vmov d0, r0, r1\nvmov d1, r2, r3\nvqshlu.s16 q1, q0, #5\nvmrs r0, fpscr\nvmov r1, r2, d2\neor r0, r0, r1\nvmov r1, r2, d3\neor r0, r0, r2",
    "vmov d0, r0, r1\nvqshl.u32 d2, d0, #7\nvmrs r0, fpscr\nvmov r1, r2, d2\neor r0, r0, r1\neor r0, r0, r2",
    "vmov d0, r0, r1\nvqshl.s64 d2, d0, #33\nvmrs r0, fpscr\nvmov r1, r2, d2\neor r0, r0, r1\neor r0, r0, r2",
    "vmov d0, r0, r1\nvqshlu.s64 d2, d0, #0\nvmrs r0, fpscr\nvmov r1, r2, d2\neor r0, r0, r1\neor r0, r0, r2",
    "vmov d0, r0, r1\nvmov d1, r2, r3\nvqshrn.s32 d4, q0, #5\nvmrs r0, fpscr\nvmov r1, r2, d4\neor r0, r0, r1\neor r0, r0, r2",
    "vmov d0, r0, r1\nvmov d1, r2, r3\nvqrshrn.u64 d4, q0, #17\nvmrs r0, fpscr\nvmov r1, r2, d4\neor r0, r0, r1\neor r0, r0, r2",
    "vmov d0, r0, r1\nvmov d1, r2, r3\nvqshrun.s16 d4, q0, #3\nvmrs r0, fpscr\nvmov r1, r2, d4\neor r0, r0, r1\neor r0, r0, r2",
    "vmov d0, r0, r1\nvmov d1, r2, r3\nvqrshrun.s32 d4, q0, #16\nvmrs r0, fpscr\nvmov r1, r2, d4\neor r0, r0, r1\neor r0, r0, r2",
    // The saturation flag, kept across a branch.
    "vmov d0, r0, r1\nvmov d1, r2, r3\nvqadd.u8 d0, d0, d1\ncmp r2, #0\nbeq 1f\nvqsub.s8 d0, d0, d1\n1:\nvmrs r0, fpscr\nlsr r0, r0, #27\nand r0, r0, #1",
    // A comparison whose flags another block moves to the core flags or reads.
    "vmov s0, r0\nvmov s1, r1\nvcmp.f32 s0, s1\ncmp r2, #0\naddne r3, r3, #8\nbeq 1f\nadd r3, r3, #16\n1:\nvmrs APSR_nzcv, fpscr\nmov r0, #0\nmovgt r0, #1\nmovvs r0, #2\nmoveq r0, #3\nmovmi r0, #4\nadd r0, r0, r3",
    "vmov d0, r0, r1\nvmov d1, r2, r3\nvcmp.f64 d0, d1\ncmp r2, r3\nbeq 1f\nadd r1, r1, #1\n1:\nvmrs r0, fpscr\nlsr r0, r0, #28\nadd r0, r0, r1",
    // The flags as written, and as on entry.
    "vmsr fpscr, r0\nvmrs r0, fpscr",
    "vmsr fpscr, r0\nvmrs APSR_nzcv, fpscr\nmov r0, #0\nmovhi r0, #1\nmovlt r0, #2\nmoveq r0, #3",
    "vmrs APSR_nzcv, fpscr\nmov r0, #0\nmovge r0, #1\nmovcs r0, #2\nmoveq r0, #3",
    "vmrs r0, fpscr",
    // VCVTR after a write of the rounding, and the register saved and
    // restored around it.
    "vmov s0, r0\nmov r1, #0\nvmsr fpscr, r1\nvcvtr.s32.f32 s0, s0\nvmov r0, s0",
    "vmov s0, r0\nmov r1, #0x00400000\nvmsr fpscr, r1\nvcvtr.s32.f32 s0, s0\nvmov r0, s0",
    "vmov s0, r0\nmov r1, #0x00800000\nvmsr fpscr, r1\nvcvtr.u32.f32 s0, s0\nvmov r0, s0",
    "vmov s0, r0\nmov r1, #0x00c00000\nvmsr fpscr, r1\nvcvtr.s32.f32 s0, s0\nvmov r0, s0",
    "vmrs r2, fpscr\nvmov d0, r0, r1\nmov r1, #0x00800000\nvmsr fpscr, r1\nvcvtr.s32.f64 s0, d0\nvmov r0, s0\nvmsr fpscr, r2",
    "vmrs r3, fpscr\nvmov d0, r0, r1\nvqadd.s32 d0, d0, d0\nvmrs r0, fpscr\nvmsr fpscr, r3",
    // Instructions whose results the rounding mode or default NaN written
    // before them do not change.
    "vmov s0, r0\nvmov s1, r1\nmov r2, #0x02c00000\nvmsr fpscr, r2\nvcmp.f32 s0, s1\nvmrs APSR_nzcv, fpscr\nmov r0, #0\nmovgt r0, #1\nmovvs r0, #2\nmoveq r0, #3\nmovmi r0, #4",
    "vmov s0, r0\nmov r2, #0x02400000\nvmsr fpscr, r2\nvcvt.f64.s32 d1, s0\nvneg.f64 d1, d1\nvmov r0, r1, d1\neor r0, r0, r1",
    "vmov s0, r0\nmov r2, #0x00800000\nvmsr fpscr, r2\nvcvt.f64.f32 d1, s0\nvabs.f64 d1, d1\nvmov r0, r1, d1\neor r0, r0, r1",
    "vmov s0, r0\nmov r2, #0x00c00000\nvmsr fpscr, r2\nvcvt.f32.s16 s0, s0, #3\nvcvt.u32.f32 s1, s0\nvmov r0, s0\nvmov r1, s1\neor r0, r0, r1",
];

/// Single and double bits, lanes at their limits, and counts.
const WORDS: [u32; 18] = [
    0,
    1,
    0x7f7f_7f7f,
    0x8080_8080,
    0x7fff_8000,
    0xffff_ffff,
    0x0102_0304,
    0xf9fa_0708,
    0x3f80_0000,
    0xbfc0_0000,
    0x4020_0000,
    0xc060_0000,
    0x7fc0_0000,
    0x7f80_0000,
    0x8000_0000,
    0x7fff_ffff,
    0x4f80_0000,
    0x3fe8_0000,
];

/// The status register before each call: condition and saturation flags,
/// the defaults otherwise.
const STATUS: [u32; 4] = [0, 0x0800_0000, 0xf800_0000, 0x6000_0000];

fn harness(count: usize) -> String {
    let mut code = format!(
        r#"#include <stdint.h>
extern void vlk_write(int, const void *, int);
static void say(const char *text, uint32_t value) {{
    char line[64]; int length = 0;
    while (*text) line[length++] = *text++;
    for (int shift = 28; shift >= 0; shift -= 4) line[length++] = "0123456789abcdef"[(value >> shift) & 15];
    line[length++] = '\n';
    vlk_write(1, line, length);
}}
static void set(uint32_t value) {{ __asm__ volatile ("vmsr fpscr, %0" : : "r"(value)); }}
static uint32_t get(void) {{ uint32_t value; __asm__ volatile ("vmrs %0, fpscr" : "=r"(value)); return value; }}
typedef uint32_t (*function)(uint32_t, uint32_t, uint32_t, uint32_t);
static const uint32_t words[] = {{ {} }};
static const uint32_t status[] = {{ {} }};
"#,
        WORDS.map(|word| format!("{word:#x}u")).join(", "),
        STATUS.map(|word| format!("{word:#x}u")).join(", "),
    );
    for index in 0..count {
        // The printed functions' own signatures do not matter: each is
        // called through a pointer with all four arguments.
        writeln!(
            code,
            "void case_{index}(void);\nvoid printed_case_{index}(void);"
        )
        .unwrap();
    }
    let names = |prefix: &str| {
        (0..count)
            .map(|index| format!("(function){prefix}case_{index}"))
            .collect::<Vec<_>>()
            .join(", ")
    };
    write!(
        code,
        r#"static const function native[] = {{ {} }};
static const function printed[] = {{ {} }};
int check(void) {{
    const int n = sizeof words / sizeof *words;
    for (int f = 0; f < {count}; f++)
        for (int s = 0; s < 4; s++)
            for (int i = 0; i < n; i++)
                for (int j = 0; j < n; j++) {{
                    uint32_t a = words[i], b = words[j], c = words[(i + j) % n], d = words[(3 * i + j) % n];
                    set(status[s]);
                    uint32_t expected = native[f](a, b, c, d);
                    uint32_t expected_mode = get() & 0x07c00000;
                    set(status[s]);
                    uint32_t result = printed[f](a, b, c, d);
                    uint32_t mode = get() & 0x07c00000;
                    set(0);
                    if (result != expected || mode != expected_mode) {{
                        say("function ", f);
                        say("status ", status[s]);
                        say("a ", a);
                        say("b ", b);
                        say("c ", c);
                        say("d ", d);
                        say("processor ", expected);
                        say("printed ", result);
                        say("processor mode ", expected_mode);
                        say("printed mode ", mode);
                        return 1;
                    }}
                }}
    return 0;
}}
"#,
        names(""),
        names("printed_"),
    )
    .unwrap();
    code
}

#[test]
fn status_register_printed_c_matches_arm_linux() {
    let Some(runner) = super::ARM32.runner() else {
        return;
    };
    let root = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."));
    let scratch = root.join("target/arm32-printed-status");
    super::arm32_printed::freestanding(&scratch);
    for mode in ["arm", "thumb"] {
        let entry = if mode == "thumb" { ".thumb_func\n" } else { "" };
        let mut assembly = format!(
            ".syntax unified\n.cpu cortex-a15\n.fpu neon-vfpv4\n.eabi_attribute Tag_ABI_VFP_args, 1\n.{mode}\n.text\n"
        );
        for (index, body) in FUNCTIONS.iter().enumerate() {
            writeln!(
                assembly,
                ".global case_{index}\n.type case_{index}, %function\n{entry}case_{index}:\n{body}\nbx lr\n.size case_{index}, .-case_{index}"
            )
            .unwrap();
        }
        let source = scratch.join(format!("{mode}.s"));
        let object = scratch.join(format!("{mode}.o"));
        fs::write(&source, assembly).unwrap();
        super::arm32_printed::build(
            &["-c", "-mfpu=neon-vfpv4", "-Wa,-mimplicit-it=always"],
            &[&source],
            &object,
        );
        let mut binary = vlk::service::Binary::open(&object).unwrap();
        let mut units = Vec::new();
        for index in 0..FUNCTIONS.len() {
            let name = format!("case_{index}");
            let address = binary.find(&name).unwrap().addr;
            let unit = binary.decompile_unit(address, None).unwrap();
            let code = unit.code();
            assert!(!code.contains("unsupported"), "{mode} {name}:\n{code}");
            units.push(unit);
        }
        let printed = vlk::render::join(&units).replace(" case_", " printed_case_");
        let printed_source = scratch.join(format!("{mode}-printed.c"));
        fs::write(&printed_source, printed).unwrap();
        let printed_object = scratch.join(format!("{mode}-printed.o"));
        // VCVTR's rounding prints as floorf and ceilf, which Armv8 rounds
        // in one instruction.
        super::arm32_printed::build(
            &[
                "-c",
                "-march=armv8-a",
                "-mfpu=neon-fp-armv8",
                "-D__int128=long long",
                "-isystem",
                scratch.join("include").to_str().unwrap(),
            ],
            &[&printed_source],
            &printed_object,
        );
        let check = scratch.join(format!("{mode}-check.c"));
        fs::write(&check, harness(FUNCTIONS.len())).unwrap();
        let executable = scratch.join(format!("{mode}-check"));
        build_program(&scratch, &[&printed_object, &object, &check], &executable);
        let output = super::ARM32.run(&runner, &scratch, &format!("{mode}-check"));
        assert!(
            output.status.success(),
            "{mode}: {:?}\n{}{}",
            output.status,
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        eprintln!(
            "{mode}: {} functions agree on {} calls each",
            FUNCTIONS.len(),
            WORDS.len() * WORDS.len() * STATUS.len()
        );
    }
}

fn build_program(scratch: &Path, objects: &[&Path], executable: &Path) {
    let start = scratch.join("start.s");
    let mut inputs = objects.to_vec();
    inputs.push(&start);
    super::arm32_printed::build(
        &[
            "-fuse-ld=lld",
            "-Wl,-e,_start",
            "-Wl,--section-start=.text=0x400000",
        ],
        &inputs,
        executable,
    );
}
