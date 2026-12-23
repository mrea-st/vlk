//! Random Advanced SIMD, floating-point and integer lane encodings that the
//! decoder accepts, run on an Armv7 processor and in the interpreter from the
//! same D registers, general registers, GE and Q flags, floating-point
//! condition and saturation flags and memory, which must agree afterwards. A
//! SEL after each case shows the GE flags, an MRS after it the Q flag and a
//! VMRS the floating-point flags.

use rustc_hash::FxHashSet;
use std::fmt::Write as _;
use std::fs;
use std::path::Path;

use super::super::arm32::{float_instruction, media_instruction, simd_instruction};
use super::float_bits;
use vlk_arch::arch::arm32::{D0, FPSCR_FLAGS, GE, Q, QC};
use vlk_base::target::Isa;
use vlk_eval::eval::{self, hash};
use vlk_ir::ir::FunctionIr;
use vlk_loader::loader::{ArmMode, Image};

const CASES: u64 = 20_000;
/// The memory a case may load and store, at a fixed address so that the
/// interpreter can be given the same; the base registers point to its
/// middle.
const BUFFER: u64 = 0x0080_0000;
const BUFFER_BYTES: u64 = 512;
/// The widest alignment an element or structure access can ask for. The
/// processor faults on a base not aligned to it, which the lifter does not
/// model.
const ALIGNMENT: u32 = 32;
/// The D registers, then r0 to r6, the status register and the
/// floating-point status register.
const STATE_BYTES: usize = 32 * 8 + 9 * 4;
const CORE: usize = 7;
/// sel r4, r5, r6, with r5 all ones and r6 zero, leaves the GE mask in r4.
const SELECT: [u32; 2] = [0xe685_4fb6, 0xfaa5_f486];

#[derive(Clone, Copy, PartialEq)]
enum Group {
    Simd,
    Float,
    Media,
}

struct Case {
    /// The A32 encoding, translated to T32 when run in Thumb state, but for
    /// the integer lane group, whose words are in the encoding of the state.
    word: u32,
    group: Group,
    memory: bool,
    registers: [u32; CORE],
    /// The GE flags before the instruction.
    ge: u8,
    q: bool,
    /// The floating-point status register before the instruction: random
    /// condition and saturation flags, the rest zero.
    fpscr: u32,
    vectors: [u64; 32],
}

/// The bits of a D register: random, a double, two singles, or lanes near
/// their limits, so that saturation, flushing and NaNs come up.
fn vector_bits(seed: u64, key: u64) -> u64 {
    const SINGLES: [u32; 16] = [
        0,
        0x8000_0000,
        1,
        0x007f_ffff,
        0x8000_0001,
        0x0080_0000,
        0x7f80_0000,
        0xff80_0000,
        0x7fc0_0001,
        0x7f80_0001,
        0x3fc0_0000,
        0xcf00_0000,
        0x4f00_0000,
        0x4f80_0000,
        0x1f80_0001,
        0x2000_0001,
    ];
    let pick = hash(seed, key);
    let single = |shift: u32| {
        let index = (pick >> shift) as usize;
        if (pick >> (shift + 4)) & 1 == 0 {
            u64::from(SINGLES[index % SINGLES.len()])
        } else {
            u64::from(((((pick >> shift) % 4000) as f32) / 16.0 - 125.0).to_bits())
        }
    };
    match pick % 5 {
        0 => hash(seed, key ^ 0x77),
        1 => float_bits(seed, key),
        2 => single(8) | single(20) << 32,
        3 => {
            let edges = [0u64, 0x7f, 0x80, 0xff, 0x7fff, 0x8000, 0xffff, 1];
            (0..8).fold(0, |value, byte| {
                value | edges[((pick >> (8 + 3 * byte)) & 7) as usize] << (8 * byte)
            })
        }
        _ => super::value(seed, key) | super::value(seed, key ^ 1) << 32,
    }
}

/// A random integer lane, saturating or halfword multiply encoding: a
/// form's fixed bits, its other bits random, and the general registers it
/// names among r0 to r3.
fn media(bits: u32, choice: u64, thumb: bool) -> u32 {
    // The fixed bits, the variable ones, and the register fields.
    const ARM: [(u32, u32, &[u32]); 11] = [
        (0xe600_0f10, 0x0070_00e0, &[16, 12, 0]),
        (0xe680_0fb0, 0, &[16, 12, 0]),
        (0xe6a0_0010, 0x005f_0fc0, &[12, 0]),
        (0xe6a0_0f30, 0x004f_0000, &[12, 0]),
        (0xe100_0050, 0x0060_0000, &[16, 12, 0]),
        (0xe100_0080, 0x0060_0060, &[16, 12, 8, 0]),
        (0xe700_0010, 0x0000_0060, &[16, 12, 8, 0]),
        (0xe700_f010, 0x0000_0060, &[16, 8, 0]),
        (0xe740_0010, 0x0000_0060, &[16, 12, 8, 0]),
        (0xe780_0010, 0, &[16, 12, 8, 0]),
        (0xe780_f010, 0, &[16, 8, 0]),
    ];
    // The last form is a multiply without an addend.
    const THUMB: [(u32, u32, &[u32]); 15] = [
        (0xfa80_f000, 0x0070_0070, &[16, 8, 0]),
        (0xfaa0_f080, 0, &[16, 8, 0]),
        (0xf300_0000, 0x00a0_70df, &[16, 8]),
        (0xfa80_f080, 0x0000_0030, &[16, 8, 0]),
        (0xfb10_0000, 0x0000_0030, &[16, 12, 8, 0]),
        (0xfb30_0000, 0x0000_0010, &[16, 12, 8, 0]),
        (0xfbc0_0080, 0x0000_0030, &[16, 12, 8, 0]),
        (0xfb20_0000, 0x0000_0010, &[16, 12, 8, 0]),
        (0xfb40_0000, 0x0000_0010, &[16, 12, 8, 0]),
        (0xfb20_f000, 0x0000_0010, &[16, 8, 0]),
        (0xfb40_f000, 0x0000_0010, &[16, 8, 0]),
        (0xfbc0_00c0, 0x0010_0010, &[16, 12, 8, 0]),
        (0xfb70_0000, 0, &[16, 12, 8, 0]),
        (0xfb70_f000, 0, &[16, 8, 0]),
        (0xfb10_f000, 0x0000_0030, &[16, 8, 0]),
    ];
    let (fixed, variable, registers) = if thumb {
        THUMB[(choice % THUMB.len() as u64) as usize]
    } else {
        ARM[(choice % ARM.len() as u64) as usize]
    };
    let mut word = fixed | (bits & variable);
    for (index, shift) in registers.iter().enumerate() {
        let register = (hash(u64::from(bits), index as u64) & 3) as u32;
        word = (word & !(15 << shift)) | register << shift;
    }
    word
}

/// A random encoding of a group the decoder models, with the general
/// registers it names among r0 to r3, and the base of a memory access
/// pointing into the buffer.
fn case(seed: u64, thumb: bool) -> Option<Case> {
    let bits = hash(seed, 1) as u32;
    let low = |register: u32| register & 3;
    let (word, memory) = match hash(seed, 2) % 16 {
        10..=15 => (media(bits, hash(seed, 3), thumb), false),
        0..=4 => (0xf200_0000 | (bits & 0x01ff_ffff), false),
        5 => {
            let base = low(bits >> 16);
            let offset = match (bits >> 28) % 3 {
                0 => 15,
                1 => 13,
                _ => low(bits),
            };
            (
                0xf400_0000 | (bits & 0x00ef_fff0 & !0x000f_0000) | base << 16 | offset,
                true,
            )
        }
        6 => (
            0xee00_0a10 | (bits & 0x00ff_01e0) | low(bits >> 12) << 12,
            false,
        ),
        7 | 8 => (0xee00_0a00 | (bits & 0x00ff_f1ef), false),
        _ => {
            // Loads, stores and moves of the floating-point registers with
            // small offsets.
            let word = 0xec00_0a00 | (bits & 0x01ff_f11f);
            let word = (word & !0x000f_0000) | low(bits >> 16) << 16;
            let pair = word & 0x0fe0_0000 == 0x0c40_0000;
            let word = if pair {
                (word & !0xf000) | low(bits >> 12) << 12
            } else {
                word
            };
            (word, true)
        }
    };
    let group = if hash(seed, 2) % 16 >= 10 {
        Group::Media
    } else if word >> 28 == 0xf || (word >> 24 == 0xee && (word >> 8) & 15 == 0b1011) {
        Group::Simd
    } else {
        Group::Float
    };
    let accepted = match group {
        Group::Simd => simd_instruction(word).is_some(),
        // Moves to and from the status register hold bits the interpreter
        // does not model.
        Group::Float => float_instruction(word)
            .is_some_and(|text| !text.starts_with("vmrs") && !text.starts_with("vmsr")),
        Group::Media => media_instruction(word, thumb).is_some(),
    };
    if !accepted {
        return None;
    }
    let mut registers = [0u32; CORE];
    for (index, register) in registers.iter_mut().take(4).enumerate() {
        let key = 0x30 + index as u64;
        *register = if memory {
            (BUFFER + BUFFER_BYTES / 2) as u32 + ALIGNMENT * (hash(seed, key) % 4) as u32
        } else if group != Group::Media {
            super::value(seed, key) as u32
        } else {
            // Lanes equal, or summing to all ones, sit at the edges of the
            // GE flags and of saturation.
            let shared = vector_bits(seed, 0x3f) as u32;
            match hash(seed, key) % 4 {
                0 => shared,
                1 => !shared,
                2 => (!shared).wrapping_add(1),
                _ => vector_bits(seed, key) as u32,
            }
        };
    }
    // A register offset adds whatever the register holds.
    if memory && word >> 24 == 0xf4 && !matches!(word & 15, 13 | 15) {
        registers[(word & 3) as usize] = (hash(seed, 0x40) % 64) as u32;
        if word & 3 == (word >> 16) & 3 {
            return None;
        }
    }
    registers[4] = super::value(seed, 0x34) as u32;
    registers[5] = u32::MAX;
    let mut vectors = [0u64; 32];
    for (index, vector) in vectors.iter_mut().enumerate() {
        *vector = vector_bits(seed, 0x100 + index as u64);
    }
    Some(Case {
        word,
        group,
        memory,
        registers,
        ge: (hash(seed, 0x41) & 15) as u8,
        q: hash(seed, 0x42) & 1 == 1,
        fpscr: (hash(seed, 0x43) as u32) & 0xf800_0000,
        vectors,
    })
}

/// The T32 encoding of an A32 one.
fn thumb(word: u32) -> u32 {
    match word >> 24 {
        0xf2 | 0xf3 => 0xef00_0000 | (word & 0x0100_0000) << 4 | (word & 0x00ff_ffff),
        0xf4 => 0xf900_0000 | (word & 0x00ff_ffff),
        _ => word,
    }
}

impl Case {
    fn encoded(&self, thumb: bool) -> u32 {
        if thumb && self.group != Group::Media {
            self::thumb(self.word)
        } else {
            self.word
        }
    }

    fn text(&self, thumb: bool) -> String {
        match self.group {
            Group::Simd => simd_instruction(self.word),
            Group::Float => float_instruction(self.word),
            Group::Media => media_instruction(self.word, thumb),
        }
        .unwrap_or_default()
    }

    /// The GE flags as the lifter holds them.
    fn ge_mask(&self) -> u64 {
        (0..4)
            .filter(|flag| self.ge >> flag & 1 == 1)
            .fold(0, |mask, flag| mask | 0xff << (8 * flag))
    }
}

fn buffer_bytes(seed: u64) -> Vec<u8> {
    (0..BUFFER_BYTES)
        .map(|index| hash(seed, 0x9000 + index) as u8)
        .collect()
}

fn source(cases: &[Case], mode: &str, seed: u64) -> String {
    let entry = if mode == "thumb" { ".thumb_func\n" } else { "" };
    let instruction = if mode == "thumb" { ".inst.w" } else { ".inst" };
    let thumb = mode == "thumb";
    // A fault ends the program at once, rather than leaving the emulator
    // to write a core file, with what it printed so far showing the case.
    let mut source = format!(
        ".syntax unified\n.cpu cortex-a15\n.fpu neon-vfpv4\n.{mode}\n.text\n.global _start\n.type _start, %function\n{entry}_start:\nmov r7, #174\nldr r1, =action\nmov r2, #0\nmov r3, #8\nmov r0, #4\nsvc #0\nmov r0, #7\nsvc #0\nmov r0, #11\nsvc #0\n"
    );
    let select = SELECT[usize::from(thumb)];
    for (index, case) in cases.iter().enumerate() {
        let word = case.encoded(thumb);
        if case.memory {
            // Copies the buffer's first contents back.
            writeln!(
                source,
                "ldr r8, =pristine\nldr r9, ={BUFFER:#x}\nmov r10, #{BUFFER_BYTES}\n1:\nldr r11, [r8], #4\nstr r11, [r9], #4\nsubs r10, r10, #4\nbne 1b"
            )
            .unwrap();
        }
        writeln!(
            source,
            "ldr r8, =input_{index}\nvldmia r8!, {{d0-d15}}\nvldmia r8!, {{d16-d31}}\nldr r9, [r8, #{}]\nvmsr fpscr, r9\nldr r9, [r8, #{}]\nmsr APSR_nzcvqg, r9\nldm r8, {{r0-r6}}\n{instruction} {word:#010x}\n{instruction} {select:#010x}\nldr r8, =output\nvstmia r8!, {{d0-d15}}\nvstmia r8!, {{d16-d31}}\nstm r8, {{r0-r6}}\nmrs r9, APSR\nstr r9, [r8, #{}]\nvmrs r9, fpscr\nstr r9, [r8, #{}]\nldr r1, =output\nmov r2, #{STATE_BYTES}\nbl emit",
            4 * CORE + 4,
            4 * CORE,
            4 * CORE,
            4 * CORE + 4
        )
        .unwrap();
        if case.memory {
            writeln!(
                source,
                "ldr r1, ={BUFFER:#x}\nmov r2, #{BUFFER_BYTES}\nbl emit"
            )
            .unwrap();
        }
        if index % 16 == 15 {
            source.push_str("b 2f\n.ltorg\n2:\n");
        }
    }
    writeln!(
        source,
        "mov r0, #0\nmov r7, #1\nsvc #0\n.ltorg\n{entry}emit:\nmov r0, #1\nmov r7, #4\nsvc #0\nbx lr\n{entry}fault:\nadd r0, r0, #128\nmov r7, #248\nsvc #0\n.data\n.balign 8\naction: .word fault, 0, 0, 0, 0"
    )
    .unwrap();
    for (index, case) in cases.iter().enumerate() {
        let vectors: Vec<String> = case
            .vectors
            .iter()
            .map(|vector| format!("{vector:#x}"))
            .collect();
        let registers: Vec<String> = case
            .registers
            .iter()
            .map(|register| format!("{register:#x}"))
            .collect();
        writeln!(
            source,
            "input_{index}:\n.quad {}\n.word {},{:#x},{:#x}",
            vectors.join(","),
            registers.join(","),
            u32::from(case.ge) << 16 | u32::from(case.q) << 27,
            case.fpscr
        )
        .unwrap();
    }
    let pristine: Vec<String> = buffer_bytes(seed).iter().map(u8::to_string).collect();
    writeln!(
        source,
        "pristine: .byte {}\n.bss\n.balign 8\noutput: .space {STATE_BYTES}\n.section .vector_buffer,\"aw\",%nobits\n.space {BUFFER_BYTES}",
        pristine.join(",")
    )
    .unwrap();
    source
}

fn lift(words: &[u32], thumb: bool) -> FunctionIr {
    let mut bytes = Vec::new();
    for word in words {
        if thumb {
            bytes.extend(((word >> 16) as u16).to_le_bytes());
            bytes.extend((*word as u16).to_le_bytes());
        } else {
            bytes.extend(word.to_le_bytes());
        }
    }
    // bx lr
    if thumb {
        bytes.extend([0x70, 0x47]);
    } else {
        bytes.extend(0xe12f_ff1e_u32.to_le_bytes());
    }
    let size = bytes.len() as u64;
    let mut program = vlk_program::program::Program::new(Image::from_code(Isa::Arm32, 0, bytes));
    program
        .image_mut()
        .arm_modes
        .insert(0, if thumb { ArmMode::Thumb } else { ArmMode::Arm });
    let mut ir = FunctionIr::single_block(Isa::Arm32, Vec::new());
    ir.blocks = super::super::arm32::lift(
        &program,
        0,
        program.image().read_vaddr(0, size).unwrap(),
        &FxHashSet::default(),
        &|_| Default::default(),
    )
    .unwrap();
    ir
}

/// Whether the halves agree, a NaN matching any NaN of the same width for
/// the floating-point group, which propagates operand NaNs as the
/// interpreter's host does not have to.
fn same(group: Group, a: u64, b: u64) -> bool {
    if a == b || group != Group::Float {
        return a == b;
    }
    let nan = |value: u32| f32::from_bits(value).is_nan();
    let singles = [(a as u32, b as u32), ((a >> 32) as u32, (b >> 32) as u32)]
        .iter()
        .all(|(x, y)| x == y || (nan(*x) && nan(*y)));
    singles || (f64::from_bits(a).is_nan() && f64::from_bits(b).is_nan())
}

fn check(case: &Case, ir: &FunctionIr, output: &[u8], seed: u64) -> Option<String> {
    let mut registers: Vec<(u16, u64)> = (0..CORE as u16)
        .map(|index| (index, u64::from(case.registers[usize::from(index)])))
        .collect();
    registers.push((GE, case.ge_mask()));
    registers.push((Q, u64::from(case.q)));
    registers.push((FPSCR_FLAGS, u64::from(case.fpscr & 0xf000_0000)));
    registers.push((QC, u64::from(case.fpscr >> 27 & 1)));
    registers.extend(
        case.vectors
            .iter()
            .enumerate()
            .map(|(index, value)| (D0 + index as u16, *value)),
    );
    let pristine = buffer_bytes(seed);
    let memory: Vec<(u64, u64)> = pristine
        .as_chunks::<8>()
        .0
        .iter()
        .enumerate()
        .map(|(index, chunk)| (BUFFER + 8 * index as u64, u64::from_le_bytes(*chunk)))
        .collect();
    let setup = eval::Setup {
        memory: if case.memory { &memory } else { &[] },
        ..super::setup(&registers)
    };
    let (state, written) = match eval::state_after(ir, &setup) {
        Ok(state) => state,
        Err(reason) => return Some(reason.to_owned()),
    };
    let mut differences = Vec::new();
    for index in 0..32 {
        let processor = u64::from_le_bytes(output[8 * index..8 * index + 8].try_into().unwrap());
        let lifted = state
            .get(&(D0 + index as u16))
            .copied()
            .unwrap_or(case.vectors[index]);
        if !same(case.group, lifted, processor) {
            differences.push(format!(
                "d{index}: lifted {lifted:#x}, processor {processor:#x}"
            ));
        }
    }
    for index in 0..CORE {
        let at = 256 + 4 * index;
        let processor = u32::from_le_bytes(output[at..at + 4].try_into().unwrap());
        let lifted = state
            .get(&(index as u16))
            .map_or(case.registers[index], |value| *value as u32);
        if lifted != processor {
            differences.push(format!(
                "r{index}: lifted {lifted:#x}, processor {processor:#x}"
            ));
        }
    }
    let at = 256 + 4 * CORE;
    let status = u32::from_le_bytes(output[at..at + 4].try_into().unwrap());
    let processor = (status >> 27) & 1 == 1;
    let lifted = state.get(&Q).map_or(case.q, |value| value & 1 == 1);
    if lifted != processor {
        differences.push(format!("Q: lifted {lifted}, processor {processor}"));
    }
    let at = 256 + 4 * CORE + 4;
    let fpscr = u32::from_le_bytes(output[at..at + 4].try_into().unwrap());
    let lifted = state
        .get(&FPSCR_FLAGS)
        .map_or(case.fpscr & 0xf000_0000, |value| *value as u32)
        | state
            .get(&QC)
            .map_or(case.fpscr & 1 << 27, |value| (*value as u32) << 27);
    if lifted != fpscr & 0xf800_0000 {
        differences.push(format!(
            "FPSCR flags: lifted {lifted:#x}, processor {:#x}",
            fpscr & 0xf800_0000
        ));
    }
    if case.memory {
        for (offset, processor) in output[STATE_BYTES..].iter().enumerate() {
            let address = BUFFER + offset as u64;
            let lifted = written.get(&address).copied().unwrap_or(pristine[offset]);
            if lifted != *processor {
                differences.push(format!(
                    "byte {address:#x}: lifted {lifted:#x}, processor {processor:#x}"
                ));
            }
        }
    }
    (!differences.is_empty()).then(|| differences.join("\n  "))
}

#[test]
fn vector_float_and_lane_instructions_match_arm_linux() {
    let Some(runner) = super::ARM32.runner() else {
        return;
    };
    let scratch =
        Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../..")).join("target/arm32-simd-hardware");
    fs::create_dir_all(&scratch).unwrap();
    for (mode, seed) in [("arm", 0x5eed_u64), ("thumb", 0x7e57)] {
        let cases: Vec<Case> = (0..)
            .filter_map(|index| case(hash(seed, index), mode == "thumb"))
            .take(CASES as usize)
            .collect();
        let assembly = scratch.join(format!("{mode}.s"));
        let executable = scratch.join(format!("{mode}.elf"));
        fs::write(&assembly, source(&cases, mode, seed)).unwrap();
        super::arm32::compile_with(
            &assembly,
            &executable,
            "_start",
            &[&format!("-Wl,--section-start=.vector_buffer={BUFFER:#x}")],
        );
        let output = super::ARM32.run(&runner, &scratch, &format!("{mode}.elf"));
        let mut offset = 0;
        let mut findings: std::collections::BTreeMap<String, (usize, String)> = Default::default();
        let mut checked = 0;
        for case in &cases {
            let size = STATE_BYTES
                + if case.memory {
                    BUFFER_BYTES as usize
                } else {
                    0
                };
            let thumb = mode == "thumb";
            let text = case.text(thumb);
            // A fault exits with 128 and the signal's number.
            assert!(
                output.stdout.len() >= offset + size,
                "{mode}: the processor stopped at {text} ({:#010x}): {:?} {}",
                case.word,
                output.status,
                String::from_utf8_lossy(&output.stderr)
            );
            let ir = lift(&[case.encoded(thumb), SELECT[usize::from(thumb)]], thumb);
            assert_eq!(super::unsupported(&ir), None, "{text}\n{}", ir.render());
            if let Some(differ) = check(case, &ir, &output.stdout[offset..offset + size], seed) {
                let kind = text.split(' ').next().unwrap_or_default().to_owned();
                findings
                    .entry(kind)
                    .or_insert_with(|| {
                        (
                            0,
                            format!("{text} ({:#010x})\n  {differ}\n{}", case.word, ir.render()),
                        )
                    })
                    .0 += 1;
            }
            checked += 1;
            offset += size;
        }
        assert!(output.status.success(), "{mode}: {:?}", output.status);
        assert!(
            findings.is_empty(),
            "{mode}: of {checked} cases, these differ:\n\n{}",
            findings
                .iter()
                .map(|(kind, (count, example))| format!("{kind}: {count} cases, as in\n{example}"))
                .collect::<Vec<_>>()
                .join("\n\n")
        );
        eprintln!("{mode}: {checked} cases agree");
    }
}
