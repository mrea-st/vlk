//! x86-64 instructions that read and write only general registers and
//! flags, run by a small program built for x86-64 (`x86_64.c`). On an
//! `AArch64` Mac the system runs that program by translation.

use std::io::Write as _;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use vlk_arch::arch::RegisterIndex;

use iced_x86::{
    Decoder, DecoderOptions, FlowControl, Instruction, InstructionInfoFactory, Mnemonic, OpKind,
    Register, RflagsBits,
};

use super::{
    Findings, branches_on_unknown_flags, condition_differs, float_bits, lifted,
    register_differences, same_float_bits, setup, state_differences, unsupported, value,
};
use vlk_base::target::Isa;
use vlk_eval::eval::{self, hash};
use vlk_ir::ir::{Expr, ExtendedOp, FunctionIr, Operation, StmtKind};

const RSP: RegisterIndex = 4;
const R15: RegisterIndex = 15;

/// The general registers a case may use: the runner keeps the stack in rsp
/// and its state pointer in r15.
fn usable_register_index(index: RegisterIndex) -> bool {
    index != RSP && index != R15
}

fn register_name(index: RegisterIndex) -> String {
    if index >= vlk_arch::arch::x86::XMM0 {
        return vlk_ir::ir::reg_name(vlk_base::target::Isa::X86_64, index, 64);
    }
    NAMES[index as usize].to_owned()
}

const NAMES: [&str; 16] = [
    "rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13",
    "r14", "r15",
];

/// The buffer the runner maps for cases that address memory, and the flag
/// on a case's length that sends its contents.
const BUFFER: u64 = 0x6000_0000_0000;
const BUFFER_SIZE: usize = 8192;
const WITH_MEMORY: u32 = 0x8000_0000;

/// The flags a case starts from: carry, parity, adjust, zero, sign and
/// overflow, with the bit that is always set.
const ARITHMETIC_FLAGS: u64 = 0x1 | 0x4 | 0x10 | 0x40 | 0x80 | 0x800;

struct Case {
    code: Vec<u8>,
    registers: [u64; 16],
    flags: u64,
    /// xmm0 to xmm7, as halves, low first, then the upper halves of ymm0
    /// to ymm7 the same way.
    vectors: [u64; 32],
    memory: Option<Vec<u8>>,
}

struct Outcome {
    registers: [u64; 16],
    flags: u64,
    vectors: [u64; 32],
    memory: Option<Vec<u8>>,
    signal: u8,
}

/// Where a vector slot of the IR lies among the case's vector words: the
/// xmm halves first, then the ymm upper halves.
fn vector_word(index: RegisterIndex) -> Option<usize> {
    use vlk_arch::arch::x86::{XMM0, YMM_UPPER};
    match index {
        _ if (XMM0..XMM0 + 16).contains(&index) => Some((index - XMM0) as usize),
        _ if (YMM_UPPER..YMM_UPPER + 16).contains(&index) => {
            Some(16 + (index - YMM_UPPER) as usize)
        }
        _ => None,
    }
}

fn vector_slots() -> impl Iterator<Item = RegisterIndex> {
    use vlk_arch::arch::x86::{XMM0, YMM_UPPER};
    (XMM0..XMM0 + 16).chain(YMM_UPPER..YMM_UPPER + 16)
}

/// Test processes running at once each compile to a file of their own and rename it
/// into place, so none runs a runner another is still writing.
fn runner() -> Option<Command> {
    static BUILT: std::sync::OnceLock<Option<PathBuf>> = std::sync::OnceLock::new();
    let translated = cfg!(target_arch = "aarch64");
    let built = BUILT.get_or_init(|| {
        let dir =
            PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/../..")).join("target/hardware");
        if std::fs::create_dir_all(&dir).is_err() {
            return None;
        }
        let source = PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
            .join("crates/analysis/src/lift/hardware/x86_64.c");
        let binary = dir.join("x86_64_runner");
        let partial = dir.join(format!("x86_64_runner.{}", std::process::id()));
        let mut compile = Command::new(if translated { "clang" } else { "cc" });
        if translated {
            compile.args(["-arch", "x86_64"]);
        }
        let compiled = compile
            .arg("-O1")
            .arg("-o")
            .arg(&partial)
            .arg(&source)
            .status()
            .is_ok_and(|status| status.success());
        if !compiled || std::fs::rename(&partial, &binary).is_err() {
            std::fs::remove_file(&partial).ok();
            return None;
        }
        Some(binary)
    });
    let binary = built.clone()?;
    Some(if translated {
        let mut command = Command::new("arch");
        command.arg("-x86_64").arg(binary);
        command
    } else {
        Command::new(binary)
    })
}

fn run(mut runner: Command, cases: &[Case]) -> Vec<Outcome> {
    let mut input = Vec::new();
    for case in cases {
        let flag = if case.memory.is_some() {
            WITH_MEMORY
        } else {
            0
        };
        input.extend((case.code.len() as u32 | flag).to_le_bytes());
        input.extend(&case.code);
        for register in case.registers {
            input.extend(register.to_le_bytes());
        }
        input.extend(case.flags.to_le_bytes());
        for half in case.vectors {
            input.extend(half.to_le_bytes());
        }
        if let Some(memory) = &case.memory {
            input.extend(memory);
        }
    }
    let mut child = runner
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("starting the x86-64 runner");
    let mut stdin = child.stdin.take().expect("runner input");
    let writer = std::thread::spawn(move || stdin.write_all(&input));
    let output = child.wait_with_output().expect("running the x86-64 runner");
    writer.join().expect("writer").expect("writing cases");
    assert!(output.status.success(), "the x86-64 runner failed");
    let mut outcomes = Vec::new();
    let mut rest = output.stdout.as_slice();
    for case in cases {
        let state = 49 * 8;
        let size = state + case.memory.as_ref().map_or(0, Vec::len) + 1;
        let (chunk, tail) = rest.split_at(size);
        rest = tail;
        let word = |index: usize| {
            u64::from_le_bytes(chunk[index * 8..index * 8 + 8].try_into().expect("8 bytes"))
        };
        outcomes.push(Outcome {
            registers: std::array::from_fn(word),
            flags: word(16),
            vectors: std::array::from_fn(|half| word(17 + half)),
            memory: case
                .memory
                .as_ref()
                .map(|memory| chunk[state..state + memory.len()].to_vec()),
            signal: chunk[size - 1],
        });
    }
    assert!(rest.is_empty(), "the x86-64 runner wrote too much");
    outcomes
}

fn decode(code: &[u8]) -> Option<Instruction> {
    let mut decoder = Decoder::with_ip(64, code, 0, DecoderOptions::NONE);
    let instruction = decoder.decode();
    (!instruction.is_invalid()).then_some(instruction)
}

/// Whether `instruction` touches only usable general registers and
/// immediates, carries on to the next instruction, and needs no privilege.
fn register_only(
    instruction: &Instruction,
    instruction_info_factory: &mut InstructionInfoFactory,
) -> bool {
    // `movsxd` without REX.W is a plain move on the processor; the
    // translation that runs x86-64 code on AArch64 sign-extends it.
    if instruction.mnemonic() == Mnemonic::Movsxd && instruction.op0_register().size() != 8 {
        return false;
    }
    // A value left on the x87 stack is the function's result, not rax.
    if instruction.fpu_stack_increment_info().writes_top() {
        return false;
    }
    if instruction.flow_control() != FlowControl::Next
        || instruction.is_privileged()
        || matches!(
            instruction.mnemonic(),
            Mnemonic::Cpuid
                | Mnemonic::Rdtsc
                | Mnemonic::Rdtscp
                | Mnemonic::Rdrand
                | Mnemonic::Rdseed
                | Mnemonic::Rdpid
                | Mnemonic::Rdpmc
                | Mnemonic::Xgetbv
        )
    {
        return false;
    }
    let operands_plain = (0..instruction.op_count()).all(|index| {
        matches!(
            instruction.op_kind(index),
            OpKind::Register
                | OpKind::Immediate8
                | OpKind::Immediate8_2nd
                | OpKind::Immediate16
                | OpKind::Immediate32
                | OpKind::Immediate64
                | OpKind::Immediate8to16
                | OpKind::Immediate8to32
                | OpKind::Immediate8to64
                | OpKind::Immediate32to64
        )
    });
    let info = instruction_info_factory.info(instruction);
    operands_plain
        && info.used_memory().is_empty()
        && info
            .used_registers()
            .iter()
            .all(|used| usable_register(used.register()))
}

fn usable_register(register: Register) -> bool {
    (register.is_gpr() && !matches!(register.full_register(), Register::RSP | Register::R15))
        || ((register.is_xmm() || register.is_ymm()) && register.number() < 8)
}

/// A random instruction of up to 15 bytes, decoded from random bytes with an
/// operand-size or REX prefix now and then.
fn random_instruction(
    seed: u64,
    info: &mut InstructionInfoFactory,
) -> Option<(Vec<u8>, Instruction)> {
    // Scalar SSE: a mandatory prefix, an opcode of the floating-point
    // groups and a register-to-register operand byte.
    const SSE: [u8; 18] = [
        0x10, 0x11, 0x28, 0x2a, 0x2c, 0x2d, 0x2e, 0x2f, 0x51, 0x54, 0x57, 0x58, 0x59, 0x5a, 0x5c,
        0x5d, 0x5e, 0x5f,
    ];
    let mut bytes: Vec<u8> = (0..15)
        .map(|index| hash(seed, 0x40 + index) as u8)
        .collect();
    match hash(seed, 0x30) % 9 {
        // Integer and packed SSE: 66 0F with an opcode of those groups, a
        // register operand byte and an immediate for the ones that take one.
        // AVX on registers: VEX moves, bitwise and lane operations of 128
        // or 256 bits, the byte mask, the broadcast, and clearing the upper
        // halves.
        8 if hash(seed, 0x3f).is_multiple_of(3) => {
            const OPCODES: [(u8, u8); 18] = [
                (0x6f, 2),
                (0x6f, 1),
                (0xef, 1),
                (0xdb, 1),
                (0xeb, 1),
                (0xdf, 1),
                (0x74, 1),
                (0x75, 1),
                (0x76, 1),
                (0xfc, 1),
                (0xfe, 1),
                (0xd4, 1),
                (0xf8, 1),
                (0xfb, 1),
                (0xda, 1),
                (0xde, 1),
                (0xd7, 1),
                (0x77, 0),
            ];
            let (opcode, prefix) = OPCODES[(hash(seed, 0x3b) % OPCODES.len() as u64) as usize];
            let wide = !hash(seed, 0x3c).is_multiple_of(3);
            let source = (hash(seed, 0x3d) % 8) as u8;
            let modrm = 0xc0 | (hash(seed, 0x34) as u8 & 0x3f);
            let code: Vec<u8> = match (opcode, prefix) {
                // vzeroupper.
                (0x77, _) => vec![0xc5, 0xf8, 0x77],
                // vpmovmskb names no second source.
                (0xd7, _) => vec![0xc5, 0xf9 | if wide { 0x04 } else { 0 }, 0xd7, modrm],
                _ if hash(seed, 0x3e).is_multiple_of(8) => {
                    // vpbroadcastb from an xmm register.
                    vec![0xc4, 0xe2, 0x79 | if wide { 0x04 } else { 0 }, 0x78, modrm]
                }
                _ => {
                    let unused = if opcode == 0x6f { 0xf } else { !source & 0xf };
                    vec![
                        0xc5,
                        0x80 | (unused << 3) | if wide { 0x04 } else { 0 } | prefix,
                        opcode,
                        modrm,
                    ]
                }
            };
            bytes.splice(0..code.len(), code);
        }
        // AES rounds: 66 0F 38 DC to DF on two xmm registers.
        7 if hash(seed, 0x3e).is_multiple_of(4) => {
            let code = [
                0x66,
                0x0f,
                0x38,
                0xdc + (hash(seed, 0x3b) % 4) as u8,
                0xc0 | (hash(seed, 0x34) as u8 & 0x3f),
            ];
            bytes.splice(0..code.len(), code);
        }
        7 | 8 => {
            let opcode = match hash(seed, 0x3a) % 4 {
                0 => 0x60 + (hash(seed, 0x3b) % 0x20) as u8,
                1 => 0xd0 + (hash(seed, 0x3b) % 0x30) as u8,
                2 => 0x50 + (hash(seed, 0x3b) % 0x10) as u8,
                // pinsrw, pextrw, and shufpd or, unprefixed, shufps.
                _ => 0xc4 + (hash(seed, 0x3b) % 3) as u8,
            };
            let prefix = match hash(seed, 0x3c) % 4 {
                0 => vec![0xf3],
                1 if opcode == 0xc6 => vec![],
                _ => vec![0x66],
            };
            let code: Vec<u8> = prefix
                .into_iter()
                .chain([
                    0x0f,
                    opcode,
                    0xc0 | (hash(seed, 0x34) as u8 & 0x3f),
                    hash(seed, 0x3d) as u8,
                ])
                .collect();
            bytes.splice(0..code.len(), code);
        }
        // Bit scans and counts: bsf, bsr, and with F3 popcnt, tzcnt, lzcnt.
        6 => {
            let (prefix, opcode) = [
                (None, 0xbc),
                (None, 0xbd),
                (Some(0xf3), 0xb8),
                (Some(0xf3), 0xbc),
                (Some(0xf3), 0xbd),
                // bt, bts, btr and btc with a register bit number.
                (None, 0xa3),
                (None, 0xab),
                (None, 0xb3),
                (None, 0xbb),
            ][(hash(seed, 0x35) % 9) as usize];
            let mut code: Vec<u8> = prefix.into_iter().collect();
            if hash(seed, 0x36) & 1 == 1 {
                code.push(0x48 | (hash(seed, 0x37) as u8 & 0x05));
            }
            code.extend([0x0f, opcode, 0xc0 | (hash(seed, 0x34) as u8 & 0x3f)]);
            bytes.splice(0..code.len(), code);
        }
        0 => bytes[0] = 0x48 | (bytes[0] & 0x07),
        1 => bytes[0] = 0x66,
        // roundsd and roundss, with an immediate rounding.
        5 => {
            let opcode = [0x0a, 0x0b][(hash(seed, 0x38) & 1) as usize];
            let code = [
                0x66,
                0x0f,
                0x3a,
                opcode,
                0xc0 | (hash(seed, 0x34) as u8 & 0x3f),
                hash(seed, 0x39) as u8 & 0x07,
            ];
            bytes.splice(0..code.len(), code);
        }
        2 | 3 => {
            let prefix = [0xf2, 0xf3, 0x66, 0xf2][(hash(seed, 0x31) % 4) as usize];
            let opcode = SSE[(hash(seed, 0x32) % SSE.len() as u64) as usize];
            let rex = hash(seed, 0x33).is_multiple_of(3);
            let mut sse = vec![prefix];
            if rex {
                // A 64-bit general operand for the integer conversions.
                sse.push(0x48);
            }
            sse.extend([0x0f, opcode, 0xc0 | (hash(seed, 0x34) as u8 & 0x3f)]);
            bytes.splice(0..sse.len(), sse);
        }
        _ => {}
    }
    let decoded = decode(&bytes)?;
    if !register_only(&decoded, info) {
        return None;
    }
    bytes.truncate(decoded.len());
    Some((bytes, decoded))
}

fn compare(seed: u64) -> Vec<u8> {
    let register = |key| {
        let index = (hash(seed, key) % 16) as u8;
        if usable_register_index(RegisterIndex::from(index)) {
            index
        } else {
            0
        }
    };
    let (a, b) = (register(0x10), register(0x11));
    let wide = hash(seed, 0x12) & 1 == 1;
    let rex = 0x40 | u8::from(wide) << 3 | (b >> 3) << 2 | a >> 3;
    vec![rex, 0x39, 0xc0 | (b & 7) << 3 | (a & 7)]
}

fn condition(code: u8, flags: u64) -> (u32, bool) {
    let bit = |shift: u32| flags >> shift & 1 == 1;
    let (cf, pf, zf, sf, of) = (bit(0), bit(2), bit(6), bit(7), bit(11));
    let (reads, base) = match code >> 1 {
        0 => (RflagsBits::OF, of),
        1 => (RflagsBits::CF, cf),
        2 => (RflagsBits::ZF, zf),
        3 => (RflagsBits::CF | RflagsBits::ZF, cf || zf),
        4 => (RflagsBits::SF, sf),
        5 => (RflagsBits::PF, pf),
        6 => (RflagsBits::SF | RflagsBits::OF, sf != of),
        _ => (
            RflagsBits::ZF | RflagsBits::SF | RflagsBits::OF,
            zf || sf != of,
        ),
    };
    (reads, if code & 1 == 1 { !base } else { base })
}

/// Whether `instruction` is a shift or rotate by `cl`, which changes no flag where that
/// counts zero.
fn counts_by_cl(instruction: &Instruction) -> bool {
    use Mnemonic::{Rcl, Rcr, Rol, Ror, Sal, Sar, Shl, Shld, Shr, Shrd};
    matches!(
        instruction.mnemonic(),
        Rcl | Rcr | Rol | Ror | Sal | Sar | Shl | Shld | Shr | Shrd
    ) && instruction.op_register(instruction.op_count() - 1) == Register::CL
}

/// Whether `instruction` rotates through the carry by a constant of more than one, which
/// leaves the overflow undefined also where the count wraps around to one.
fn rotates_carry_more_than_once(instruction: &Instruction) -> bool {
    matches!(instruction.mnemonic(), Mnemonic::Rcl | Mnemonic::Rcr)
        && instruction.op1_kind() == OpKind::Immediate8
        && instruction.immediate8() & 31 > 1
}

struct Prepared {
    seed: u64,
    body: Vec<u8>,
    instructions: Vec<Instruction>,
    /// Flags left undefined by an instruction of the body and not defined since.
    undefined: u32,
    registers: Vec<(RegisterIndex, u64)>,
}

fn prepare_case(seed: u64, info: &mut InstructionInfoFactory) -> Option<Prepared> {
    let mut body = compare(seed);
    let decoded = decode(&body)?;
    let mut instructions = vec![decoded];
    for (index, salt) in [0, 0x5eed].into_iter().enumerate() {
        if index == 1 && hash(seed, 7) & 1 == 0 {
            break;
        }
        let (bytes, decoded) = random_instruction(seed ^ salt, info)?;
        body.extend(bytes);
        instructions.push(decoded);
    }
    let registers: Vec<(RegisterIndex, u64)> = (0..16)
        .filter(|index| usable_register_index(*index))
        .map(|index| (index, value(seed, 0x100 + u64::from(index))))
        .chain(vector_slots().map(|slot| (slot, float_bits(seed, 0x200 + u64::from(slot)))))
        .collect();
    let (mut undefined, mut before) = (0, 0);
    for instruction in &instructions {
        let changes_none = counts_by_cl(instruction) && {
            let prefix = lifted(Isa::X86_64, [&body[..before], &[0xc3]].concat())?;
            let after = eval::registers_after(&prefix, &setup(&registers)).ok()?;
            let bits = instruction
                .op0_register()
                .size()
                .max(instruction.memory_size().size())
                * 8;
            after[&1] & if bits == 64 { 63 } else { 31 } == 0
        };
        if !changes_none {
            undefined &= !(instruction.rflags_written()
                | instruction.rflags_cleared()
                | instruction.rflags_set());
        }
        undefined |= instruction.rflags_undefined();
        if rotates_carry_more_than_once(instruction) {
            undefined |= RflagsBits::OF;
        }
        before += instruction.len();
    }
    Some(Prepared {
        seed,
        body,
        instructions,
        undefined,
        registers,
    })
}

#[test]
fn lifted_instructions_match_the_processor() {
    let Some(runner) = runner() else {
        vlk_base::skip_test("the x86-64 hardware check: no compiler");
        return;
    };
    let mut info = InstructionInfoFactory::new();
    let mut findings = Findings::default();
    let mut prepared = Vec::new();
    for seed in 0..60_000 {
        let Some(case) = prepare_case(seed, &mut info) else {
            continue;
        };
        let Some(ir) = lifted(Isa::X86_64, [case.body.as_slice(), &[0xc3]].concat()) else {
            Findings::note(
                &mut findings.unknown,
                format!("{:?}", case.instructions),
                String::new,
            );
            continue;
        };
        if let Some(name) = unsupported(&ir) {
            *findings.unsupported.entry(name).or_default() += 1;
            continue;
        }
        prepared.push(case);
    }
    let cases: Vec<Case> = prepared
        .iter()
        .map(|case| {
            let (mut registers, mut vectors) = ([0; 16], [0; 32]);
            for (index, value) in &case.registers {
                match vector_word(*index) {
                    Some(word) => vectors[word] = *value,
                    None => registers[*index as usize] = *value,
                }
            }
            Case {
                code: case.body.clone(),
                registers,
                flags: 0x2 | (hash(case.seed, 6) & ARITHMETIC_FLAGS),
                vectors,
                memory: None,
            }
        })
        .collect();
    let outcomes = run(runner, &cases);
    for (case, outcome) in prepared.iter().zip(outcomes) {
        if outcome.signal != 0 {
            findings.undefined += 1;
            continue;
        }
        findings.tried += 1;
        let kind = case.instructions[1..]
            .iter()
            .map(|instruction| format!("{:?}", instruction.mnemonic()))
            .collect::<Vec<_>>()
            .join(" then ");
        let describe = || {
            let code: Vec<String> = case.instructions.iter().map(|i| i.to_string()).collect();
            let inputs: Vec<String> = case
                .registers
                .iter()
                .map(|(index, value)| format!("{}={value:#x}", register_name(*index)))
                .collect();
            format!("{}\n  in: {}", code.join(" ; "), inputs.join(" "))
        };
        let ir = lifted(Isa::X86_64, [case.body.as_slice(), &[0xc3]].concat()).expect("lifted");
        if let Some(differ) = register_differences(
            &ir,
            &case.registers,
            |index| match vector_word(index) {
                Some(word) => outcome.vectors[word],
                None => outcome.registers[index as usize],
            },
            register_name,
            |index, a, b| {
                if index >= vlk_arch::arch::x86::XMM0 {
                    same_float_bits(a, b)
                } else {
                    a == b
                }
            },
        ) {
            Findings::note(&mut findings.registers, kind, || {
                format!("{}\n{}\n  {differ}", describe(), ir.render())
            });
            continue;
        }
        // j<cc> +6; mov eax, 0; ret; mov eax, 1; ret
        for code in 0..16u8 {
            let (reads, expected) = condition(code, outcome.flags);
            if reads & case.undefined != 0 {
                continue;
            }
            let tail = [
                0x70 | code,
                6,
                0xb8,
                0,
                0,
                0,
                0,
                0xc3,
                0xb8,
                1,
                0,
                0,
                0,
                0xc3,
            ];
            let Some(ir) = lifted(Isa::X86_64, [case.body.as_slice(), &tail].concat()) else {
                Findings::note(&mut findings.unknown, kind.clone(), describe);
                continue;
            };
            if branches_on_unknown_flags(&ir) {
                Findings::note(
                    &mut findings.unknown,
                    format!("{kind}, condition {code}"),
                    || format!("{}\n{}", describe(), ir.render()),
                );
                continue;
            }
            if let Some(differ) = condition_differs(&ir, &case.registers, expected) {
                Findings::note(
                    &mut findings.conditions,
                    format!("{kind}, condition {code}"),
                    || {
                        format!(
                            "{}\n  condition {code}: {differ}\n{}",
                            describe(),
                            ir.render()
                        )
                    },
                );
            }
        }
    }
    findings.assert_agreement(0);
}

/// The registers memory cases address through, pointing into the middle
/// of the buffer; every other register holds a small value.
const POINTERS: [RegisterIndex; 4] = [3, 6, 7, 12];

/// The opcode bytes, then `modrm` with a SIB byte, a byte displacement and room for an
/// immediate, addressed through a pointer register.
fn memory_instruction(
    seed: u64,
    info: &mut InstructionInfoFactory,
) -> Option<(Vec<u8>, Instruction)> {
    const OPCODES: &[&[u8]] = &[
        &[0x00],
        &[0x01],
        &[0x02],
        &[0x03],
        &[0x08],
        &[0x09],
        &[0x0a],
        &[0x0b],
        &[0x10],
        &[0x11],
        &[0x13],
        &[0x19],
        &[0x1b],
        &[0x20],
        &[0x21],
        &[0x23],
        &[0x28],
        &[0x29],
        &[0x2b],
        &[0x30],
        &[0x31],
        &[0x33],
        &[0x38],
        &[0x39],
        &[0x3b],
        &[0x80],
        &[0x81],
        &[0x83],
        &[0x84],
        &[0x85],
        &[0x86],
        &[0x87],
        &[0x88],
        &[0x89],
        &[0x8a],
        &[0x8b],
        &[0x8d],
        &[0xc0],
        &[0xc1],
        &[0xc6],
        &[0xc7],
        &[0xd0],
        &[0xd1],
        &[0xd3],
        &[0xf6],
        &[0xf7],
        &[0xfe],
        &[0xff],
        &[0x0f, 0xaf],
        &[0x0f, 0xb6],
        &[0x0f, 0xb7],
        &[0x0f, 0xbe],
        &[0x0f, 0xbf],
        &[0x0f, 0x44],
        &[0x0f, 0x4c],
        &[0x0f, 0x94],
        &[0x0f, 0x9f],
        &[0x0f, 0xb1],
        &[0x0f, 0xc1],
        &[0x63],
        &[0xf2, 0x0f, 0x10],
        &[0xf2, 0x0f, 0x11],
        &[0xf3, 0x0f, 0x10],
        &[0xf3, 0x0f, 0x11],
        &[0x66, 0x0f, 0x6f],
        &[0x66, 0x0f, 0x7f],
        &[0xf3, 0x0f, 0x6f],
        &[0xf3, 0x0f, 0x7f],
        &[0x0f, 0x10],
        &[0x0f, 0x11],
        &[0x66, 0x0f, 0xd6],
        &[0x66, 0x0f, 0x6e],
        &[0x66, 0x0f, 0x7e],
        &[0xf2, 0x0f, 0x58],
        &[0xf2, 0x0f, 0x59],
        &[0xf3, 0x0f, 0x5c],
        &[0x66, 0x0f, 0xfe],
        &[0x66, 0x0f, 0xef],
        &[0x66, 0x0f, 0x74],
    ];
    let pick = |key: u64, count: u64| hash(seed, key) % count;
    let opcode = OPCODES[pick(0x50, OPCODES.len() as u64) as usize];
    let base = POINTERS[pick(0x51, 4) as usize] as u8;
    let index = pick(0x52, 16) as u8;
    let (wide, operand_high) = (pick(0x53, 2) == 1, pick(0x54, 2) as u8);
    let rex = 0x40 | u8::from(wide) << 3 | operand_high << 2 | (index >> 3) << 1 | base >> 3;
    // A mandatory prefix comes before REX, the escape after it.
    let (prefix, rest) = match opcode {
        [first @ (0xf2 | 0xf3 | 0x66), rest @ ..] => (Some(*first), rest),
        rest => (None, rest),
    };
    let mut bytes: Vec<u8> = prefix.into_iter().collect();
    if pick(0x55, 8) == 0 && prefix.is_none() {
        bytes.push(0x66);
    }
    bytes.push(rex);
    bytes.extend(rest);
    let modrm = 0x40 | (pick(0x56, 8) as u8) << 3 | 0b100;
    let sib = (pick(0x57, 4) as u8) << 6 | (index & 7) << 3 | (base & 7);
    bytes.extend([modrm, sib, hash(seed, 0x58) as u8]);
    bytes.extend((0..4).map(|key| hash(seed, 0x59 + key) as u8));
    let decoded = decode(&bytes)?;
    bytes.truncate(decoded.len());
    // movsxd without REX.W runs differently under translation (see
    // `register_only`).
    if decoded.flow_control() != FlowControl::Next
        || decoded.is_privileged()
        || decoded.mnemonic() == Mnemonic::Movsxd && decoded.op0_register().size() != 8
    {
        return None;
    }
    let details = info.info(&decoded);
    let addressed = details.used_memory().iter().all(|memory| {
        POINTERS.contains(&gpr(memory.base()).map_or(RegisterIndex::MAX, |(index, _)| index))
            && (memory.index() == Register::None
                || gpr(memory.index()).is_some_and(|(index, _)| {
                    !POINTERS.contains(&index) && usable_register_index(index)
                }))
            && (memory.displacement() as i64).unsigned_abs() <= 1024
            && memory.segment() == Register::DS
    });
    let registers = details
        .used_registers()
        .iter()
        .all(|used| usable_register(used.register()));
    (addressed && registers && !details.used_memory().is_empty()).then_some((bytes, decoded))
}

fn gpr(register: Register) -> Option<(RegisterIndex, u8)> {
    (register.is_gpr()).then(|| {
        (
            register.full_register().number() as RegisterIndex,
            (register.size() * 8) as u8,
        )
    })
}

#[test]
fn lifted_memory_operands_match_the_processor() {
    let Some(runner) = runner() else {
        vlk_base::skip_test("the x86-64 hardware check: no compiler");
        return;
    };
    let mut info = InstructionInfoFactory::new();
    let mut findings = Findings::default();
    let mut cases = Vec::new();
    let mut prepared = Vec::new();
    for seed in 0..40_000u64 {
        let Some((instruction, decoded)) = memory_instruction(seed, &mut info) else {
            continue;
        };
        // After a compare, so an instruction that reads the flags reads
        // known ones.
        let code = [compare(seed), instruction].concat();
        let Some(ir) = lifted(Isa::X86_64, [code.as_slice(), &[0xc3]].concat()) else {
            Findings::note(&mut findings.unknown, decoded.to_string(), String::new);
            continue;
        };
        if let Some(name) = unsupported(&ir) {
            *findings.unsupported.entry(name).or_default() += 1;
            continue;
        }
        let mut registers = [0u64; 16];
        for (index, slot) in registers.iter_mut().enumerate() {
            *slot = if POINTERS.contains(&(index as RegisterIndex)) {
                BUFFER + (BUFFER_SIZE / 2) as u64 + hash(seed, 0x300 + index as u64) % 256
            } else {
                hash(seed, 0x100 + index as u64) % 64
            };
        }
        let vectors: [u64; 32] = std::array::from_fn(|word| float_bits(seed, 0x200 + word as u64));
        let memory: Vec<u8> = (0..BUFFER_SIZE)
            .map(|index| hash(seed, 0x400 + index as u64) as u8)
            .collect();
        cases.push(Case {
            code: code.clone(),
            registers,
            flags: 0x2 | (hash(seed, 6) & ARITHMETIC_FLAGS),
            vectors,
            memory: Some(memory),
        });
        prepared.push((code, decoded, ir));
    }
    compare_with_memory(runner, &prepared, &cases, &mut findings);
    findings.assert_agreement(0);
}

/// Notes where a lifted instruction leaves the registers or the memory of its case other
/// than the processor does.
fn compare_with_memory(
    runner: Command,
    prepared: &[(Vec<u8>, Instruction, FunctionIr)],
    cases: &[Case],
    findings: &mut Findings,
) {
    let outcomes = run(runner, cases);
    for ((code, decoded, ir), (case, outcome)) in prepared.iter().zip(cases.iter().zip(outcomes)) {
        if outcome.signal != 0 {
            findings.undefined += 1;
            continue;
        }
        findings.tried += 1;
        let registers: Vec<(RegisterIndex, u64)> = (0..16)
            .filter(|index| usable_register_index(*index))
            .map(|index| (index, case.registers[index as usize]))
            .chain(vector_slots().map(|slot| {
                (
                    slot,
                    case.vectors[vector_word(slot).expect("a vector slot")],
                )
            }))
            .collect();
        let words = |memory: &Option<Vec<u8>>| -> Vec<(u64, u64)> {
            let memory = memory.as_ref().expect("memory");
            (BUFFER..)
                .step_by(8)
                .zip(memory.chunks(8))
                .map(|(address, word)| {
                    (
                        address,
                        u64::from_le_bytes(word.try_into().expect("8 bytes")),
                    )
                })
                .collect()
        };
        let before = words(&case.memory);
        let setup = eval::Setup {
            memory: &before,
            ..setup(&registers)
        };
        if let Some(differ) = state_differences(
            ir,
            &setup,
            &words(&outcome.memory),
            |index| match vector_word(index) {
                Some(word) => outcome.vectors[word],
                None => outcome.registers[index as usize],
            },
            register_name,
            |index, a, b| a == b || index >= vlk_arch::arch::x86::XMM0 && same_float_bits(a, b),
        ) {
            Findings::note(
                &mut findings.registers,
                format!("{:?}", decoded.mnemonic()),
                || format!("{decoded} ({code:02x?})\n{}\n  {differ}", ir.render()),
            );
        }
    }
}

/// Code of `code` with registers, an immediate and a memory operand at rbx chosen by
/// `seed`; none where that is no such instruction.
fn vector_instruction(code: iced_x86::Code, seed: u64) -> Option<(Vec<u8>, Instruction)> {
    use iced_x86::{EncodingKind, MandatoryPrefix, OpCodeTableKind};
    let info = code.op_code();
    let map = match info.table() {
        OpCodeTableKind::T0F => 1,
        OpCodeTableKind::T0F38 => 2,
        OpCodeTableKind::T0F3A => 3,
        _ => return None,
    };
    let prefix = match info.mandatory_prefix() {
        MandatoryPrefix::P66 => 1,
        MandatoryPrefix::PF3 => 2,
        MandatoryPrefix::PF2 => 3,
        _ => 0,
    };
    let mut bytes = Vec::new();
    match info.encoding() {
        EncodingKind::Legacy => {
            bytes.extend([None, Some(0x66), Some(0xf3), Some(0xf2)][prefix]);
            if info.w() == 1 {
                bytes.push(0x48);
            }
            bytes.push(0x0f);
            bytes.extend([None, None, Some(0x38), Some(0x3a)][map]);
        }
        EncodingKind::VEX => {
            // The second source, or the bits that say there is none.
            let source = if hash(seed, 0) & 1 == 0 {
                0x78
            } else {
                0x40 | (hash(seed, 1) as u8 & 7) << 3
            };
            bytes.extend([
                0xc4,
                0xe0 | map as u8,
                (info.w() as u8) << 7 | source | (info.l() as u8) << 2 | prefix as u8,
            ]);
        }
        _ => return None,
    }
    bytes.push(info.op_code() as u8);
    let register = (hash(seed, 2) as u8 & 7) << 3;
    if hash(seed, 3) & 1 == 0 {
        bytes.push(0xc0 | register | hash(seed, 4) as u8 & 7);
    } else {
        bytes.extend([0x40 | register | 3, hash(seed, 4) as u8 & 0x60]);
    }
    bytes.extend((0..4).map(|key| hash(seed, 5 + key) as u8 & 0x7f));
    let decoded = decode(&bytes).filter(|decoded| decoded.code() == code)?;
    bytes.truncate(decoded.len());
    Some((bytes, decoded))
}

/// Every instruction on vector registers in the legacy and VEX encodings that is lifted.
/// One that is lifted with registers must be with an operand in memory too.
#[test]
fn vector_instructions_match_the_processor() {
    let Some(runner) = runner() else {
        vlk_base::skip_test("the x86-64 hardware check: no compiler");
        return;
    };
    let mut info = InstructionInfoFactory::new();
    let mut findings = Findings::default();
    let mut cases = Vec::new();
    let mut prepared = Vec::new();
    let mut only_from_registers = Vec::new();
    for code in iced_x86::Code::values() {
        let forms: Vec<_> = (0..32u64)
            .map(|form| code as u64 * 32 + form)
            .filter_map(|seed| Some((seed, vector_instruction(code, seed)?)))
            .collect();
        // One that reads memory alone names a vector register in its other forms.
        let vector = |register: Register| register.is_xmm() || register.is_ymm();
        if !forms.iter().any(|(_, (_, decoded))| {
            let registers = info.info(decoded).used_registers();
            registers.iter().any(|used| vector(used.register()))
        }) {
            continue;
        }
        // Whether a form was lifted, and whether one was not, by whether it reads memory.
        let (mut taken, mut refused) = ([false; 2], [false; 2]);
        for (seed, (bytes, decoded)) in forms {
            let form = seed % 32;
            let details = info.info(&decoded);
            let registers = details.used_registers();
            // Translation takes the bits of the rounding mode that the processor ignores for
            // a part of it.
            if cfg!(target_arch = "aarch64")
                && decoded.mnemonic() == Mnemonic::Vcvtps2ph
                && decoded.immediate8() > 7
            {
                continue;
            }
            if decoded.is_privileged()
                || !registers
                    .iter()
                    .all(|used| usable_register(used.register()))
                || !details.used_memory().iter().all(|memory| {
                    memory.base() == Register::RBX && memory.index() == Register::None
                })
            {
                continue;
            }
            let Some(ir) = lifted(Isa::X86_64, [bytes.as_slice(), &[0xc3]].concat()) else {
                continue;
            };
            let in_memory = !info.info(&decoded).used_memory().is_empty();
            if let Some(name) = unsupported(&ir) {
                *findings.unsupported.entry(name).or_default() += 1;
                refused[usize::from(in_memory)] = true;
                continue;
            }
            taken[usize::from(in_memory)] = true;
            let mut registers = std::array::from_fn(|index| hash(seed, 0x100 + index as u64));
            registers[3] = BUFFER + 4096;
            // Numbers in one half of the forms, and any bits, zeros among them, in the other.
            let word = |key: u64| match form % 4 {
                0 | 1 => float_bits(seed, key),
                2 => hash(seed, key),
                _ => hash(seed, key) & hash(seed, key + 0x1000).wrapping_mul(0xff),
            };
            let vectors = std::array::from_fn(|index| word(0x200 + index as u64));
            let memory = (0..BUFFER_SIZE as u64 / 8)
                .flat_map(|index| word(0x400 + index).to_le_bytes())
                .collect();
            cases.push(Case {
                code: bytes.clone(),
                registers,
                flags: 0x202,
                vectors,
                memory: Some(memory),
            });
            prepared.push((bytes, decoded, ir));
        }
        if taken[0] && refused[1] && !taken[1] {
            only_from_registers.push(code);
        }
    }
    compare_with_memory(runner, &prepared, &cases, &mut findings);
    assert!(
        only_from_registers.is_empty(),
        "not lifted from memory: {only_from_registers:?}"
    );
    findings.assert_agreement(0);
}

#[test]
fn fixture_simd_flags_and_reverse_strings_match_the_processor() {
    let runner = runner().expect("an x86-64 compiler is required");
    let mut codes = vec![
        vec![0x66, 0x0f, 0x38, 0x00, 0xc1], // pshufb xmm0, xmm1
        vec![0x66, 0x0f, 0x38, 0x00, 0x03], // pshufb xmm0, [rbx]
        vec![0x66, 0x0f, 0x38, 0x17, 0xc1], // ptest xmm0, xmm1
        vec![0xc4, 0xe2, 0x79, 0x17, 0xc1], // vptest xmm0, xmm1
        vec![0xc4, 0xe2, 0x7d, 0x17, 0xc1], // vptest ymm0, ymm1
        vec![0xc4, 0xe2, 0x7d, 0x17, 0x03], // vptest ymm0, [rbx]
        vec![0x66, 0x0f, 0x38, 0x00, 0xc0], // pshufb xmm0, xmm0
    ];
    for lane in 0..4 {
        for source in [0xc1, 0x03] {
            codes.push(vec![0x66, 0x0f, 0x3a, 0x22, source, 0xfc | lane]);
        }
    }
    for (kind, code) in codes.iter_mut().enumerate() {
        code.splice(0..0, [0x48, 0x39, 0xd0]); // cmp rax, rdx
        if cfg!(target_arch = "aarch64") && (2..=5).contains(&kind) {
            // Translation leaves some flags that PTEST specifies as zero
            // unchanged. Compare CF and ZF here; native x86 checks all six.
            code.extend([0x0f, 0x92, 0xc0, 0x0f, 0x94, 0xc1]);
        } else {
            code.extend([0x9f, 0x0f, 0x90, 0xc1]); // lahf; seto cl
        }
    }
    codes.extend([
        // Different-width compares meet at sete al.
        vec![
            0x48, 0x85, 0xd2, 0x74, 5, 0x48, 0x39, 0xd8, 0xeb, 2, 0x39, 0xd8, 0x0f, 0x94, 0xc0,
        ],
        // A variable shift preserves ZF for an effective count of zero.
        vec![0x48, 0x39, 0xd8, 0x48, 0xd3, 0xe0, 0x0f, 0x94, 0xc2],
        vec![0x48, 0x39, 0xd8, 0xd3, 0xe0, 0x0f, 0x94, 0xc2],
        vec![0x48, 0x39, 0xd8, 0x66, 0xd3, 0xe0, 0x0f, 0x94, 0xc2],
        vec![0x48, 0x39, 0xd8, 0xd2, 0xe0, 0x0f, 0x94, 0xc2],
        // Direction set in another block, then restored after the copy.
        vec![0xfd, 0xeb, 0, 0xf3, 0xa4, 0xfc],
        vec![0xfd, 0xeb, 0, 0xf3, 0x48, 0xa5, 0xfc],
        vec![0xfd, 0xeb, 0, 0xf3, 0xaa, 0xfc],
        vec![0xfd, 0xeb, 0, 0xf3, 0xac, 0xfc],
    ]);
    for backward in [false, true] {
        for (wide, prefix) in [
            (false, vec![]),
            (true, vec![0x66]),
            (true, vec![]),
            (true, vec![0x48]),
        ] {
            for opcode in [0xa4, 0xaa, 0xac, 0xa6, 0xae] {
                for repeat in [None, Some(0xf3), Some(0xf2)] {
                    let mut code = vec![0x48, 0x39, 0xd0, if backward { 0xfd } else { 0xfc }];
                    code.extend(repeat);
                    code.extend(&prefix);
                    code.push(opcode + u8::from(wide));
                    code.extend([0xfc, 0x9f, 0x0f, 0x90, 0xc2]);
                    codes.push(code);
                }
            }
        }
    }
    agree_on_cases(runner, &codes);
}

#[test]
fn compare_exchange_writes_the_accumulator_as_the_processor_does() {
    let runner = runner().expect("an x86-64 compiler is required");
    let mut codes = Vec::new();
    // mov [rbx], al/ax/eax/rax, so that the compare succeeds, or not; then
    // cmpxchg [rbx], cl/cx/ecx/rcx, with and without lock.
    for (store, exchange) in [
        (vec![0x88, 0x03], vec![0x0f, 0xb0, 0x0b]),
        (vec![0x66, 0x89, 0x03], vec![0x66, 0x0f, 0xb1, 0x0b]),
        (vec![0x89, 0x03], vec![0x0f, 0xb1, 0x0b]),
        (vec![0x48, 0x89, 0x03], vec![0x48, 0x0f, 0xb1, 0x0b]),
    ] {
        // Translated on an Arm host, a 32-bit compare that succeeds clears
        // the upper half of rax, which an x86-64 processor keeps.
        let translated = cfg!(target_arch = "aarch64") && store == [0x89, 0x03];
        for succeeds in [false, true] {
            if succeeds && translated {
                continue;
            }
            for lock in [false, true] {
                let mut code = if succeeds { store.clone() } else { Vec::new() };
                if lock {
                    code.push(0xf0);
                }
                code.extend(&exchange);
                codes.push(code);
            }
        }
    }
    agree_on_cases(runner, &codes);
}

#[test]
fn vex_scalar_floats_match_the_processor() {
    let runner = runner().expect("an x86-64 compiler is required");
    let mut codes: Vec<Vec<u8>> = vec![
        vec![0xc5, 0xeb, 0x58, 0xcb],             // vaddsd xmm1, xmm2, xmm3
        vec![0xc5, 0xea, 0x58, 0xcb],             // vaddss xmm1, xmm2, xmm3
        vec![0xc5, 0xeb, 0x58, 0xdb],             // vaddsd xmm3, xmm2, xmm3
        vec![0xc5, 0xea, 0x59, 0xd3],             // vmulss xmm2, xmm2, xmm3
        vec![0xc5, 0xeb, 0x5c, 0x0b],             // vsubsd xmm1, xmm2, [rbx]
        vec![0xc5, 0xea, 0x5e, 0xcb],             // vdivss xmm1, xmm2, xmm3
        vec![0xc5, 0xeb, 0x5d, 0xcb],             // vminsd xmm1, xmm2, xmm3
        vec![0xc5, 0xea, 0x5f, 0xcb],             // vmaxss xmm1, xmm2, xmm3
        vec![0xc5, 0xeb, 0x51, 0xcb],             // vsqrtsd xmm1, xmm2, xmm3
        vec![0xc5, 0xeb, 0x2a, 0xc8],             // vcvtsi2sd xmm1, xmm2, eax
        vec![0xc4, 0xe1, 0xea, 0x2a, 0xc8],       // vcvtsi2ss xmm1, xmm2, rax
        vec![0xc5, 0xeb, 0x5a, 0xcb],             // vcvtsd2ss xmm1, xmm2, xmm3
        vec![0xc5, 0xea, 0x5a, 0xcb],             // vcvtss2sd xmm1, xmm2, xmm3
        vec![0xc5, 0xfb, 0x2c, 0xc3],             // vcvttsd2si eax, xmm3
        vec![0xc4, 0xe1, 0xfa, 0x2d, 0xc3],       // vcvtss2si rax, xmm3
        vec![0xc5, 0xfb, 0x2c, 0x03],             // vcvttsd2si eax, [rbx]
        vec![0xc4, 0xe1, 0xfa, 0x2d, 0x03],       // vcvtss2si rax, [rbx]
        vec![0xf2, 0x0f, 0x2c, 0x03],             // cvttsd2si eax, [rbx]
        vec![0xf3, 0x48, 0x0f, 0x2d, 0x03],       // cvtss2si rax, [rbx]
        vec![0xc4, 0xe3, 0x69, 0x0b, 0xcb, 0x01], // vroundsd xmm1, xmm2, xmm3, 1
        vec![0xc5, 0xeb, 0x10, 0xcb],             // vmovsd xmm1, xmm2, xmm3
        vec![0xc5, 0xea, 0x10, 0xcb],             // vmovss xmm1, xmm2, xmm3
        vec![0xc5, 0xfb, 0x10, 0x0b],             // vmovsd xmm1, [rbx]
        vec![0xc5, 0xfa, 0x10, 0x0b],             // vmovss xmm1, [rbx]
        vec![0xc5, 0xfb, 0x11, 0x0b],             // vmovsd [rbx], xmm1
    ];
    for compare in [
        vec![0xc5, 0xf9, 0x2e, 0xcb], // vucomisd xmm1, xmm3
        vec![0xc5, 0xf8, 0x2f, 0xcb], // vcomiss xmm1, xmm3
    ] {
        // lahf; seto cl
        codes.push([compare, vec![0x9f, 0x0f, 0x90, 0xc1]].concat());
    }
    agree_on_cases(runner, &codes);
}

/// `instruction`, then the flags `defined` names, each in a register of its own.
fn with_flags(instruction: Instruction, defined: &[iced_x86::Code]) -> Vec<u8> {
    let mut encoder = iced_x86::Encoder::new(64);
    encoder.encode(&instruction, 0).expect("encodes");
    let flags = [
        Register::R10L,
        Register::R11L,
        Register::R12L,
        Register::R13L,
    ];
    for (code, register) in defined.iter().zip(flags) {
        let set = Instruction::with1(*code, register).expect("setcc");
        encoder.encode(&set, 0).expect("encodes");
    }
    encoder.take_buffer()
}

#[test]
fn bit_manipulation_instructions_match_the_processor() {
    use Register::*;
    use iced_x86::Code::*;
    let runner = runner().expect("an x86-64 compiler is required");
    let with2 = |code, a, b| Instruction::with2(code, a, b).expect("operands");
    let with3 = |code, a, b, c| Instruction::with3(code, a, b, c).expect("operands");
    let all = [Setb_rm8, Sete_rm8, Sets_rm8];
    let mut codes = Vec::new();
    for (wide, narrow, flags) in [
        (
            VEX_Andn_r64_r64_rm64,
            VEX_Andn_r32_r32_rm32,
            &[Setb_rm8, Sete_rm8, Sets_rm8, Setl_rm8][..],
        ),
        (VEX_Pdep_r64_r64_rm64, VEX_Pdep_r32_r32_rm32, &[]),
        (VEX_Pext_r64_r64_rm64, VEX_Pext_r32_r32_rm32, &[]),
        (VEX_Mulx_r64_r64_rm64, VEX_Mulx_r32_r32_rm32, &[]),
    ] {
        codes.push(with_flags(with3(wide, RAX, R8, R9), flags));
        codes.push(with_flags(with3(narrow, R8D, R8D, R9D), flags));
    }
    for (wide, narrow, flags) in [
        (VEX_Bzhi_r64_rm64_r64, VEX_Bzhi_r32_rm32_r32, &all[..]),
        (VEX_Shlx_r64_rm64_r64, VEX_Shlx_r32_rm32_r32, &[]),
        (VEX_Shrx_r64_rm64_r64, VEX_Shrx_r32_rm32_r32, &[]),
        (VEX_Sarx_r64_rm64_r64, VEX_Sarx_r32_rm32_r32, &[]),
        // rcx is below 80 and so asks for no bits; r9 asks for any number.
        (
            VEX_Bextr_r64_rm64_r64,
            VEX_Bextr_r32_rm32_r32,
            &[Setb_rm8, Sete_rm8],
        ),
    ] {
        codes.push(with_flags(with3(wide, RAX, R8, RCX), flags));
        codes.push(with_flags(with3(narrow, R8D, R8D, ECX), flags));
        codes.push(with_flags(with3(wide, RAX, R8, R9), flags));
    }
    for (wide, narrow) in [
        (VEX_Blsi_r64_rm64, VEX_Blsi_r32_rm32),
        (VEX_Blsmsk_r64_rm64, VEX_Blsmsk_r32_rm32),
        (VEX_Blsr_r64_rm64, VEX_Blsr_r32_rm32),
    ] {
        codes.push(with_flags(with2(wide, RAX, R8), &all));
        codes.push(with_flags(with2(wide, RAX, RDX), &all));
        codes.push(with_flags(with2(narrow, EDX, EDX), &all));
    }
    for count in [0, 7, 31] {
        codes.push(with_flags(
            with3_immediate(VEX_Rorx_r64_rm64_imm8, RAX, R8, count),
            &[],
        ));
        codes.push(with_flags(
            with3_immediate(VEX_Rorx_r32_rm32_imm8, EAX, R8D, count),
            &[],
        ));
    }
    codes.extend([
        vec![0x0f, 0x38, 0xf0, 0x03],       // movbe eax, [rbx]
        vec![0x48, 0x0f, 0x38, 0xf1, 0x03], // movbe [rbx], rax
        vec![0x66, 0x0f, 0x38, 0xf0, 0x03], // movbe ax, [rbx]
        vec![0x0f, 0xa3, 0x0b],             // bt [rbx], ecx
        vec![0x48, 0x0f, 0xab, 0x0b],       // bts [rbx], rcx
        vec![0x66, 0x0f, 0xb3, 0x0b],       // btr [rbx], cx
        vec![0x0f, 0xbb, 0x0b],             // btc [rbx], ecx
        vec![0x66, 0x0f, 0xa4, 0xd0, 0x05], // shld ax, dx, 5
        vec![0x66, 0x0f, 0xac, 0xd0, 0x10], // shrd ax, dx, 16
    ]);
    // A bit before the string: neg ecx; bt [rbx], ecx; setb al
    codes.push(vec![0xf7, 0xd9, 0x0f, 0xa3, 0x0b, 0x0f, 0x92, 0xc0]);
    agree_on_cases(runner, &codes);
}

#[test]
fn small_instructions_match_the_processor() {
    let runner = runner().expect("an x86-64 compiler is required");
    let codes = [
        vec![0xd7], // xlatb
        // enter 16, 0; mov rax, rbp; sub rax, rsp; leave
        vec![0xc8, 16, 0, 0, 0x48, 0x89, 0xe8, 0x48, 0x29, 0xe0, 0xc9],
        // cmpxchg8b [rbx]; sete cl
        vec![0x0f, 0xc7, 0x0b, 0x0f, 0x94, 0xc1],
        // mov eax, [rbx]; mov edx, [rbx + 4]; cmpxchg8b [rbx]; sete cl
        vec![
            0x8b, 0x03, 0x8b, 0x53, 4, 0x0f, 0xc7, 0x0b, 0x0f, 0x94, 0xc1,
        ],
        // cmpxchg16b [rbx]; sete cl
        vec![0x48, 0x0f, 0xc7, 0x0b, 0x0f, 0x94, 0xc1],
        // mov rax, [rbx]; mov rdx, [rbx + 8]; cmpxchg16b [rbx]; sete cl
        vec![
            0x48, 0x8b, 0x03, 0x48, 0x8b, 0x53, 8, 0x48, 0x0f, 0xc7, 0x0b, 0x0f, 0x94, 0xc1,
        ],
    ];
    agree_on_cases(runner, &codes);
}

/// Strings of few different elements, many of them zero, with lengths that may be negative
/// or too large, and every flag.
#[test]
fn string_comparisons_match_the_processor() {
    let runner = runner().expect("an x86-64 compiler is required");
    // pcmpgtb xmm1, xmm4; pcmpgtb xmm2, xmm5; pcmpgtb xmm6, xmm3; paddb xmm1, xmm6;
    // paddb xmm2, xmm6; mov eax, ecx; sub eax, 20; lea edx, [rdx * 8 - 3]
    let start = [
        0x66, 0x0f, 0x64, 0xcc, 0x66, 0x0f, 0x64, 0xd5, 0x66, 0x0f, 0x64, 0xf3, 0x66, 0x0f, 0xfc,
        0xce, 0x66, 0x0f, 0xfc, 0xd6, 0x89, 0xc8, 0x83, 0xe8, 20, 0x8d, 0x14, 0xd5, 0xfd, 0xff,
        0xff, 0xff,
    ];
    // setc r8b; sete r9b; sets r10b; seto r11b
    let end = [
        0x41, 0x0f, 0x92, 0xc0, 0x41, 0x0f, 0x94, 0xc1, 0x41, 0x0f, 0x98, 0xc2, 0x41, 0x0f, 0x90,
        0xc3,
    ];
    let codes: Vec<Vec<u8>> = (0..64)
        .map(|index| {
            // The mask or the index, of strings with lengths or that end, in both encodings.
            let opcode = 0x60 + (hash(index, 0) % 4) as u8;
            let immediate = hash(index, 1) as u8 & 0x7f;
            let compare = if hash(index, 2) & 1 == 0 {
                vec![0x66, 0x0f, 0x3a, opcode, 0xca, immediate]
            } else {
                vec![0xc4, 0xe3, 0x79, opcode, 0xca, immediate]
            };
            [&start[..], &compare, &end].concat()
        })
        .collect();
    agree_on_cases(runner, &codes);
}

/// Every instruction with a multimedia register as its destination, from another or from
/// memory, and those that move lanes out of one.
#[test]
fn multimedia_instructions_match_the_processor() {
    use iced_x86::{CpuidFeature, Encoder, MemoryOperand, OpCodeOperandKind};
    let runner = runner().expect("an x86-64 compiler is required");
    // movq mm0, [rbx]; movq mm1, [rbx + 8]
    let start = [0x0f, 0x6f, 0x03, 0x0f, 0x6f, 0x4b, 8];
    // movntq [rbx + 16], mm0; emms
    let end = [0x0f, 0xe7, 0x43, 16, 0x0f, 0x77];
    let whole = |body: &[u8]| [&start[..], body, &end].concat();
    let mut codes = vec![
        whole(&[0x0f, 0x71, 0xd0, 3]),    // psrlw mm0, 3
        whole(&[0x0f, 0x72, 0xe0, 40]),   // psrad mm0, 40
        whole(&[0x0f, 0x73, 0xf0, 17]),   // psllq mm0, 17
        whole(&[0x0f, 0x6e, 0xc1]),       // movd mm0, ecx
        whole(&[0x48, 0x0f, 0x6e, 0xc1]), // movq mm0, rcx
        whole(&[0x0f, 0x7e, 0xc1]),       // movd ecx, mm0
        whole(&[0x48, 0x0f, 0x7e, 0xc1]), // movq rcx, mm0
        whole(&[0x0f, 0xc4, 0xc1, 6]),    // pinsrw mm0, ecx, 6
        whole(&[0x0f, 0xc5, 0xc8, 7]),    // pextrw ecx, mm0, 7
        whole(&[0x0f, 0xd7, 0xc8]),       // pmovmskb ecx, mm0
        whole(&[0xf2, 0x0f, 0xd6, 0xc2]), // movdq2q mm0, xmm2
        whole(&[0xf3, 0x0f, 0xd6, 0xd0]), // movq2dq xmm2, mm0
        whole(&[0x0f, 0x2a, 0xd1]),       // cvtpi2ps xmm2, mm1
        whole(&[0x66, 0x0f, 0x2a, 0x13]), // cvtpi2pd xmm2, [rbx]
    ];
    for code in iced_x86::Code::values() {
        let info = code.op_code();
        let old = [
            CpuidFeature::D3NOW,
            CpuidFeature::D3NOWEXT,
            CpuidFeature::CYRIX_EMMI,
        ];
        if info.op_count() < 2
            || info.op_kind(0) != OpCodeOperandKind::mm_reg
            || info.op_kind(1) != OpCodeOperandKind::mm_or_mem
            || !info.mode64()
            || code
                .cpuid_features()
                .iter()
                .any(|feature| old.contains(feature))
        {
            continue;
        }
        for immediate in
            [0x1b, 5, 11, 16]
                .into_iter()
                .take(if info.op_count() == 3 { 4 } else { 1 })
        {
            let place = MemoryOperand::with_base_displ(Register::RBX, 40);
            let forms = if info.op_count() == 3 {
                [
                    Instruction::with3(code, Register::MM0, Register::MM1, immediate),
                    Instruction::with3(code, Register::MM0, place, immediate),
                ]
            } else {
                [
                    Instruction::with2(code, Register::MM0, Register::MM1),
                    Instruction::with2(code, Register::MM0, place),
                ]
            };
            for instruction in forms {
                let mut encoder = Encoder::new(64);
                let instruction = instruction.expect("operands");
                encoder.encode(&instruction, 0).expect("an encoding");
                codes.push(whole(&encoder.take_buffer()));
            }
        }
    }
    assert!(codes.len() > 130, "{}", codes.len());
    agree_on_cases(runner, &codes);
}

/// An index of ten bits, or of nine and a sign, for each element, and any bits for the
/// signs that choose.
#[test]
fn gathered_elements_match_the_processor() {
    use Register::{RBX, XMM0, XMM1, XMM2, YMM0, YMM1, YMM2};
    use iced_x86::Code::*;
    let runner = runner().expect("an x86-64 compiler is required");
    let mut codes = Vec::new();
    for (code, [to, index, signs], wide) in [
        (VEX_Vpgatherdd_xmm_vm32x_xmm, [XMM0, XMM1, XMM2], false),
        (VEX_Vpgatherdd_ymm_vm32y_ymm, [YMM0, YMM1, YMM2], false),
        (VEX_Vgatherdps_ymm_vm32y_ymm, [YMM0, YMM1, YMM2], false),
        (VEX_Vpgatherdq_xmm_vm32x_xmm, [XMM0, XMM1, XMM2], false),
        (VEX_Vpgatherdq_ymm_vm32x_ymm, [YMM0, XMM1, YMM2], false),
        (VEX_Vgatherdpd_ymm_vm32x_ymm, [YMM0, XMM1, YMM2], false),
        (VEX_Vpgatherqd_xmm_vm64x_xmm, [XMM0, XMM1, XMM2], true),
        (VEX_Vpgatherqd_xmm_vm64y_xmm, [XMM0, YMM1, XMM2], true),
        (VEX_Vgatherqps_xmm_vm64y_xmm, [XMM0, YMM1, XMM2], true),
        (VEX_Vpgatherqq_xmm_vm64x_xmm, [XMM0, XMM1, XMM2], true),
        (VEX_Vpgatherqq_ymm_vm64y_ymm, [YMM0, YMM1, YMM2], true),
        (VEX_Vgatherqpd_ymm_vm64y_ymm, [YMM0, YMM1, YMM2], true),
    ] {
        let (shorter, count) = if wide {
            (VEX_Vpsrlq_ymm_ymm_imm8, 54)
        } else {
            (VEX_Vpsrad_ymm_ymm_imm8, 22)
        };
        let shorter = Instruction::with3(shorter, YMM1, YMM1, count).expect("operands");
        let place = iced_x86::MemoryOperand::with_base_index_scale_displ_size(RBX, index, 2, 8, 1);
        let gather = Instruction::with3(code, to, place, signs).expect("operands");
        let mut encoder = iced_x86::Encoder::new(64);
        for instruction in [shorter, gather] {
            encoder.encode(&instruction, 0).expect("an encoding");
        }
        codes.push(encoder.take_buffer());
    }
    agree_on_cases(runner, &codes);
}

/// The carry and the overflow each carry one sum on, and leave the other alone.
#[test]
fn sums_through_one_flag_carry_as_wide_sums_do() {
    // cmp rcx, rdx; then adcx or adox rax, r8; adcx or adox r9, r10; setc cl; seto dl
    let start = [0x48, 0x39, 0xd1];
    let end = [0x0f, 0x92, 0xc1, 0x0f, 0x90, 0xc2];
    let sums = |prefix: u8| {
        let first = [prefix, 0x49, 0x0f, 0x38, 0xf6, 0xc0];
        let second = [prefix, 0x4d, 0x0f, 0x38, 0xf6, 0xca];
        [&start[..], &first, &second, &end].concat()
    };
    let codes = [sums(0x66), sums(0xf3)];
    for (code, overflow) in codes.iter().zip([false, true]) {
        let ir = lifted(Isa::X86_64, [&code[..], &[0xc3]].concat()).expect("lifted");
        assert!(unsupported(&ir).is_none(), "{}", ir.render());
        for seed in 0..512 {
            let [a, b, low, low_term, high, high_term] =
                [0, 1, 2, 3, 4, 5].map(|key| value(seed, key));
            let flags = [a < b, (a as i64).overflowing_sub(b as i64).1];
            let wide = |low, high| u128::from(high) << 64 | u128::from(low);
            let (sum, first) = wide(low, high).overflowing_add(wide(low_term, high_term));
            let (sum, second) = sum.overflowing_add(flags[usize::from(overflow)].into());
            let mut expected = flags;
            expected[usize::from(overflow)] = first || second;
            let registers = [
                (1, a),
                (2, b),
                (0, low),
                (8, low_term),
                (9, high),
                (10, high_term),
            ];
            let after = eval::registers_after(&ir, &setup(&registers)).expect("interpreted");
            assert_eq!((after[&0], after[&9]), (sum as u64, (sum >> 64) as u64));
            assert_eq!([1, 2].map(|index| after[&index] & 1 != 0), expected);
        }
    }
    if super::avx512::has(iced_x86::CpuidFeature::ADX) {
        agree_on_cases(runner().expect("an x86-64 compiler is required"), &codes);
    } else {
        eprintln!("SKIP the comparison with the processor, which has no ADX");
    }
}

fn with3_immediate(code: iced_x86::Code, a: Register, b: Register, count: u32) -> Instruction {
    Instruction::with3(code, a, b, count).expect("operands")
}

/// Runs each code on many register and memory values, and checks that the
/// lifted code leaves the registers and memory the processor does.
fn agree_on_cases(runner: Command, codes: &[Vec<u8>]) {
    let mut cases = Vec::new();
    let mut kinds = Vec::new();
    for (kind, code) in codes.iter().enumerate() {
        for seed in 0..256 {
            let mut registers = std::array::from_fn(|index| value(seed, index as u64));
            registers[3] = BUFFER + 4096;
            registers[6] = BUFFER + 5000;
            registers[7] = BUFFER + 6000;
            registers[1] = seed % 80;
            registers[2] = seed % 3;
            let mut vectors = std::array::from_fn(|index| hash(seed, index as u64));
            if seed % 4 == 0 {
                vectors.fill(0);
            }
            if seed % 4 == 1 {
                vectors.fill(u64::MAX);
            }
            let memory = (0..BUFFER_SIZE)
                .map(|index| hash(seed, index as u64) as u8)
                .collect();
            kinds.push(kind);
            cases.push(Case {
                code: code.clone(),
                registers,
                vectors,
                flags: 0x202 | (hash(seed, 42) & ARITHMETIC_FLAGS),
                memory: Some(memory),
            });
        }
    }
    let outcomes = run(runner, &cases);
    for ((kind, case), outcome) in kinds.iter().zip(&cases).zip(outcomes) {
        assert_eq!(outcome.signal, 0, "instruction case {kind}");
        let ir = lifted(Isa::X86_64, [case.code.as_slice(), &[0xc3]].concat()).expect("lifted");
        assert!(unsupported(&ir).is_none(), "{}", ir.render());
        let registers: Vec<_> = (0..16)
            .filter(|index| usable_register_index(*index))
            .map(|index| (index, case.registers[index as usize]))
            .chain(vector_slots().map(|index| (index, case.vectors[vector_word(index).unwrap()])))
            .collect();
        let before = case.memory.as_ref().unwrap();
        let words: Vec<_> = before
            .chunks(8)
            .enumerate()
            .map(|(index, bytes)| {
                (
                    BUFFER + index as u64 * 8,
                    u64::from_le_bytes(bytes.try_into().unwrap()),
                )
            })
            .collect();
        let setup = eval::Setup {
            registers: &registers,
            memory: &words,
            step_limit: 3000,
            ..Default::default()
        };
        let (after, memory) = eval::state_after(&ir, &setup).expect("interpreted");
        for (index, initial) in &registers {
            let actual = match vector_word(*index) {
                Some(word) => outcome.vectors[word],
                None => outcome.registers[*index as usize],
            };
            assert_eq!(
                after.get(index).unwrap_or(initial),
                &actual,
                "case {kind}, register {}\n{}",
                register_name(*index),
                ir.render()
            );
        }
        for (offset, actual) in outcome.memory.as_ref().unwrap().iter().enumerate() {
            assert_eq!(
                *memory
                    .get(&(BUFFER + offset as u64))
                    .unwrap_or(&before[offset]),
                *actual,
                "case {kind}, byte {offset}"
            );
        }
    }
}

#[test]
fn explicit_breakpoint_interrupt_matches_the_processor() {
    let runner = runner().expect("an x86-64 compiler is required");
    let cases: Vec<_> = [vec![0xcc], vec![0xcd, 3]]
        .into_iter()
        .map(|code| Case {
            code,
            registers: [0; 16],
            flags: 0x202,
            vectors: [0; 32],
            memory: None,
        })
        .collect();
    for (case, outcome) in cases.iter().zip(run(runner, &cases)) {
        assert_eq!(outcome.signal, 5);
        let ir = lifted(Isa::X86_64, case.code.clone()).expect("lifted");
        assert!(unsupported(&ir).is_none());
        assert!(matches!(
            eval::run(&ir, &super::setup(&[])),
            eval::Outcome::Trap { .. }
        ));
    }
}

/// Halves between integers, numbers around the largest with a fraction, and values that
/// are none.
#[test]
fn frndint_matches_the_processor() {
    let Some(runner) = runner() else {
        vlk_base::skip_test("the x86-64 hardware check: no compiler");
        return;
    };
    // fld tbyte [rbx]; frndint; fstp tbyte [rbx + 32]
    let code = vec![0xdb, 0x2b, 0xd9, 0xfc, 0xdb, 0x7b, 0x20];
    let decoded = decode(&code[2..4]).expect("an instruction");
    let ir = lifted(Isa::X86_64, [code.as_slice(), &[0xc3]].concat()).expect("lifted");
    assert!(unsupported(&ir).is_none(), "{}", ir.render());
    let mut cases = Vec::new();
    let mut prepared = Vec::new();
    for exponent in [
        0, 1, 0x3ffd, 0x3ffe, 0x3fff, 0x4000, 0x4001, 0x403c, 0x403d, 0x403e, 0x7ffe, 0x7fff,
    ] {
        for significand in [
            0,
            1,
            1 << 63,
            (1 << 63) + 1,
            5 << 61,
            3 << 62,
            7 << 61,
            u64::MAX,
        ] {
            for sign in [0, 0x8000] {
                let mut memory = vec![0; BUFFER_SIZE];
                memory[..8].copy_from_slice(&u64::to_le_bytes(significand));
                memory[8..16].copy_from_slice(&u64::to_le_bytes(sign | exponent));
                let mut registers = [0; 16];
                registers[3] = BUFFER;
                cases.push(Case {
                    code: code.clone(),
                    registers,
                    flags: 0x2,
                    vectors: [0; 32],
                    memory: Some(memory),
                });
                prepared.push((code.clone(), decoded, ir.clone()));
            }
        }
    }
    let mut findings = Findings::default();
    compare_with_memory(runner, &prepared, &cases, &mut findings);
    findings.assert_agreement(0);
    assert_eq!(findings.tried, cases.len());
}

/// The remainders whose exponents lie closer than a processor takes in one step, and the
/// scale by a power with a fraction.
#[test]
fn x87_remainders_and_scale_match_the_processor() {
    let Some(runner) = runner() else {
        vlk_base::skip_test("the x86-64 hardware check: no compiler");
        return;
    };
    let mut cases = Vec::new();
    let mut prepared = Vec::new();
    for instruction in [[0xd9, 0xf8], [0xd9, 0xf5], [0xd9, 0xfd]] {
        // fld tbyte [rbx + 16]; fld tbyte [rbx]; the instruction; fstp tbyte [rbx + 32];
        // fstp st(0)
        let code = [
            &[0xdb, 0x6b, 0x10, 0xdb, 0x2b][..],
            &instruction,
            &[0xdb, 0x7b, 0x20, 0xdd, 0xd8],
        ]
        .concat();
        let decoded = decode(&instruction).expect("an instruction");
        let ir = lifted(Isa::X86_64, [code.as_slice(), &[0xc3]].concat()).expect("lifted");
        assert!(unsupported(&ir).is_none(), "{}", ir.render());
        let values = [0x3ffd, 0x3ffe, 0x3fff, 0x4000, 0x4005, 0x401e, 0x7fff]
            .into_iter()
            .flat_map(|exponent| {
                let significands = [1 << 63, (1 << 63) + 1, 5 << 61, 3 << 62, u64::MAX];
                let fields = significands.map(|significand| (significand, exponent));
                fields.into_iter().chain([(0, 0)])
            })
            .flat_map(|(significand, top): (u64, u64)| {
                [0, 0x8000].map(|sign| (significand, sign | top))
            })
            .collect::<Vec<_>>();
        for a in &values {
            for b in &values {
                let mut memory = vec![0; BUFFER_SIZE];
                for (at, word) in [(0, a.0), (8, a.1), (16, b.0), (24, b.1)] {
                    memory[at..at + 8].copy_from_slice(&word.to_le_bytes());
                }
                let mut registers = [0; 16];
                registers[3] = BUFFER;
                cases.push(Case {
                    code: code.clone(),
                    registers,
                    flags: 0x2,
                    vectors: [0; 32],
                    memory: Some(memory),
                });
                prepared.push((code.clone(), decoded, ir.clone()));
            }
        }
    }
    let mut findings = Findings::default();
    compare_with_memory(runner, &prepared, &cases, &mut findings);
    findings.assert_agreement(0);
    assert_eq!(findings.tried, cases.len());
}

/// The instructions that take a value apart, turn it into decimal digits and back, and move
/// the top of the stack, and `fsincos` of values it leaves as they are.
#[test]
fn x87_values_are_taken_apart_and_moved_as_the_processor_does() {
    let Some(runner) = runner() else {
        vlk_base::skip_test("the x86-64 hardware check: no compiler");
        return;
    };
    // fld tbyte [rbx + 16]; fld tbyte [rbx]
    let loads = [0xdb, 0x6b, 0x10, 0xdb, 0x2b];
    // fstp tbyte [rbx + 32]; fstp tbyte [rbx + 48]
    let stores = [0xdb, 0x7b, 0x20, 0xdb, 0x7b, 0x30];
    let unloaded = [0xdd, 0xd8];
    let codes: [Vec<u8>; 5] = [
        // fxtract
        [&loads[..], &[0xd9, 0xf4], &stores, &unloaded].concat(),
        // fbstp [rbx + 64]; fbld [rbx + 64]
        [&loads[..], &[0xdf, 0x73, 0x40, 0xdf, 0x63, 0x40], &stores].concat(),
        // fdecstp; fincstp; fincstp; fdecstp
        [
            &loads[..],
            &[0xd9, 0xf6, 0xd9, 0xf7, 0xd9, 0xf7, 0xd9, 0xf6],
            &stores,
        ]
        .concat(),
        // ffree st(0); fincstp; fld1
        [&loads[..], &[0xdd, 0xc0, 0xd9, 0xf7, 0xd9, 0xe8], &stores].concat(),
        // fsincos, which leaves these two
        [&loads[..], &[0xd9, 0xfb], &stores].concat(),
    ];
    let mut cases = Vec::new();
    let mut prepared = Vec::new();
    for (index, code) in codes.iter().enumerate() {
        let large = index == 4;
        let at = loads.len();
        let decoded = decode(&code[at..]).expect("an instruction");
        let mut ir = lifted(Isa::X86_64, [code.as_slice(), &[0xc3]].concat()).expect("lifted");
        assert!(unsupported(&ir).is_none(), "{}", ir.render());
        if large {
            // Its functions, which have no value here, leave these as they are.
            for stmt in ir.code.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
                if let StmtKind::Assign { value, .. } = &mut stmt.kind
                    && let Expr::Apply { op, args } = value
                    && op.is_approximate()
                {
                    let top = matches!(op, Operation::Extended(ExtendedOp::Top(_)));
                    *value = args[usize::from(top)].clone();
                }
            }
        }
        for exponent in [
            0, 1, 0x3ffd, 0x3ffe, 0x3fff, 0x4005, 0x4038, 0x403a, 0x403b, 0x403e, 0x7ffe, 0x7fff,
        ] {
            if large && !(0x403e..0x7fff).contains(&exponent) {
                continue;
            }
            // The last is the first number of 19 digits, for the exponent 0x403a.
            for significand in [
                0,
                1,
                1 << 63,
                5 << 61,
                3 << 62,
                u64::MAX,
                0xde0b_6b3a_7640_0000,
            ] {
                if large && significand >> 63 == 0 {
                    continue;
                }
                for sign in [0, 0x8000] {
                    let mut memory = vec![0; BUFFER_SIZE];
                    for (at, word) in [
                        (0, significand),
                        (8, sign | exponent),
                        (16, 7 << 61),
                        (24, 0x4001),
                    ] {
                        memory[at..at + 8].copy_from_slice(&u64::to_le_bytes(word));
                    }
                    let mut registers = [0; 16];
                    registers[3] = BUFFER;
                    cases.push(Case {
                        code: code.clone(),
                        registers,
                        flags: 0x2,
                        vectors: [0; 32],
                        memory: Some(memory),
                    });
                    prepared.push((code.clone(), decoded, ir.clone()));
                }
            }
        }
    }
    let mut findings = Findings::default();
    compare_with_memory(runner, &prepared, &cases, &mut findings);
    findings.assert_agreement(0);
    assert_eq!(findings.tried, cases.len());
}

/// The x87 arithmetic with an operand in memory chooses between two NaNs before it
/// makes one quiet, where a load makes its own quiet first.
#[test]
fn x87_arithmetic_chooses_the_nan_the_processor_does() {
    let Some(runner) = runner() else {
        vlk_base::skip_test("the x86-64 hardware check: no compiler");
        return;
    };
    // The top bits of a double's fraction, which a single has too.
    let doubles = [
        1.5f64.to_bits(),
        0,
        f64::INFINITY.to_bits(),
        0x7ff8_0000_0000_0000,
        0xfff8_0000_0000_0000,
        0x7ffc_0000_0000_0000,
        0x7ff4_0000_0000_0000,
        0xfff4_0000_0000_0000,
        0x7ff2_0000_0000_0000,
    ];
    let as_single = |bits: u64| {
        let exponent = match bits >> 52 & 0x7ff {
            0 => 0,
            0x7ff => 0xff,
            exponent => exponent - 1023 + 127,
        };
        bits >> 63 << 31 | exponent << 23 | bits >> 29 & 0x7f_ffff
    };
    let extended = [
        (0xc000_0000_0000_0000, 0x3fff),
        (0xc000_0000_0000_0000, 0x7fff),
        (0xc000_0000_0000_0000, 0xffff),
        (0xd000_0000_0000_0001, 0x7fff),
        (0xa000_0000_0000_0000, 0x7fff),
        (0xb000_0000_0000_0000, 0xffff),
        (1, 0x3fff),
    ];
    let mut cases = Vec::new();
    let mut prepared = Vec::new();
    // fadd, fmul, fsub, fsubr, fdiv and fdivr by the register field of their operand,
    // after `fld` of the same operand where `load` says so.
    for field in [0u8, 1, 4, 5, 6, 7] {
        for (double, load) in [(false, false), (true, false), (false, true), (true, true)] {
            // fld tbyte [rbx]
            let mut code = vec![0xdb, 0x2b];
            let operation = if load {
                // fld [rbx + 16]; the operation on st(1), which it pops into
                code.extend([if double { 0xdd } else { 0xd9 }, 0x43, 0x10]);
                vec![0xde, 0xc0 | field << 3]
            } else {
                vec![if double { 0xdc } else { 0xd8 }, 0x43 | field << 3, 0x10]
            };
            code.extend(&operation);
            // fstp tbyte [rbx + 32]
            code.extend([0xdb, 0x7b, 0x20]);
            let decoded = decode(&operation).expect("an instruction");
            let ir = lifted(Isa::X86_64, [code.as_slice(), &[0xc3]].concat()).expect("lifted");
            assert!(unsupported(&ir).is_none(), "{}", ir.render());
            for (significand, top) in extended {
                for bits in doubles {
                    let operand = if double { bits } else { as_single(bits) };
                    let mut memory = vec![0; BUFFER_SIZE];
                    for (at, word) in [(0, significand), (8, top), (16, operand)] {
                        memory[at..at + 8].copy_from_slice(&u64::to_le_bytes(word));
                    }
                    let mut registers = [0; 16];
                    registers[3] = BUFFER;
                    cases.push(Case {
                        code: code.clone(),
                        registers,
                        flags: 0x2,
                        vectors: [0; 32],
                        memory: Some(memory),
                    });
                    prepared.push((code.clone(), decoded, ir.clone()));
                }
            }
        }
    }
    let mut findings = Findings::default();
    compare_with_memory(runner, &prepared, &cases, &mut findings);
    findings.assert_agreement(0);
    assert_eq!(findings.tried, cases.len());
}

/// The stores of the bytes a mask selects, and the conversions into multimedia registers,
/// after which the x87 stack starts at register 0 and holds them as its significands.
#[test]
fn masked_bytes_and_multimedia_conversions_match_the_processor() {
    let Some(runner) = runner() else {
        vlk_base::skip_test("the x86-64 hardware check: no compiler");
        return;
    };
    // pcmpeqd xmm2, xmm2; cvtdq2ps xmm2, xmm2; cvtps2pi mm1, xmm2: all ones
    let ones = [0x66, 0x0f, 0x76, 0xd2, 0x0f, 0x5b, 0xd2, 0x0f, 0x2d, 0xca];
    let maskmovq = [0x0f, 0xf7, 0xc1]; // mm0, mm1
    let mut codes = vec![
        vec![0x66, 0x0f, 0xf7, 0xca], // maskmovdqu xmm1, xmm2
        vec![0xc5, 0xf9, 0xf7, 0xca], // vmaskmovdqu xmm1, xmm2
        [&ones[..], &[0x66, 0x0f, 0x2d, 0xc1], &maskmovq].concat(), // cvtpd2pi mm0, xmm1
        [&ones[..], &[0x66, 0x0f, 0x2c, 0x03], &maskmovq].concat(), // cvttpd2pi mm0, [rbx]
        [&ones[..], &[0x0f, 0x2d, 0xc1], &maskmovq].concat(), // cvtps2pi mm0, xmm1
        [&ones[..], &[0x0f, 0x2c, 0x03], &maskmovq].concat(), // cvttps2pi mm0, [rbx]
        // cvtdq2ps xmm1, xmm1; cvtdq2ps xmm2, xmm2; cvtps2pi mm0, xmm1;
        // cvttps2pi mm1, xmm2; maskmovq mm0, mm1
        vec![
            0x0f, 0x5b, 0xc9, 0x0f, 0x5b, 0xd2, 0x0f, 0x2d, 0xc1, 0x0f, 0x2c, 0xca, 0x0f, 0xf7,
            0xc1,
        ],
        // fldz; emms; cvtps2pi mm0, xmm1; the same in mm1; maskmovq mm0, mm1; emms;
        // fld1; fstp tbyte [rbx]
        [
            &[0xd9, 0xee, 0x0f, 0x77, 0x0f, 0x2d, 0xc1, 0x0f, 0x2d, 0xc9][..],
            &maskmovq,
            &[0x0f, 0x77, 0xd9, 0xe8, 0xdb, 0x3b],
        ]
        .concat(),
    ];
    // Only the processor itself is sure to keep them in the x87 registers.
    if cfg!(target_arch = "x86_64") {
        // fstp tbyte [rbx]
        let store = [0xdb, 0x3b];
        codes.push([&[0x66, 0x0f, 0x2d, 0xc1], &store[..]].concat()); // cvtpd2pi mm0, xmm1
        // cvttps2pi mm2, [rbx]; fstp st(0) twice
        codes.push([&[0x0f, 0x2c, 0x13, 0xdd, 0xd8, 0xdd, 0xd8], &store[..]].concat());
    }
    agree_on_cases(runner, &codes);
}
