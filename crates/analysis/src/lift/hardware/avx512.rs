//! Every VEX and EVEX form on registers or memory that lifts, run on an AVX-512 processor
//! (`avx512.c`) and as lifted code, with random registers, opmask and immediate: the VEX
//! ones for the bits they clear above their own. Elsewhere the comparison does not run
//! and says so.

use std::collections::BTreeMap;
use std::io::Write as _;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use vlk_arch::arch::RegisterIndex;

use iced_x86::{
    Code, CpuidFeature, Encoder, EncodingKind, Instruction, OpCodeOperandKind, OpKind, Register,
    RoundingControl,
};

use super::{Findings, float_bits, same_float_bits, state_differences, unsupported, value};
use vlk_arch::arch::x86::{K0, vector_part, vector_slot};
use vlk_base::target::Isa;
use vlk_eval::eval::hash;

const SLOTS_PER_VECTOR: usize = 8;
const REGISTER_WORDS: usize = 16 + 1 + 32 * SLOTS_PER_VECTOR + 8;
/// The words at `BUFFER`: an operand of up to 64 bytes and as many on either side.
const MEMORY_WORDS: usize = 24;
const STATE_WORDS: usize = REGISTER_WORDS + MEMORY_WORDS;
const BUFFER: u64 = 0x6000_0000_0000;

struct Case {
    code: Vec<u8>,
    instruction: Instruction,
    registers: Vec<(RegisterIndex, u64)>,
    memory: Vec<(u64, u64)>,
    ir: vlk_ir::ir::FunctionIr,
}

impl Case {
    fn setup(&self) -> vlk_eval::eval::Setup<'_> {
        vlk_eval::eval::Setup {
            memory: &self.memory,
            ..super::setup(&self.registers)
        }
    }
}

/// The general registers a case may use: the runner keeps the stack in rsp
/// and its state pointer in r15.
const GENERAL: [Register; 14] = [
    Register::RAX,
    Register::RCX,
    Register::RDX,
    Register::RBX,
    Register::RBP,
    Register::RSI,
    Register::RDI,
    Register::R8,
    Register::R9,
    Register::R10,
    Register::R11,
    Register::R12,
    Register::R13,
    Register::R14,
];

pub(super) fn has(feature: CpuidFeature) -> bool {
    #[cfg(target_arch = "x86_64")]
    {
        match feature {
            CpuidFeature::AVX => std::arch::is_x86_feature_detected!("avx"),
            CpuidFeature::AVX2 => std::arch::is_x86_feature_detected!("avx2"),
            CpuidFeature::ADX => std::arch::is_x86_feature_detected!("adx"),
            CpuidFeature::AVX512F => std::arch::is_x86_feature_detected!("avx512f"),
            CpuidFeature::AVX512BW => std::arch::is_x86_feature_detected!("avx512bw"),
            CpuidFeature::AVX512DQ => std::arch::is_x86_feature_detected!("avx512dq"),
            CpuidFeature::AVX512VL => std::arch::is_x86_feature_detected!("avx512vl"),
            CpuidFeature::AVX512_FP16 => std::arch::is_x86_feature_detected!("avx512fp16"),
            CpuidFeature::AVX512_BF16 => std::arch::is_x86_feature_detected!("avx512bf16"),
            CpuidFeature::AVX_NE_CONVERT => std::arch::is_x86_feature_detected!("avxneconvert"),
            CpuidFeature::AVX512_VBMI => std::arch::is_x86_feature_detected!("avx512vbmi"),
            CpuidFeature::AVX512_VBMI2 => std::arch::is_x86_feature_detected!("avx512vbmi2"),
            CpuidFeature::AVX512_BITALG => std::arch::is_x86_feature_detected!("avx512bitalg"),
            CpuidFeature::AVX512_VPOPCNTDQ => {
                std::arch::is_x86_feature_detected!("avx512vpopcntdq")
            }
            CpuidFeature::AVX512CD => std::arch::is_x86_feature_detected!("avx512cd"),
            CpuidFeature::AVX512_IFMA => std::arch::is_x86_feature_detected!("avx512ifma"),
            CpuidFeature::AVX512_VNNI => std::arch::is_x86_feature_detected!("avx512vnni"),
            CpuidFeature::AVX_IFMA => std::arch::is_x86_feature_detected!("avxifma"),
            CpuidFeature::AVX_VNNI => std::arch::is_x86_feature_detected!("avxvnni"),
            CpuidFeature::AVX_VNNI_INT8 => std::arch::is_x86_feature_detected!("avxvnniint8"),
            CpuidFeature::AVX_VNNI_INT16 => std::arch::is_x86_feature_detected!("avxvnniint16"),
            CpuidFeature::BMI1 => std::arch::is_x86_feature_detected!("bmi1"),
            CpuidFeature::BMI2 => std::arch::is_x86_feature_detected!("bmi2"),
            CpuidFeature::FMA => std::arch::is_x86_feature_detected!("fma"),
            CpuidFeature::F16C => std::arch::is_x86_feature_detected!("f16c"),
            CpuidFeature::AES => std::arch::is_x86_feature_detected!("aes"),
            CpuidFeature::PCLMULQDQ => std::arch::is_x86_feature_detected!("pclmulqdq"),
            CpuidFeature::VPCLMULQDQ => std::arch::is_x86_feature_detected!("vpclmulqdq"),
            CpuidFeature::VAES => std::arch::is_x86_feature_detected!("vaes"),
            CpuidFeature::GFNI => std::arch::is_x86_feature_detected!("gfni"),
            _ => false,
        }
    }
    #[cfg(not(target_arch = "x86_64"))]
    {
        let _ = feature;
        false
    }
}

fn operand(kind: OpCodeOperandKind, evex: bool, pick: u64) -> Option<Register> {
    use OpCodeOperandKind as K;
    let vectors = if evex { 32 } else { 16 };
    let number = (pick % vectors) as u32;
    let nth = |first: Register| -> Register {
        iced_x86::Register::values()
            .nth(first as usize + number as usize)
            .expect("a register")
    };
    Some(match kind {
        K::zmm_reg | K::zmm_rm | K::zmm_or_mem | K::zmm_vvvv => nth(Register::ZMM0),
        K::ymm_reg | K::ymm_rm | K::ymm_or_mem | K::ymm_vvvv => nth(Register::YMM0),
        K::xmm_reg | K::xmm_rm | K::xmm_or_mem | K::xmm_vvvv => nth(Register::XMM0),
        K::k_reg | K::k_rm | K::k_or_mem | K::k_vvvv => iced_x86::Register::values()
            .nth(Register::K0 as usize + (pick % 8) as usize)
            .expect("a mask register"),
        K::r32_reg | K::r32_rm | K::r32_or_mem | K::r32_vvvv => {
            GENERAL[(pick % 14) as usize].full_register32()
        }
        K::r64_reg | K::r64_rm | K::r64_or_mem | K::r64_vvvv => GENERAL[(pick % 14) as usize],
        _ => return None,
    })
}

const ROUNDINGS: [RoundingControl; 4] = [
    RoundingControl::RoundToNearest,
    RoundingControl::RoundDown,
    RoundingControl::RoundUp,
    RoundingControl::RoundTowardZero,
];

fn or_memory(kind: OpCodeOperandKind) -> bool {
    use OpCodeOperandKind as K;
    matches!(
        kind,
        K::zmm_or_mem | K::ymm_or_mem | K::xmm_or_mem | K::k_or_mem | K::r32_or_mem | K::r64_or_mem
    )
}

fn build(code: Code, seed: u64) -> Option<Instruction> {
    let info = code.op_code();
    let evex = info.encoding() == EncodingKind::EVEX;
    if !matches!(info.encoding(), EncodingKind::EVEX | EncodingKind::VEX) {
        return None;
    }
    let mut instruction = Instruction::default();
    instruction.set_code(code);
    let in_memory = hash(seed, 4).is_multiple_of(2);
    for index in 0..info.op_count() {
        let kind = info.op_kind(index);
        if kind == OpCodeOperandKind::imm8 {
            instruction.set_op_kind(index, OpKind::Immediate8);
            instruction.set_immediate8(hash(seed, 100 + u64::from(index)) as u8);
            continue;
        }
        if kind == OpCodeOperandKind::mem || in_memory && or_memory(kind) {
            instruction.set_op_kind(index, OpKind::Memory);
            instruction.set_memory_base(Register::RBX);
            // A multiple of every operand's size, so EVEX shortens it.
            instruction.set_memory_displacement64((hash(seed, 5) % 3 * 64).wrapping_sub(64));
            instruction.set_memory_displ_size(1);
            instruction.set_is_broadcast(info.can_broadcast() && hash(seed, 6).is_multiple_of(2));
            continue;
        }
        let register = operand(kind, evex, hash(seed, 10 + u64::from(index)))?;
        instruction.set_op_kind(index, OpKind::Register);
        instruction.set_op_register(index, register);
    }
    let written = instruction.op0_register();
    if info.requires_unique_dest_reg_num()
        && (1..info.op_count()).any(|index| instruction.op_register(index) == written)
    {
        return None;
    }
    if info.can_use_op_mask_register() && !hash(seed, 1).is_multiple_of(3) {
        let mask = iced_x86::Register::values()
            .nth(Register::K1 as usize + (hash(seed, 2) % 7) as usize)
            .expect("a mask register");
        instruction.set_op_mask(mask);
        instruction.set_zeroing_masking(
            info.can_use_zeroing_masking()
                && instruction.op0_kind() == OpKind::Register
                && hash(seed, 3).is_multiple_of(2),
        );
    } else if info.require_op_mask_register() {
        return None;
    }
    let on_registers = instruction.op_kinds().all(|kind| kind != OpKind::Memory);
    if on_registers && hash(seed, 7).is_multiple_of(2) {
        if info.can_use_rounding_control() {
            instruction.set_rounding_control(ROUNDINGS[(hash(seed, 8) % 4) as usize]);
        } else if info.can_suppress_all_exceptions() {
            instruction.set_suppress_all_exceptions(true);
        }
    }
    instruction
        .cpuid_features()
        .iter()
        .all(|feature| *feature != CpuidFeature::KNC)
        .then_some(instruction)
}

/// Whether every case of a form, without an opmask or under one, lifted: those on
/// registers alone and those with an operand in memory.
type Lifted = BTreeMap<(Code, bool), [Option<bool>; 2]>;

/// The cases: each form that lifts, several times, and what did. An instruction that
/// defines every flag is followed by ones that store them.
fn cases() -> (Vec<Case>, Lifted) {
    let mut cases = Vec::new();
    let mut forms = Lifted::new();
    let mut seed = 0;
    for code in Code::values() {
        for _ in 0..24 {
            seed += 1;
            let Some(instruction) = build(code, seed) else {
                continue;
            };
            let mut encoder = Encoder::new(64);
            if encoder.encode(&instruction, 0).is_err() {
                continue;
            }
            let mut bytes = encoder.take_buffer();
            if instruction.rflags_modified() != 0 && instruction.rflags_undefined() == 0 {
                // sete al; setb cl; sets dl; seto bl; setp sil
                bytes.extend([
                    0x0f, 0x94, 0xc0, 0x0f, 0x92, 0xc1, 0x0f, 0x98, 0xc2, 0x0f, 0x90, 0xc3, 0x40,
                    0x0f, 0x9a, 0xc6,
                ]);
            }
            let mut registers: Vec<(RegisterIndex, u64)> = (0..16)
                .filter(|index| !matches!(index, 4 | 15))
                .map(|index| (index, value(seed, u64::from(index))))
                .collect();
            let in_memory = instruction.op_kinds().any(|kind| kind == OpKind::Memory);
            if in_memory {
                registers
                    .iter_mut()
                    .filter(|(index, _)| *index == 3)
                    .for_each(|(_, value)| *value = BUFFER + 64);
            }
            for number in 0..32 {
                for part in 0..SLOTS_PER_VECTOR as RegisterIndex {
                    let slot = vector_slot(number, part).expect("a vector slot");
                    registers.push((slot, float_bits(seed, 1000 + u64::from(slot))));
                }
            }
            for mask in 0..8 {
                registers.push((K0 + mask, hash(seed, 2000 + u64::from(mask))));
            }
            let memory = (0..MEMORY_WORDS as u64)
                .map(|word| (BUFFER + word * 8, float_bits(seed, 3000 + word)))
                .collect();
            let ir = lifted(Isa::X86_64, [bytes.as_slice(), &[0xc3]].concat())
                .filter(|ir| unsupported(ir).is_none());
            let lifts = &mut forms.entry((code, instruction.has_op_mask())).or_default()
                [usize::from(in_memory)];
            *lifts = Some(lifts.unwrap_or(true) && ir.is_some());
            let Some(ir) = ir else {
                continue;
            };
            cases.push(Case {
                code: bytes,
                instruction,
                registers,
                memory,
                ir,
            });
        }
    }
    (cases, forms)
}

/// The lift that keeps every effect on the vector registers: the one
/// decompiling uses drops a clearing of the wide slots no caller relies on.
pub(super) fn lifted(isa: Isa, code: Vec<u8>) -> Option<vlk_ir::ir::FunctionIr> {
    let len = code.len() as u64;
    let program =
        vlk_program::program::Program::new(vlk_loader::loader::Image::from_code(isa, 0, code));
    let mut ir = vlk_ir::ir::FunctionIr::single_block(isa, Vec::new());
    *ir.code.blocks =
        crate::lift::lift_for_execution(&program, 0, len, &rustc_hash::FxHashSet::default())
            .ok()?;
    Some(ir)
}

fn state(case: &Case) -> Vec<u64> {
    let mut words = vec![0; STATE_WORDS];
    words[16] = 0x2;
    for (index, value) in &case.registers {
        words[word(*index)] = *value;
    }
    for (word, (_, value)) in words[REGISTER_WORDS..].iter_mut().zip(&case.memory) {
        *word = *value;
    }
    words
}

fn word(index: RegisterIndex) -> usize {
    if index < 16 {
        return index as usize;
    }
    if index >= K0 {
        return 17 + 32 * SLOTS_PER_VECTOR + (index - K0) as usize;
    }
    let (number, part) = vector_part(index).expect("a vector slot");
    17 + number as usize * SLOTS_PER_VECTOR + part as usize
}

fn runner() -> Option<PathBuf> {
    let root = PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."));
    let dir = root.join("target/hardware");
    std::fs::create_dir_all(&dir).ok()?;
    let binary = dir.join("avx512_runner");
    let partial = dir.join(format!("avx512_runner.{}", std::process::id()));
    let compiled = Command::new("cc")
        .arg("-O1")
        .arg("-o")
        .arg(&partial)
        .arg(root.join("crates/analysis/src/lift/hardware/avx512.c"))
        .status()
        .is_ok_and(|status| status.success());
    if !compiled || std::fs::rename(&partial, &binary).is_err() {
        std::fs::remove_file(&partial).ok();
        return None;
    }
    Some(binary)
}

fn run(runner: PathBuf, cases: &[Case]) -> Vec<(Vec<u64>, u8)> {
    let mut input = Vec::new();
    for case in cases {
        input.extend((case.code.len() as u32).to_le_bytes());
        input.extend(&case.code);
        for word in state(case) {
            input.extend(word.to_le_bytes());
        }
    }
    let mut child = Command::new(runner)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("starting the AVX-512 runner");
    let mut stdin = child.stdin.take().expect("runner input");
    let writer = std::thread::spawn(move || stdin.write_all(&input));
    let output = child
        .wait_with_output()
        .expect("running the AVX-512 runner");
    writer.join().expect("writer").expect("writing cases");
    assert!(output.status.success(), "the AVX-512 runner failed");
    let size = STATE_WORDS * 8 + 1;
    assert_eq!(output.stdout.len(), size * cases.len());
    output
        .stdout
        .chunks(size)
        .map(|chunk| {
            let words = chunk[..size - 1]
                .chunks(8)
                .map(|word| u64::from_le_bytes(word.try_into().expect("8 bytes")))
                .collect();
            (words, chunk[size - 1])
        })
        .collect()
}

/// Whether the two singles of each value are the same, any two NaNs alike.
fn singles(a: u64, b: u64) -> bool {
    [0, 32].into_iter().all(|shift| {
        let [a, b] = [a, b].map(|value| (value >> shift) as u32);
        a == b || f32::from_bits(a).is_nan() && f32::from_bits(b).is_nan()
    })
}

#[test]
fn avx512_instructions_match_the_processor() {
    if !has(CpuidFeature::AVX512F) {
        // No tool that CI could install, so not `skip_test`.
        eprintln!("SKIP the comparison of AVX-512 instructions: this processor has none");
        return;
    }
    let Some(runner) = runner() else {
        vlk_base::skip_test("no compiler for the AVX-512 runner; the comparison did not run");
        return;
    };
    let mut findings = Findings::default();
    let features = |case: &Case| case.instruction.cpuid_features();
    let (prepared, lacking): (Vec<_>, Vec<_>) = cases()
        .0
        .into_iter()
        .partition(|case| features(case).iter().all(|feature| has(*feature)));
    // How many cases of each instruction set ran, and how many there are.
    let mut sets: BTreeMap<String, (usize, usize)> = BTreeMap::new();
    for case in prepared.iter().chain(&lacking) {
        sets.entry(format!("{:?}", features(case))).or_default().1 += 1;
    }
    let outcomes = run(runner, &prepared);
    for (case, (after, signal)) in prepared.iter().zip(outcomes) {
        if signal != 0 {
            findings.undefined += 1;
            continue;
        }
        findings.tried += 1;
        sets.entry(format!("{:?}", features(case))).or_default().0 += 1;
        let memory: Vec<(u64, u64)> = case
            .memory
            .iter()
            .zip(&after[REGISTER_WORDS..])
            .map(|((address, _), word)| (*address, *word))
            .collect();
        if let Some(differ) = state_differences(
            &case.ir,
            &case.setup(),
            &memory,
            |index| after[word(index)],
            |index| vlk_ir::ir::reg_name(Isa::X86_64, index, 64),
            |index, a, b| {
                a == b || vector_part(index).is_some() && (same_float_bits(a, b) || singles(a, b))
            },
        ) {
            let kind = format!("{:?}", case.instruction.code());
            Findings::note(&mut findings.registers, kind, || {
                format!("{}: {}", case.instruction, differ.replace("\n  ", "; "))
            });
        }
    }
    for (set, (ran, all)) in sets {
        if ran == 0 {
            eprintln!("SKIP the comparison of {all} cases of {set}: none runs on this processor");
        } else {
            eprintln!("{set}: {ran} of {all} cases ran");
        }
    }
    findings.assert_agreement(0);
    assert!(findings.tried > 1000, "only {} cases ran", findings.tried);
}

/// Every form the comparison builds runs as lifted code, on any machine: the comparison
/// itself needs a processor with AVX-512.
#[test]
fn compared_avx512_forms_lift() {
    let (cases, lifted) = cases();
    let mut forms = std::collections::BTreeSet::new();
    for case in &cases {
        vlk_eval::eval::registers_after(&case.ir, &case.setup())
            .unwrap_or_else(|error| panic!("{}: {error}", case.instruction));
        forms.insert(format!("{:?}", case.instruction.code()));
    }
    assert!(forms.len() > 1000, "{} forms: {forms:?}", forms.len());
    let only_from_registers: Vec<_> = lifted
        .iter()
        .filter(|(_, lifts)| **lifts == [Some(true), Some(false)])
        .map(|(form, _)| form)
        .collect();
    assert!(
        only_from_registers.is_empty(),
        "not lifted from memory: {only_from_registers:?}"
    );
}

/// Under a mask an operand in memory is read lane by lane, or as a whole by the
/// instructions that fault on it whatever the opmask.
#[test]
fn a_mask_selects_what_is_read_and_written() {
    use Register::{K1, K2, RBX, XMM0, XMM1, YMM0, YMM1, ZMM0, ZMM1};
    use iced_x86::MemoryOperand;
    let place = || MemoryOperand::with_base(RBX);
    let broadcast = MemoryOperand::new(RBX, Register::None, 1, 0, 0, true, Register::None);
    let three = |code, place| Instruction::with3(code, ZMM0, ZMM1, place);
    for (instruction, whole) in [
        (
            three(Code::EVEX_Vpaddd_zmm_k1z_zmm_zmmm512b32, place()),
            false,
        ),
        (
            three(Code::EVEX_Vpaddd_zmm_k1z_zmm_zmmm512b32, broadcast),
            false,
        ),
        (three(Code::EVEX_Vpshufb_zmm_k1z_zmm_zmmm512, place()), true),
        (
            Instruction::with2(Code::EVEX_Vmovdqu8_zmm_k1z_zmmm512, ZMM0, place()),
            false,
        ),
        (
            Instruction::with2(Code::EVEX_Vmovdqu8_zmmm512_k1z_zmm, place(), ZMM0),
            false,
        ),
        (
            Instruction::with2(Code::EVEX_Vpbroadcastb_zmm_k1z_xmmm8, ZMM0, place()),
            false,
        ),
        (
            Instruction::with3(Code::EVEX_Vpslld_zmm_k1z_zmmm512b32_imm8, ZMM0, place(), 3),
            false,
        ),
        (
            Instruction::with3(Code::EVEX_Vpsllw_zmm_k1z_zmmm512_imm8, ZMM0, place(), 3),
            true,
        ),
        (
            Instruction::with2(Code::EVEX_Vpcompressd_zmmm512_k1z_zmm, place(), ZMM0),
            false,
        ),
        (
            Instruction::with2(Code::EVEX_Vpcompressb_zmmm512_k1z_zmm, place(), ZMM0),
            false,
        ),
        (
            Instruction::with2(Code::EVEX_Vpexpandd_zmm_k1z_zmmm512, ZMM0, place()),
            false,
        ),
        (
            Instruction::with2(Code::EVEX_Vpexpandb_zmm_k1z_zmmm512, ZMM0, place()),
            false,
        ),
        (
            Instruction::with3(Code::EVEX_Vaddss_xmm_k1z_xmm_xmmm32_er, XMM0, XMM1, place()),
            false,
        ),
        (
            Instruction::with2(Code::EVEX_Vmovss_xmm_k1z_m32, XMM0, place()),
            false,
        ),
        (
            Instruction::with2(Code::EVEX_Vmovss_m32_k1_xmm, place(), XMM0),
            false,
        ),
        (
            Instruction::with4(
                Code::EVEX_Vcmppd_kr_k1_zmm_zmmm512b64_imm8_sae,
                K2,
                ZMM0,
                place(),
                1,
            ),
            false,
        ),
        (
            Instruction::with3(Code::EVEX_Vfpclassps_kr_k1_zmmm512b32_imm8, K2, place(), 1),
            false,
        ),
        (
            Instruction::with3(Code::VEX_Vpmaskmovd_ymm_ymm_m256, YMM0, YMM1, place()),
            false,
        ),
        (
            Instruction::with3(Code::VEX_Vmaskmovpd_m128_xmm_xmm, place(), XMM1, XMM0),
            false,
        ),
    ] {
        let mut instruction = instruction.expect("an instruction");
        if instruction.code().op_code().can_use_op_mask_register() {
            instruction = with_mask(instruction, K1, false);
        }
        let mut encoder = Encoder::new(64);
        encoder.encode(&instruction, 0).expect("encodable");
        let ir = lifted(Isa::X86_64, [encoder.take_buffer(), vec![0xc3]].concat()).expect("lifted");
        assert!(unsupported(&ir).is_none(), "{}", ir.render());
        let stmts = || ir.code.blocks.iter().flat_map(|block| &block.stmts);
        let plain = stmts().any(|stmt| {
            matches!(stmt.kind, vlk_ir::ir::StmtKind::Store { .. })
                || !matches!(stmt.kind, vlk_ir::ir::StmtKind::Ret { .. })
                    && stmt
                        .operands()
                        .into_iter()
                        .any(vlk_ir::ir::visit::reads_memory)
        });
        let masked = stmts().any(|stmt| stmt.machine_memory().is_some());
        assert_eq!(
            (plain, masked),
            (whole, !whole),
            "{instruction}: {}",
            ir.render()
        );
    }
}

pub(super) fn run_lifted(
    instructions: &[Instruction],
    registers: &[(RegisterIndex, u64)],
) -> rustc_hash::FxHashMap<RegisterIndex, u64> {
    let mut encoder = Encoder::new(64);
    for instruction in instructions {
        encoder
            .encode(instruction, 0)
            .expect("an encodable instruction");
    }
    let mut code = encoder.take_buffer();
    code.push(0xc3);
    let ir = lifted(Isa::X86_64, code).expect("lifted");
    assert!(unsupported(&ir).is_none(), "{}", ir.render());
    let mut after: rustc_hash::FxHashMap<RegisterIndex, u64> = registers.iter().copied().collect();
    after.extend(vlk_eval::eval::registers_after(&ir, &super::setup(registers)).expect("runs"));
    after
}

pub(super) fn zmm(number: RegisterIndex, parts: [u64; 8]) -> Vec<(RegisterIndex, u64)> {
    (0..8)
        .map(|part| {
            (
                vector_slot(number, part).expect("a slot"),
                parts[part as usize],
            )
        })
        .collect()
}

pub(super) fn slots(
    after: &rustc_hash::FxHashMap<RegisterIndex, u64>,
    number: RegisterIndex,
) -> [u64; 8] {
    std::array::from_fn(|part| after[&vector_slot(number, part as RegisterIndex).expect("a slot")])
}

fn bytes(f: impl Fn(u64) -> u64) -> [u64; 8] {
    std::array::from_fn(|part| {
        (0..8).fold(0, |slot, byte| {
            slot | (f(part as u64 * 8 + byte) & 0xff) << (8 * byte)
        })
    })
}

pub(super) fn with_mask(
    mut instruction: Instruction,
    mask: Register,
    zeroing: bool,
) -> Instruction {
    instruction.set_op_mask(mask);
    instruction.set_zeroing_masking(zeroing);
    instruction
}

/// Results worked out from the instruction set reference, for the forms
/// whose comparison with a processor needs AVX-512.
#[test]
fn avx512_forms_give_the_documented_results() {
    const MASK0: RegisterIndex = vlk_arch::arch::x86::K0;
    use Register::*;
    let i3 = |code, a, b, c| Instruction::with3(code, a, b, c).expect("an instruction");
    let mut registers = zmm(1, bytes(|i| 63 - i));
    registers.extend(zmm(2, bytes(|i| i)));
    let after = run_lifted(
        &[i3(Code::EVEX_Vpermb_zmm_k1z_zmm_zmmm512, ZMM0, ZMM1, ZMM2)],
        &registers,
    );
    assert_eq!(slots(&after, 0), bytes(|i| 63 - i));
    // Two tables of 64 bytes, the indices in the destination.
    let mut registers = zmm(1, bytes(|i| 127 - i));
    registers.extend(zmm(2, bytes(|i| i)));
    registers.extend(zmm(3, bytes(|i| 64 + i)));
    let after = run_lifted(
        &[i3(
            Code::EVEX_Vpermi2b_zmm_k1z_zmm_zmmm512,
            ZMM1,
            ZMM2,
            ZMM3,
        )],
        &registers,
    );
    assert_eq!(slots(&after, 1), bytes(|i| 127 - i));
    // The same with the table's low half in the destination.
    let mut registers = zmm(16, bytes(|i| i + 1));
    registers.extend(zmm(17, bytes(|i| 127 - i)));
    registers.extend(zmm(18, bytes(|i| 64 + i)));
    let after = run_lifted(
        &[i3(
            Code::EVEX_Vpermt2b_zmm_k1z_zmm_zmmm512,
            ZMM16,
            ZMM17,
            ZMM18,
        )],
        &registers,
    );
    assert_eq!(
        slots(&after, 16),
        bytes(|i| if i == 0 { 127 } else { 127 - i })
    );
    // The identity matrix, the bit-reversing one, and the identity with
    // every bit flipped by the constant.
    let source = bytes(|i| i * 37 + 5);
    for (matrix, constant, expected) in [
        (0x0102_0408_1020_4080u64, 0u32, bytes(|i| i * 37 + 5)),
        (
            0x8040_2010_0804_0201,
            0,
            bytes(|i| u64::from(((i * 37 + 5) as u8).reverse_bits())),
        ),
        (0x0102_0408_1020_4080, 0xff, bytes(|i| !(i * 37 + 5))),
    ] {
        let mut registers = zmm(1, source);
        registers.extend(zmm(2, [matrix; 8]));
        let instruction = Instruction::with4(
            Code::EVEX_Vgf2p8affineqb_zmm_k1z_zmm_zmmm512b64_imm8,
            ZMM0,
            ZMM1,
            ZMM2,
            constant,
        )
        .expect("an instruction");
        let after = run_lifted(&[instruction], &registers);
        assert_eq!(slots(&after, 0), expected, "{matrix:#x} {constant:#x}");
    }
    // Compressing the slots k1 selects, zeroing or merging the rest.
    let source = [10, 11, 12, 13, 14, 15, 16, 17];
    for zeroing in [true, false] {
        let mut registers = zmm(1, source);
        registers.extend(zmm(2, [90, 91, 92, 93, 94, 95, 96, 97]));
        registers.push((MASK0 + 1, 0b1010_0101));
        let instruction = with_mask(
            Instruction::with2(Code::EVEX_Vpcompressq_zmmm512_k1z_zmm, ZMM2, ZMM1)
                .expect("an instruction"),
            K1,
            zeroing,
        );
        let after = run_lifted(&[instruction], &registers);
        let rest = if zeroing {
            [0, 0, 0, 0]
        } else {
            [94, 95, 96, 97]
        };
        assert_eq!(
            slots(&after, 2),
            [10, 12, 15, 17, rest[0], rest[1], rest[2], rest[3]]
        );
    }
    let mut registers = zmm(1, [0x1111_1111_1111_1111; 8]);
    registers.extend(zmm(0, [0x2222_2222_2222_2222; 8]));
    registers.push((MASK0 + 3, 0x5555_5555_5555_5555));
    let instruction = with_mask(
        Instruction::with2(Code::EVEX_Vmovdqu8_zmm_k1z_zmmm512, ZMM0, ZMM1)
            .expect("an instruction"),
        K3,
        false,
    );
    let after = run_lifted(&[instruction], &registers);
    assert_eq!(slots(&after, 0), [0x2211_2211_2211_2211; 8]);
    // An unsigned compare below, one bit for each slot, cleared where the
    // opmask is.
    let mut registers = zmm(1, [1, 5, u64::MAX, 0, 7, 8, 9, 10]);
    registers.extend(zmm(2, [2, 5, 0, 1, 6, 9, 9, 11]));
    registers.push((MASK0 + 2, 0b0111_1111));
    let instruction = with_mask(
        Instruction::with4(
            Code::EVEX_Vpcmpuq_kr_k1_zmm_zmmm512b64_imm8,
            K1,
            ZMM1,
            ZMM2,
            1u32,
        )
        .expect("an instruction"),
        K2,
        false,
    );
    let after = run_lifted(&[instruction], &registers);
    assert_eq!(after[&(MASK0 + 1)], 0b0010_1001);
    // A VEX write clears the zmm bits above it; an EVEX one to xmm16 the
    // bits above that.
    let mut registers = zmm(0, [1; 8]);
    registers.extend(zmm(16, [2; 8]));
    let after = run_lifted(
        &[
            i3(Code::VEX_Vpxor_ymm_ymm_ymmm256, YMM0, YMM0, YMM0),
            i3(
                Code::EVEX_Vpxord_xmm_k1z_xmm_xmmm128b32,
                XMM16,
                XMM16,
                XMM16,
            ),
        ],
        &registers,
    );
    assert_eq!(slots(&after, 0), [0; 8]);
    assert_eq!(slots(&after, 16), [0; 8]);
    // vzeroupper keeps zmm16 to zmm31.
    let mut registers = zmm(1, [3; 8]);
    registers.extend(zmm(17, [4; 8]));
    let after = run_lifted(&[Instruction::with(Code::VEX_Vzeroupper)], &registers);
    assert_eq!(slots(&after, 1), [3, 3, 0, 0, 0, 0, 0, 0]);
    assert_eq!(slots(&after, 17), [4; 8]);
    let registers = zmm(5, bytes(|i| i));
    let after = run_lifted(
        &[
            Instruction::with2(Code::EVEX_Vpopcntb_zmm_k1z_zmmm512, ZMM6, ZMM5)
                .expect("an instruction"),
        ],
        &registers,
    );
    assert_eq!(slots(&after, 6), bytes(|i| u64::from(i.count_ones())));
}

/// The immediate chooses the same half of every 128-bit lane.
#[test]
fn products_without_carries_give_the_documented_results() {
    use Register::{ZMM0, ZMM1, ZMM2};
    let a = [0x6374_6f72_5d53_475d, 0x7b5b_5465_7374_5665];
    let b = [0x5b47_7565_726f_6e5d, 0x4869_2853_6861_7929];
    let mut registers = zmm(1, std::array::from_fn(|part| a[part % 2]));
    registers.extend(zmm(2, std::array::from_fn(|part| b[part % 2])));
    for (immediate, expected) in [
        (0x00u32, 0x1d4d_84c8_5c34_40c0_9296_33d5_d36f_0451u128),
        (0x01, 0x1a2b_f6db_3a30_862f_babf_262d_f4b7_d5c9),
        (0x10, 0x1bd1_7c8d_556a_b5a1_7fa5_40ac_2a28_1315),
        (0xff, 0x1d1e_1f2c_592e_7c45_d66e_e03e_410f_d4ed),
    ] {
        let instruction = Instruction::with4(
            Code::EVEX_Vpclmulqdq_zmm_zmm_zmmm512_imm8,
            ZMM0,
            ZMM1,
            ZMM2,
            immediate,
        )
        .expect("an instruction");
        let after = run_lifted(&[instruction], &registers);
        let expected = std::array::from_fn(|part| (expected >> (64 * (part % 2))) as u64);
        assert_eq!(slots(&after, 0), expected, "{instruction}");
    }
}

/// Each class of floats has a bit in the immediate, and several name their union.
#[test]
fn floats_are_classified_as_documented() {
    use Register::{K1, XMM0};
    use std::num::FpCategory;
    let class = |category, negative: bool, quiet| match category {
        FpCategory::Nan => {
            if quiet {
                0x01
            } else {
                0x80
            }
        }
        FpCategory::Zero => 0x02 << u32::from(negative),
        FpCategory::Infinite => 0x08 << u32::from(negative),
        FpCategory::Subnormal => 0x20 | u32::from(negative) << 6,
        FpCategory::Normal => u32::from(negative) << 6,
    };
    let edges = |fraction: u32, exponents: u64| {
        [0, 1, exponents / 2, exponents - 1, exponents]
            .into_iter()
            .flat_map(move |exponent| {
                let quiet = 1u64 << (fraction - 1);
                [0, 1, quiet - 1, quiet, 2 * quiet - 1]
                    .into_iter()
                    .map(move |rest| exponent << fraction | rest)
            })
    };
    let doubles = edges(52, 0x7ff)
        .flat_map(|bits| [bits, bits | 1 << 63])
        .map(|bits| {
            let float = f64::from_bits(bits);
            let quiet = bits >> 51 & 1 == 1;
            let class = class(float.classify(), float.is_sign_negative(), quiet);
            (Code::EVEX_Vfpclasssd_kr_k1_xmmm64_imm8, bits, class)
        });
    let singles = edges(23, 0xff)
        .flat_map(|bits| [bits, bits | 1 << 31])
        .map(|bits| {
            let float = f32::from_bits(bits as u32);
            let quiet = bits >> 22 & 1 == 1;
            let class = class(float.classify(), float.is_sign_negative(), quiet);
            (Code::EVEX_Vfpclassss_kr_k1_xmmm32_imm8, bits, class)
        });
    let cases: Vec<_> = doubles.chain(singles).collect();
    for chosen in (0..8)
        .map(|bit| 1 << bit)
        .chain([0, 0x06, 0x18, 0x81, 0x99, 0xff])
    {
        for &(code, bits, class) in &cases {
            let instruction = Instruction::with3(code, K1, XMM0, chosen).expect("an instruction");
            let after = run_lifted(&[instruction], &zmm(0, [bits, 0, 0, 0, 0, 0, 0, 0]));
            assert_eq!(
                after[&(K0 + 1)],
                u64::from(chosen & class != 0),
                "{instruction} of {bits:#x}"
            );
        }
    }
}

/// Lanes of every width packed from the places an opmask selects, and put back there.
#[test]
fn lanes_are_compressed_and_expanded_as_documented() {
    use Register::{K1, ZMM0, ZMM1};
    let mut values = [0; 64];
    for (code, expand, size) in [
        (Code::EVEX_Vpcompressb_zmmm512_k1z_zmm, false, 1),
        (Code::EVEX_Vpcompressw_zmmm512_k1z_zmm, false, 2),
        (Code::EVEX_Vpcompressd_zmmm512_k1z_zmm, false, 4),
        (Code::EVEX_Vpcompressq_zmmm512_k1z_zmm, false, 8),
        (Code::EVEX_Vpexpandb_zmm_k1z_zmmm512, true, 1),
        (Code::EVEX_Vpexpandw_zmm_k1z_zmmm512, true, 2),
        (Code::EVEX_Vpexpandd_zmm_k1z_zmmm512, true, 4),
        (Code::EVEX_Vpexpandq_zmm_k1z_zmmm512, true, 8),
    ] {
        for mask in [0, 1, 0x8000_0000_0000_0080, 0x5a5a_1234_f00f_c3a5, u64::MAX] {
            for zeroing in [false, true] {
                for (index, value) in values.iter_mut().enumerate() {
                    *value = if zeroing { 0 } else { 128 + index as u64 };
                }
                let selected = (0..64 / size).filter(|lane| mask >> lane & 1 == 1);
                for (count, lane) in selected.enumerate() {
                    let (from, to) = if expand { (count, lane) } else { (lane, count) };
                    for byte in 0..size {
                        values[to * size + byte] = (from * size + byte) as u64;
                    }
                }
                let mut registers = zmm(0, bytes(|i| 128 + i));
                registers.extend(zmm(1, bytes(|i| i)));
                registers.push((K0 + 1, mask));
                let instruction = Instruction::with2(code, ZMM0, ZMM1).expect("an instruction");
                let instruction = with_mask(instruction, K1, zeroing);
                let after = run_lifted(&[instruction], &registers);
                assert_eq!(
                    slots(&after, 0),
                    bytes(|i| values[i as usize]),
                    "{instruction} of {mask:#x}"
                );
            }
        }
    }
}

/// Conversions round as they name, and give an integer with every bit set for what an
/// unsigned one cannot hold.
#[test]
fn unsigned_conversions_give_the_documented_results() {
    use Register::{XMM0, XMM1, XMM2, ZMM0, ZMM1};
    let invalid = u64::from(u32::MAX);
    let floats = [
        2.5f32,
        3.5,
        -0.5,
        -1.0,
        4_294_967_040.0,
        4_294_967_296.0,
        f32::NAN,
        0.75,
    ];
    let sources: [u64; 8] = std::array::from_fn(|part| {
        [0, 1].into_iter().fold(0, |slot, half| {
            let bits = floats[(2 * part + half) % 8].to_bits();
            slot | u64::from(bits) << (32 * half)
        })
    });
    for (rounding, expected) in ROUNDINGS.into_iter().zip([
        [2, 4, 0, invalid, 4_294_967_040, invalid, invalid, 1],
        [2, 3, invalid, invalid, 4_294_967_040, invalid, invalid, 0],
        [3, 4, 0, invalid, 4_294_967_040, invalid, invalid, 1],
        [2, 3, 0, invalid, 4_294_967_040, invalid, invalid, 0],
    ]) {
        let mut instruction =
            Instruction::with2(Code::EVEX_Vcvtps2udq_zmm_k1z_zmmm512b32_er, ZMM0, ZMM1)
                .expect("an instruction");
        instruction.set_rounding_control(rounding);
        let after = run_lifted(&[instruction], &zmm(1, sources));
        let expected: [u64; 8] =
            std::array::from_fn(|part| expected[2 * part % 8] | expected[(2 * part + 1) % 8] << 32);
        assert_eq!(slots(&after, 0), expected, "{instruction}");
    }
    let mut registers = zmm(1, [7; 8]);
    registers.push((0, u64::MAX));
    let from =
        |code, register| Instruction::with3(code, XMM0, XMM1, register).expect("an instruction");
    for (instruction, expected) in [
        (
            from(Code::EVEX_Vcvtusi2sd_xmm_xmm_rm64_er, Register::RAX),
            18_446_744_073_709_551_616f64.to_bits(),
        ),
        (
            from(Code::EVEX_Vcvtusi2sd_xmm_xmm_rm32_er, Register::EAX),
            4_294_967_295f64.to_bits(),
        ),
        (
            from(Code::EVEX_Vcvtusi2ss_xmm_xmm_rm32_er, Register::EAX),
            4_294_967_296f32.to_bits().into(),
        ),
    ] {
        let after = run_lifted(&[instruction], &registers);
        assert_eq!(
            slots(&after, 0),
            [expected, 7, 0, 0, 0, 0, 0, 0],
            "{instruction}"
        );
    }
    let narrowed = Instruction::with2(Code::EVEX_Vcvtuqq2ps_xmm_k1z_xmmm128b64, XMM2, XMM0)
        .expect("an instruction");
    let after = run_lifted(&[narrowed], &zmm(0, [u64::MAX, 3, 9, 9, 9, 9, 9, 9]));
    let expected =
        u64::from(18_446_744_073_709_551_616f32.to_bits()) | u64::from(3f32.to_bits()) << 32;
    assert_eq!(slots(&after, 2), [expected, 0, 0, 0, 0, 0, 0, 0]);
}

/// The top half of the immediate says how many bits after the point stay.
#[test]
fn floats_are_rounded_to_a_fraction_and_scaled_as_documented() {
    use Register::{XMM0, XMM1, XMM2, ZMM0, ZMM1, ZMM2};
    let floats = [
        1.3,
        -1.3,
        f64::MAX,
        f64::NEG_INFINITY,
        0.125,
        -0.0625,
        0.0,
        2.5,
    ];
    let source = zmm(1, floats.map(f64::to_bits));
    for (immediate, expected) in [
        (
            0x20,
            [
                1.25,
                -1.25,
                f64::MAX,
                f64::NEG_INFINITY,
                0.0,
                -0.0,
                0.0,
                2.5,
            ],
        ),
        (
            0x21,
            [
                1.25,
                -1.5,
                f64::MAX,
                f64::NEG_INFINITY,
                0.0,
                -0.25,
                0.0,
                2.5,
            ],
        ),
        (
            0x22,
            [
                1.5,
                -1.25,
                f64::MAX,
                f64::NEG_INFINITY,
                0.25,
                -0.0,
                0.0,
                2.5,
            ],
        ),
        (
            0x03,
            [1.0, -1.0, f64::MAX, f64::NEG_INFINITY, 0.0, -0.0, 0.0, 2.0],
        ),
    ] {
        let instruction = Instruction::with3(
            Code::EVEX_Vrndscalepd_zmm_k1z_zmmm512b64_imm8_sae,
            ZMM0,
            ZMM1,
            immediate,
        )
        .expect("an instruction");
        let after = run_lifted(&[instruction], &source);
        assert_eq!(
            slots(&after, 0),
            expected.map(f64::to_bits),
            "{instruction}"
        );
    }
    let single = |value: f32| u64::from(value.to_bits());
    let mut singles = zmm(1, [7 << 32 | 7, 7, 0, 0, 0, 0, 0, 0]);
    singles.extend(zmm(2, [single(-1.3), 0, 0, 0, 0, 0, 0, 0]));
    let instruction = Instruction::with4(
        Code::EVEX_Vrndscaless_xmm_k1z_xmm_xmmm32_imm8_sae,
        XMM0,
        XMM1,
        XMM2,
        0x11,
    )
    .expect("an instruction");
    let after = run_lifted(&[instruction], &singles);
    let expected = [7 << 32 | single(-1.5), 7, 0, 0, 0, 0, 0, 0];
    assert_eq!(slots(&after, 0), expected, "{instruction}");

    let mut registers = zmm(
        1,
        [1.5, -3.0, 1.0, 1.0, f64::NAN, 0.0, 5.0, -1.0].map(f64::to_bits),
    );
    let powers = [
        2.9,
        -0.1,
        -5000.0,
        5000.0,
        f64::INFINITY,
        1e300,
        f64::NEG_INFINITY,
        -5000.0,
    ];
    registers.extend(zmm(2, powers.map(f64::to_bits)));
    let least = f64::from_bits(1);
    for (rounding, small, large, negative) in [
        (RoundingControl::RoundToNearest, 0.0, f64::INFINITY, -0.0),
        (RoundingControl::RoundDown, 0.0, f64::MAX, -least),
        (RoundingControl::RoundUp, least, f64::INFINITY, -0.0),
        (RoundingControl::RoundTowardZero, 0.0, f64::MAX, -0.0),
    ] {
        let mut instruction = Instruction::with3(
            Code::EVEX_Vscalefpd_zmm_k1z_zmm_zmmm512b64_er,
            ZMM0,
            ZMM1,
            ZMM2,
        )
        .expect("an instruction");
        instruction.set_rounding_control(rounding);
        let after = run_lifted(&[instruction], &registers);
        let expected = [6.0, -1.5, small, large, f64::INFINITY, 0.0, 0.0, negative];
        assert_eq!(
            slots(&after, 0),
            expected.map(f64::to_bits),
            "{instruction}"
        );
    }
}

/// The exponent, the significand, the fraction, the range and the fix-up of doubles.
#[test]
fn parts_of_floats_are_as_documented() {
    use Register::{ZMM0, ZMM1, ZMM2};
    const QUIET: u64 = 0x7ff8_0000_0000_0001;
    const SIGNALING: u64 = 0xfff4_0000_0000_0001;
    const DEFAULT: u64 = 0xfff8_0000_0000_0000;
    const INFINITY: f64 = f64::INFINITY;
    let least = f64::from_bits(1);
    let numbers = [6.5, -3.0, 0.75, -0.0, 0.0, -INFINITY, least, 1.0].map(f64::to_bits);
    let unary = |code, immediate: Option<i32>, source: [u64; 8]| {
        let instruction = match immediate {
            Some(immediate) => Instruction::with3(code, ZMM0, ZMM1, immediate),
            None => Instruction::with2(code, ZMM0, ZMM1),
        }
        .expect("an instruction");
        slots(&run_lifted(&[instruction], &zmm(1, source)), 0)
    };
    let exponents = [2.0, 1.0, -1.0, -INFINITY, -INFINITY, INFINITY, -1074.0, 0.0];
    assert_eq!(
        unary(Code::EVEX_Vgetexppd_zmm_k1z_zmmm512b64_sae, None, numbers),
        exponents.map(f64::to_bits)
    );
    let refused = f64::from_bits(DEFAULT);
    for (immediate, expected) in [
        (0b0000, [1.625, -1.5, 1.5, -1.0, 1.0, -1.0, 1.0, 1.0]),
        (0b0001, [1.625, -0.75, 0.75, -1.0, 1.0, -1.0, 1.0, 1.0]),
        (0b0010, [0.8125, -0.75, 0.75, -1.0, 1.0, -1.0, 0.5, 0.5]),
        (0b0011, [0.8125, -0.75, 0.75, -1.0, 1.0, -1.0, 1.0, 1.0]),
        (0b0100, [1.625, 1.5, 1.5, 1.0, 1.0, 1.0, 1.0, 1.0]),
        (0b1000, [1.625, refused, 1.5, -1.0, 1.0, refused, 1.0, 1.0]),
        (0b1100, [1.625, refused, 1.5, 1.0, 1.0, refused, 1.0, 1.0]),
    ] {
        assert_eq!(
            unary(
                Code::EVEX_Vgetmantpd_zmm_k1z_zmmm512b64_imm8_sae,
                Some(immediate),
                numbers
            ),
            expected.map(f64::to_bits),
            "immediate {immediate:#06b}"
        );
    }
    let numbers = [1.3125, -1.3125, 2.5, -INFINITY, 0.0, -0.0, f64::MAX, 0.25].map(f64::to_bits);
    for (immediate, expected) in [
        (0x00, [0.3125, -0.3125, 0.5, 0.0, 0.0, 0.0, 0.0, 0.25]),
        (0x11, [0.3125, 0.1875, -0.0, 0.0, -0.0, -0.0, -0.0, 0.25]),
        (0x22, [-0.1875, -0.0625, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0]),
    ] {
        assert_eq!(
            unary(
                Code::EVEX_Vreducepd_zmm_k1z_zmmm512b64_imm8_sae,
                Some(immediate),
                numbers
            ),
            expected.map(f64::to_bits),
            "immediate {immediate:#x}"
        );
    }

    let bits = f64::to_bits;
    let mut registers = zmm(
        1,
        [
            bits(1.0),
            bits(-2.0),
            bits(0.0),
            bits(2.0),
            QUIET,
            bits(3.0),
            SIGNALING,
            QUIET,
        ],
    );
    registers.extend(zmm(
        2,
        [
            bits(-2.0),
            bits(1.0),
            bits(-0.0),
            bits(-2.0),
            bits(-3.0),
            QUIET,
            bits(1.0),
            SIGNALING,
        ],
    ));
    let made_quiet = f64::from_bits(SIGNALING | 1 << 51);
    for (immediate, expected) in [
        (
            0b0100,
            [-2.0, -2.0, -0.0, -2.0, -3.0, 3.0, made_quiet, made_quiet],
        ),
        (
            0b0101,
            [1.0, 1.0, 0.0, 2.0, -3.0, 3.0, made_quiet, made_quiet],
        ),
        (
            0b0110,
            [1.0, 1.0, -0.0, -2.0, -3.0, 3.0, made_quiet, made_quiet],
        ),
        (
            0b0111,
            [-2.0, -2.0, 0.0, 2.0, -3.0, 3.0, made_quiet, made_quiet],
        ),
        (
            0b0000,
            [2.0, -2.0, 0.0, 2.0, 3.0, 3.0, made_quiet, made_quiet],
        ),
        (
            0b1000,
            [2.0, 2.0, 0.0, 2.0, 3.0, 3.0, made_quiet, made_quiet],
        ),
        (
            0b1100,
            [-2.0, -2.0, -0.0, -2.0, -3.0, -3.0, made_quiet, made_quiet],
        ),
    ] {
        let instruction = Instruction::with4(
            Code::EVEX_Vrangepd_zmm_k1z_zmm_zmmm512b64_imm8_sae,
            ZMM0,
            ZMM1,
            ZMM2,
            immediate,
        )
        .expect("an instruction");
        assert_eq!(
            slots(&run_lifted(&[instruction], &registers), 0),
            expected.map(f64::to_bits),
            "{instruction}"
        );
    }
}

/// A table is applied where it is in memory that no run changes and says nothing the manual
/// leaves open.
#[test]
fn floats_are_fixed_up_by_a_known_table() {
    use std::f64::consts::FRAC_PI_2;
    const QUIET: u64 = 0x7ff8_0000_0000_0001;
    const SIGNALING: u64 = 0x7ff4_0000_0000_0001;
    const TABLES: u64 = 0x100;
    let bits = f64::to_bits;
    // One of each class, in the order the table has them.
    let classes = [
        QUIET,
        SIGNALING,
        bits(-0.0),
        bits(1.0),
        bits(f64::NEG_INFINITY),
        bits(f64::INFINITY),
        bits(-3.0),
        bits(5.0),
    ];
    let program = |table: u64, address: iced_x86::MemoryOperand| {
        let code = Code::EVEX_Vfixupimmpd_zmm_k1z_zmm_zmmm512b64_imm8_sae;
        let instruction =
            Instruction::with4(code, Register::ZMM0, Register::ZMM1, address, 0).expect("a form");
        let mut encoder = Encoder::new(64);
        encoder.encode(&instruction, 0).expect("an encoding");
        let mut bytes = encoder.take_buffer();
        bytes.push(0xc3);
        let length = bytes.len() as u64;
        bytes.resize(TABLES as usize, 0);
        bytes.extend([table; 8].into_iter().flat_map(u64::to_le_bytes));
        let mut image = vlk_loader::loader::Image::from_code(Isa::X86_64, 0, bytes);
        image.constant_sections.push(TABLES..TABLES + 64);
        let program = vlk_program::program::Program::new(image);
        let mut ir = vlk_ir::ir::FunctionIr::single_block(Isa::X86_64, Vec::new());
        let entries = rustc_hash::FxHashSet::default();
        *ir.code.blocks =
            crate::lift::lift_for_execution(&program, 0, length, &entries).expect("a function");
        ir
    };
    let fixed = iced_x86::MemoryOperand::with_displ(TABLES, 4);
    let mut repeated = fixed;
    repeated.is_broadcast = true;
    let registers = [zmm(0, [bits(9.0); 8]), zmm(1, classes)].concat();
    for (table, expected) in [
        (
            0x7654_3120,
            [
                bits(9.0),
                SIGNALING | 1 << 51,
                bits(-0.0),
                0xfff8_0000_0000_0000,
                bits(f64::NEG_INFINITY),
                bits(f64::INFINITY),
                bits(f64::NEG_INFINITY),
                bits(-0.0),
            ],
        ),
        (
            0xfedc_ba98,
            [0.0, -1.0, 1.0, 0.5, 90.0, FRAC_PI_2, f64::MAX, f64::MIN].map(bits),
        ),
    ] {
        for address in [fixed, repeated] {
            let ir = program(table, address);
            assert!(unsupported(&ir).is_none(), "{}", ir.render());
            let after =
                vlk_eval::eval::registers_after(&ir, &super::setup(&registers)).expect("runs");
            assert_eq!(slots(&after, 0), expected, "table {table:#x}");
        }
    }
    let elsewhere = iced_x86::MemoryOperand::with_base(Register::RBX);
    for (table, address) in [(0x0000_0200, fixed), (0x2000_0000, fixed), (0, elsewhere)] {
        let ir = program(table, address);
        assert!(unsupported(&ir).is_some(), "{}", ir.render());
    }
}

/// Halves are computed in a wider format and rounded once, signaling NaNs told from quiet
/// ones.
#[test]
fn arithmetic_on_halves_gives_the_documented_results() {
    use Register::{EAX, K1, XMM0, XMM1, XMM2, ZMM0, ZMM1, ZMM2};
    let lanes = |low: [u64; 4], next: u64| {
        let slot = (0..).zip(low).map(|(at, half)| half << (16 * at)).sum();
        [slot, next, 0, 0, 0, 0, 0, 0]
    };
    let computed = |instruction: Instruction, old: [u64; 8], a: [u64; 8], b: [u64; 8]| {
        let registers = [zmm(0, old), zmm(1, a), zmm(2, b)].concat();
        run_lifted(&[instruction], &registers)
    };
    let of = |code| Instruction::with3(code, ZMM0, ZMM1, ZMM2).expect("an instruction");
    // 1.5 and itself, the largest and itself, a signaling NaN and one, both zeros, and one
    // and the least number.
    let a = lanes([0x3e00, 0x7bff, 0x7d01, 0x8000], 0x3c00);
    let b = lanes([0x3e00, 0x7bff, 0x3c00, 0x0000], 0x0001);
    for (rounding, largest, zero, one) in [
        (RoundingControl::RoundToNearest, 0x7c00, 0, 0x3c00),
        (RoundingControl::RoundDown, 0x7bff, 0x8000, 0x3c00),
        (RoundingControl::RoundUp, 0x7c00, 0, 0x3c01),
        (RoundingControl::RoundTowardZero, 0x7bff, 0, 0x3c00),
    ] {
        let mut add = of(Code::EVEX_Vaddph_zmm_k1z_zmm_zmmm512b16_er);
        add.set_rounding_control(rounding);
        assert_eq!(
            slots(&computed(add, [0; 8], a, b), 0),
            lanes([0x4200, largest, 0x7f01, zero], one),
            "{add}"
        );
    }
    // The product less one is exact only where it is not rounded before.
    let near_one = lanes([0x3c01; 4], 0);
    let fused = of(Code::EVEX_Vfmadd231ph_zmm_k1z_zmm_zmmm512b16_er);
    let after = computed(fused, lanes([0xbc02; 4], 0), near_one, near_one);
    assert_eq!(slots(&after, 0), lanes([0x0010; 4], 0), "{fused}");
    // The second where either is a NaN or both are zeros, as it is.
    let a = lanes([0x7d01, 0x3c00, 0x0000, 0xc000], 0);
    let b = lanes([0x3c00, 0x7d01, 0x8000, 0x3c00], 0);
    let least = of(Code::EVEX_Vminph_zmm_k1z_zmm_zmmm512b16_sae);
    assert_eq!(
        slots(&computed(least, [0; 8], a, b), 0),
        lanes([0x3c00, 0x7d01, 0x8000, 0xc000], 0),
        "{least}"
    );
    // An infinite power decides over a quiet NaN alone.
    let a = lanes([0x3e00, 0x7e01, 0x7d01, 0x3c00], 0);
    let b = lanes([0x4100, 0x7c00, 0x7c00, 0xfc00], 0);
    let scale = of(Code::EVEX_Vscalefph_zmm_k1z_zmm_zmmm512b16_er);
    assert_eq!(
        slots(&computed(scale, [0; 8], a, b), 0),
        lanes([0x4600, 0x7c00, 0x7f01, 0x0000], 0),
        "{scale}"
    );
    let numbers = lanes([0x3d33, 0x0001, 0xc500, 0x7d01], 0);
    for (instruction, expected) in [
        (
            Instruction::with2(Code::EVEX_Vsqrtph_zmm_k1z_zmmm512b16_er, ZMM0, ZMM1),
            [0x3c8f, 0x0c00, 0xfe00, 0x7f01],
        ),
        (
            Instruction::with2(Code::EVEX_Vgetexpph_zmm_k1z_zmmm512b16_sae, ZMM0, ZMM1),
            [0x0000, 0xce00, 0x4000, 0x7f01],
        ),
        (
            Instruction::with3(
                Code::EVEX_Vrndscaleph_zmm_k1z_zmmm512b16_imm8_sae,
                ZMM0,
                ZMM1,
                0x10,
            ),
            [0x3e00, 0x0000, 0xc500, 0x7f01],
        ),
    ] {
        let instruction = instruction.expect("an instruction");
        let after = slots(&computed(instruction, [0; 8], numbers, [0; 8]), 0);
        assert_eq!(after[0], lanes(expected, 0)[0], "{instruction}");
    }
    let classes = Instruction::with3(
        Code::EVEX_Vfpclassph_kr_k1_zmmm512b16_imm8,
        K1,
        ZMM1,
        // Signaling NaNs, subnormal numbers and numbers below zero.
        0x80 | 0x20 | 0x40,
    )
    .expect("an instruction");
    let after = computed(classes, [0; 8], numbers, [0; 8]);
    assert_eq!(after[&(K0 + 1)], 0b1110, "{classes}");
    // The other lanes of the lowest 128 bits stay those of the first source.
    let add = Instruction::with3(Code::EVEX_Vaddsh_xmm_k1z_xmm_xmmm16_er, XMM0, XMM1, XMM2)
        .expect("an instruction");
    let after = computed(add, [9; 8], [0x7777_3e00, 5, 6, 7, 8, 9, 1, 2], [0x3e00; 8]);
    assert_eq!(
        slots(&after, 0),
        [0x7777_4200, 5, 0, 0, 0, 0, 0, 0],
        "{add}"
    );
    let word = Instruction::with2(Code::EVEX_Vmovw_xmm_r32m16, XMM0, EAX).expect("a move");
    let after = run_lifted(&[word], &[vec![(0, 0x1234_5678)], zmm(0, [9; 8])].concat());
    assert_eq!(slots(&after, 0), [0x5678, 0, 0, 0, 0, 0, 0, 0], "{word}");
}

/// Each half of a product of complex numbers is rounded twice, and an opmask chooses whole
/// numbers.
#[test]
fn complex_products_of_halves_give_the_documented_results() {
    use Register::{K1, XMM0, XMM1, XMM2, ZMM0, ZMM1, ZMM2};
    let number = |real: u64, imaginary: u64| real | imaginary << 16;
    let pair = |low, high| [low | high << 32, 0, 0, 0, 0, 0, 0, 0];
    // 1 + 2i and 3 + 4i, then the square of 1 + 2^-10 with an imaginary part of zero.
    let a = pair(number(0x3c00, 0x4000), number(0x3c01, 0));
    let b = pair(number(0x4200, 0x4400), number(0x3c01, 0));
    let old = pair(number(0x3c00, 0x3c00), number(0xbc02, 0x3c00));
    let registers = [zmm(0, old), zmm(1, a), zmm(2, b)].concat();
    for (code, expected) in [
        // -5 + 10i.
        (
            Code::EVEX_Vfmulcph_zmm_k1z_zmm_zmmm512b32_er,
            pair(number(0xc500, 0x4900), number(0x3c02, 0)),
        ),
        // 11 + 2i.
        (
            Code::EVEX_Vfcmulcph_zmm_k1z_zmm_zmmm512b32_er,
            pair(number(0x4980, 0x4000), number(0x3c02, 0)),
        ),
        // The square less its rounded value is exact.
        (
            Code::EVEX_Vfmaddcph_zmm_k1z_zmm_zmmm512b32_er,
            pair(number(0xc400, 0x4980), number(0x0010, 0x3c00)),
        ),
        (
            Code::EVEX_Vfcmaddcph_zmm_k1z_zmm_zmmm512b32_er,
            pair(number(0x4a00, 0x4200), number(0x0010, 0x3c00)),
        ),
    ] {
        let instruction = Instruction::with3(code, ZMM0, ZMM1, ZMM2).expect("an instruction");
        let after = run_lifted(&[instruction], &registers);
        assert_eq!(slots(&after, 0), expected, "{instruction}");
        let masked = with_mask(instruction, K1, false);
        let after = run_lifted(&[masked], &[registers.clone(), vec![(K0 + 1, 1)]].concat());
        assert_eq!(
            slots(&after, 0)[0],
            expected[0] & 0xffff_ffff | old[0] & !0xffff_ffff,
            "{masked}"
        );
    }
    let mut up = Instruction::with3(
        Code::EVEX_Vfmulcph_zmm_k1z_zmm_zmmm512b32_er,
        ZMM0,
        ZMM1,
        ZMM2,
    )
    .expect("an instruction");
    up.set_rounding_control(RoundingControl::RoundUp);
    let after = run_lifted(&[up], &registers);
    assert_eq!(slots(&after, 0)[0] >> 32, number(0x3c03, 0), "{up}");
    for (code, expected) in [
        (
            Code::EVEX_Vfmulcsh_xmm_k1z_xmm_xmmm32_er,
            number(0xc500, 0x4900),
        ),
        (
            Code::EVEX_Vfcmaddcsh_xmm_k1z_xmm_xmmm32_er,
            number(0x4a00, 0x4200),
        ),
    ] {
        let instruction = Instruction::with3(code, XMM0, XMM1, XMM2).expect("an instruction");
        let after = run_lifted(&[instruction], &registers);
        let expected = [expected | a[0] & !0xffff_ffff, 0, 0, 0, 0, 0, 0, 0];
        assert_eq!(slots(&after, 0), expected, "{instruction}");
    }
}

/// These round to nearest, ties to even, whatever the mode, and take a subnormal single for
/// a zero.
#[test]
fn bfloats_are_converted_as_documented() {
    use Register::{RBX, XMM0, YMM0, YMM1, ZMM0, ZMM1, ZMM2};
    let singles = [
        (0x3f80_8000, 0x3f80),
        (0x3f81_8000, 0x3f82),
        (0xbf80_8001, 0xbf81),
        (0x7f7f_ffff, 0x7f80),
        (0x8000_0001, 0x8000),
        (0xff80_0000, 0xff80),
        (0x7f80_0001, 0x7fc0),
        (0xffc1_0000, 0xffc1),
    ];
    let source: [u64; 8] = std::array::from_fn(|part| {
        let single = |index: usize| singles[index % 8].0;
        single(2 * part) | single(2 * part + 1) << 32
    });
    let expected: [u64; 2] = std::array::from_fn(|part| {
        (0..4).fold(0, |slot, index| {
            slot | singles[4 * part + index].1 << (16 * index)
        })
    });
    let one = Instruction::with2(Code::VEX_Vcvtneps2bf16_xmm_ymmm256, XMM0, YMM1)
        .expect("an instruction");
    assert_eq!(
        slots(&run_lifted(&[one], &zmm(1, source)), 0),
        [expected[0], expected[1], 0, 0, 0, 0, 0, 0],
        "{one}"
    );
    let two = Instruction::with3(
        Code::EVEX_Vcvtne2ps2bf16_zmm_k1z_zmm_zmmm512b32,
        ZMM0,
        ZMM1,
        ZMM2,
    )
    .expect("an instruction");
    let after = run_lifted(&[two], &[zmm(1, [0; 8]), zmm(2, source)].concat());
    assert_eq!(
        slots(&after, 0),
        [
            expected[0],
            expected[1],
            expected[0],
            expected[1],
            0,
            0,
            0,
            0
        ],
        "{two}"
    );

    // One, a signaling NaN, the least number and two as halves; as bfloats, others.
    let memory: Vec<(u64, u64)> = (0..4)
        .map(|word| (BUFFER + 8 * word, 0x4000_0001_7d01_3c00))
        .collect();
    let registers = [(3, BUFFER)];
    let setup = vlk_eval::eval::Setup {
        memory: &memory,
        ..super::setup(&registers)
    };
    let first = iced_x86::MemoryOperand::with_base(RBX);
    for (code, [low, high]) in [
        (
            Code::VEX_Vcvtneeph2ps_ymm_m256,
            [0x3f80_0000, 0x3380_0000u64],
        ),
        (Code::VEX_Vcvtneoph2ps_ymm_m256, [0x7fe0_2000, 0x4000_0000]),
        (
            Code::VEX_Vcvtneebf162ps_ymm_m256,
            [0x3c00_0000, 0x0001_0000],
        ),
        (
            Code::VEX_Vcvtneobf162ps_ymm_m256,
            [0x7d01_0000, 0x4000_0000],
        ),
        (Code::VEX_Vbcstnesh2ps_ymm_m16, [0x3f80_0000; 2]),
        (Code::VEX_Vbcstnebf162ps_ymm_m16, [0x3c00_0000; 2]),
    ] {
        let instruction = Instruction::with2(code, YMM0, first).expect("an instruction");
        let mut encoder = Encoder::new(64);
        encoder.encode(&instruction, 0).expect("an encoding");
        let mut code = encoder.take_buffer();
        code.push(0xc3);
        let ir = lifted(Isa::X86_64, code).expect("lifted");
        assert!(unsupported(&ir).is_none(), "{}", ir.render());
        let after = vlk_eval::eval::registers_after(&ir, &setup).expect("runs");
        let slot = low | high << 32;
        let slots: [u64; 4] = std::array::from_fn(|part| {
            after[&vector_slot(0, part as RegisterIndex).expect("a slot")]
        });
        assert_eq!(slots, [slot; 4], "{instruction}");
    }
}

/// Halves are rounded as the immediate or the instruction names, and what is left of the
/// slot they do not fill is cleared.
#[test]
fn halves_are_converted_as_documented() {
    use Register::{EAX, K1, XMM0, XMM1, XMM2, YMM0, ZMM1};
    // Between one and the next half, past the largest half, and the largest.
    let floats = [
        1.0f32 + f32::EPSILON,
        -1.0 - f32::EPSILON,
        65520.0,
        -65504.0,
    ];
    let source = |pair: usize| {
        u64::from(floats[pair].to_bits()) | u64::from(floats[pair + 1].to_bits()) << 32
    };
    let singles = zmm(1, std::array::from_fn(|part| source(part % 2 * 2)));
    for (immediate, expected) in [
        (0, 0xfbff_7c00_bc00_3c00u64),
        (1, 0xfbff_7bff_bc01_3c00),
        (2, 0xfbff_7c00_bc00_3c01),
        (3, 0xfbff_7bff_bc00_3c00),
    ] {
        let instruction = Instruction::with3(
            Code::EVEX_Vcvtps2ph_ymmm256_k1z_zmm_imm8_sae,
            YMM0,
            ZMM1,
            immediate,
        )
        .expect("an instruction");
        let after = run_lifted(&[instruction], &singles);
        let expected = std::array::from_fn(|part| if part < 4 { expected } else { 0 });
        assert_eq!(slots(&after, 0), expected, "{instruction}");
    }
    let one = |code, to, from| Instruction::with2(code, to, from).expect("an instruction");
    let mut registers = zmm(0, [0x1111_2222_3333_4444; 8]);
    let doubles = [1.5f64.to_bits(), (-2f64).to_bits(), 0, 0, 0, 0, 0, 0];
    registers.extend(zmm(1, doubles));
    registers.extend(zmm(2, [0x7e00_c000_fbff_3e00, 9, 9, 9, 9, 9, 9, 9]));
    registers.push((K0 + 1, 2));
    let narrow = one(Code::EVEX_Vcvtpd2ph_xmm_k1z_xmmm128b64, XMM0, XMM1);
    let merged = with_mask(narrow, K1, false);
    for (instruction, expected) in [
        (narrow, [0xc000_3e00, 0]),
        (merged, [0xc000_4444, 0]),
        (
            one(Code::EVEX_Vcvtph2pd_xmm_k1z_xmmm32b16, XMM0, XMM2),
            [1.5f64.to_bits(), (-65504f64).to_bits()],
        ),
        (
            one(Code::EVEX_Vcvtph2uw_xmm_k1z_xmmm128b16, XMM0, XMM2),
            // No unsigned word holds a negative number, or none at all.
            [0xffff_ffff_ffff_0002, 0],
        ),
    ] {
        let after = run_lifted(&[instruction], &registers);
        let [low, high] = expected;
        assert_eq!(
            slots(&after, 0),
            [low, high, 0, 0, 0, 0, 0, 0],
            "{instruction}"
        );
    }
    let truncated = one(Code::EVEX_Vcvttsh2si_r32_xmmm16_sae, EAX, XMM2);
    assert_eq!(run_lifted(&[truncated], &registers)[&0], 1);
}

/// The rounding an instruction names holds for each of its lanes and for a scalar.
#[test]
fn arithmetic_rounds_as_the_instruction_names() {
    use Register::{XMM0, XMM1, XMM2, ZMM0, ZMM1, ZMM2};
    let (one, half) = (1f64.to_bits(), (f64::EPSILON / 2.0).to_bits());
    let negative = 1 << 63;
    let mut registers = zmm(1, [one, one | negative, one, one, one, one, one, one]);
    let small = [half, half | negative, 0, half, half, half, half, half];
    registers.extend(zmm(2, small));
    // The next float after one, away from zero, in the lanes that round there.
    for (rounding, after) in
        ROUNDINGS
            .into_iter()
            .zip([[0, 0, 0, 0], [0, 1, 0, 0], [1, 0, 0, 1], [0, 0, 0, 0]])
    {
        let mut packed = Instruction::with3(
            Code::EVEX_Vaddpd_zmm_k1z_zmm_zmmm512b64_er,
            ZMM0,
            ZMM1,
            ZMM2,
        )
        .expect("an instruction");
        packed.set_rounding_control(rounding);
        let after = [
            after[0], after[1], after[2], after[3], after[3], after[3], after[3], after[3],
        ];
        let sums = std::array::from_fn(|part| {
            let one = if part == 1 { one | negative } else { one };
            one + after[part]
        });
        assert_eq!(
            slots(&run_lifted(&[packed], &registers), 0),
            sums,
            "{packed}"
        );
        let mut scalar =
            Instruction::with3(Code::EVEX_Vaddsd_xmm_k1z_xmm_xmmm64_er, XMM0, XMM1, XMM2)
                .expect("an instruction");
        scalar.set_rounding_control(rounding);
        let sums = [sums[0], one | negative, 0, 0, 0, 0, 0, 0];
        assert_eq!(
            slots(&run_lifted(&[scalar], &registers), 0),
            sums,
            "{scalar}"
        );
    }
}

/// Negating a product or an addend leaves the sign of a NaN, which the first operand that is
/// one gives.
#[test]
fn negated_fused_products_keep_the_nan_of_an_operand() {
    use Register::{XMM0, XMM1, XMM2, ZMM0, ZMM1, ZMM2};
    const QUIET: u64 = 0x7ff8_0000_0000_0001;
    const NEGATIVE: u64 = 0xfff8_0000_0000_0002;
    const SIGNALING: u64 = 0x7ff0_0000_0000_0003;
    let [zero, one, two, three] = [0.0f64, 1.0, 2.0, 3.0].map(f64::to_bits);
    let infinity = f64::INFINITY.to_bits();
    let addends = [one, one, SIGNALING, NEGATIVE, one, one, one, NEGATIVE];
    let first = [QUIET, two, two, QUIET, infinity, two, NEGATIVE, zero];
    let second = [two, NEGATIVE, two, two, zero, three, QUIET, infinity];
    let registers = [zmm(0, addends), zmm(1, first), zmm(2, second)].concat();
    let expected = |number: f64| {
        [
            QUIET,
            NEGATIVE,
            SIGNALING | 1 << 51,
            QUIET,
            0xfff8_0000_0000_0000,
            number.to_bits(),
            NEGATIVE,
            NEGATIVE,
        ]
    };
    for (packed, scalar, number) in [
        (
            Code::EVEX_Vfnmadd231pd_zmm_k1z_zmm_zmmm512b64_er,
            Code::VEX_Vfnmadd231sd_xmm_xmm_xmmm64,
            -5.0,
        ),
        (
            Code::EVEX_Vfmsub231pd_zmm_k1z_zmm_zmmm512b64_er,
            Code::VEX_Vfmsub231sd_xmm_xmm_xmmm64,
            5.0,
        ),
        (
            Code::EVEX_Vfnmsub231pd_zmm_k1z_zmm_zmmm512b64_er,
            Code::VEX_Vfnmsub231sd_xmm_xmm_xmmm64,
            -7.0,
        ),
    ] {
        let expected = expected(number);
        let instruction = Instruction::with3(packed, ZMM0, ZMM1, ZMM2).expect("an instruction");
        let after = run_lifted(&[instruction], &registers);
        assert_eq!(slots(&after, 0), expected, "{instruction}");
        let instruction = Instruction::with3(scalar, XMM0, XMM1, XMM2).expect("an instruction");
        for lane in 0..8 {
            let of = |lanes: [u64; 8]| [lanes[lane], 0, 0, 0, 0, 0, 0, 0];
            let registers = [zmm(0, of(addends)), zmm(1, of(first)), zmm(2, of(second))].concat();
            let after = run_lifted(&[instruction], &registers);
            assert_eq!(slots(&after, 0)[0], expected[lane], "{instruction} {lane}");
        }
    }
}

/// Each of the two products is added and rounded by itself. Subnormal operands are zeros, and
/// so is a sum below the normal numbers, though rounding it within the format would give one.
#[test]
fn dot_products_of_bfloats_give_the_documented_results() {
    use Register::{ZMM0, ZMM1, ZMM2};
    let pair = |upper: u64, lower: u64| upper << 16 | lower;
    let one = (0x3f80_0000, 0, 0, 0x3f80_0000);
    let mut lanes = [one; 16];
    for (lane, case) in lanes.iter_mut().zip([
        // 1 + 1.5 * 2 + 3 * -4.
        (
            0x3f80_0000,
            pair(0x3fc0, 0x4040),
            pair(0x4000, 0xc080),
            0xc100_0000,
        ),
        // 1 + 2^-24 twice, each time halfway to the next number.
        (
            0x3f80_0000,
            pair(0x3380, 0x3380),
            pair(0x3f80, 0x3f80),
            0x3f80_0000,
        ),
        (0x0000_0001, pair(0x0001, 0x3f80), pair(0x7f00, 0x0001), 0),
        // 2^-126 less a little more than 2^-151, and less 2^-151.
        (0x0080_0000, pair(0x9a01, 0), pair(0x1980, 0), 0),
        (0x0080_0000, pair(0x9a00, 0), pair(0x1980, 0), 0x0080_0000),
        (0, pair(0, 0x9f80), pair(0, 0x1f80), 0x8000_0000),
        // The lower product's NaN goes before the upper one's, and either before the addend.
        (
            0xffc0_0001,
            pair(0x7fc1, 0xffc2),
            pair(0x3f80, 0x7fc3),
            0xffc2_0000,
        ),
        (
            0xffc0_0001,
            pair(0x3f80, 0x3f80),
            pair(0x7f81, 0x3f80),
            0x7fc1_0000,
        ),
        (0x3f80_0000, pair(0x7f80, 0), 0, 0xffc0_0000),
        (0x7f80_0001, 0, 0, 0x7fc0_0001),
    ]) {
        *lane = case;
    }
    let of = |field: fn((u64, u64, u64, u64)) -> u64| {
        std::array::from_fn(|part| field(lanes[2 * part]) | field(lanes[2 * part + 1]) << 32)
    };
    let registers = [
        zmm(0, of(|lane| lane.0)),
        zmm(1, of(|lane| lane.1)),
        zmm(2, of(|lane| lane.2)),
    ]
    .concat();
    let code = Code::EVEX_Vdpbf16ps_zmm_k1z_zmm_zmmm512b32;
    let instruction = Instruction::with3(code, ZMM0, ZMM1, ZMM2).expect("an instruction");
    let after = run_lifted(&[instruction], &registers);
    assert_eq!(slots(&after, 0), of(|lane| lane.3), "{instruction}");
}
