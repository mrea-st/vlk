use std::cell::Cell;
use std::ffi::c_void;
use std::sync::Once;
use vlk_arch::arch::RegisterIndex;

use yaxpeax_arch::{Decoder, ReaderBuilder};
use yaxpeax_arm::armv8::a64::{self, Operand};

use super::{
    Findings, branches_on_unknown_flags, condition_differs, float_bits, lifted,
    register_differences, same_float_bits, unsupported, value,
};
use vlk_base::target::Isa;
use vlk_eval::eval::{self, hash};
use vlk_ir::ir::FunctionIr;

/// The general registers a case may use: the harness keeps its state
/// pointer in x28, x18 belongs to the platform, and x29, x30 and sp hold
/// the frame.
fn usable(index: RegisterIndex) -> bool {
    !matches!(index, 18 | 28 | 29 | 30)
}

/// Saves the callee-saved registers, keeps the state pointer in x28, and
/// loads v0–v7, NZCV and x0–x27 (but x18) from it.
const PROLOGUE: [u32; 27] = [
    0xa9ba_7bfd,
    0xa901_53f3,
    0xa902_5bf5,
    0xa903_63f7,
    0xa904_6bf9,
    0xa905_73fb,
    0xaa00_03fc,
    0xad47_8780,
    0xad48_8f82,
    0xad49_9784,
    0xad4a_9f86,
    0xf940_7380,
    0xd51b_4200,
    0xa940_0780,
    0xa941_0f82,
    0xa942_1784,
    0xa943_1f86,
    0xa944_2788,
    0xa945_2f8a,
    0xa946_378c,
    0xa947_3f8e,
    0xa948_4790,
    0xa949_d393,
    0xa94a_db95,
    0xa94b_e397,
    0xa94c_eb99,
    0xf940_6f9b,
];

/// Stores v0–v7, x0–x27 (but x18) and NZCV back and returns.
const EPILOGUE: [u32; 27] = [
    0xad07_8780,
    0xad08_8f82,
    0xad09_9784,
    0xad0a_9f86,
    0xa900_0780,
    0xa901_0f82,
    0xa902_1784,
    0xa903_1f86,
    0xa904_2788,
    0xa905_2f8a,
    0xa906_378c,
    0xa907_3f8e,
    0xa908_4790,
    0xa909_d393,
    0xa90a_db95,
    0xa90b_e397,
    0xa90c_eb99,
    0xf900_6f9b,
    0xd53b_4200,
    0xf900_7380,
    0xa941_53f3,
    0xa942_5bf5,
    0xa943_63f7,
    0xa944_6bf9,
    0xa945_73fb,
    0xa8c6_7bfd,
    0xd65f_03c0,
];

const RET: u32 = 0xd65f_03c0;
const NZCV: usize = 28;

/// x0–x27 by index, then NZCV, a word of padding, and the halves of v0–v7
/// from word 30, as the prologue and epilogue lay them out.
type State = [u64; 46];

const VECTORS: usize = 30;

fn registers(initial: &State) -> Vec<(RegisterIndex, u64)> {
    (0..28)
        .filter(|index| usable(*index))
        .map(|index| (index, initial[index as usize]))
        .chain((0..16).map(|half| {
            (
                vlk_arch::arch::aarch64::V0 + half as RegisterIndex,
                initial[VECTORS + half],
            )
        }))
        .collect()
}

unsafe extern "C" {
    fn mmap(
        addr: *mut c_void,
        len: usize,
        prot: i32,
        flags: i32,
        fd: i32,
        offset: i64,
    ) -> *mut c_void;
    fn munmap(addr: *mut c_void, len: usize) -> i32;
    fn pthread_jit_write_protect_np(enabled: i32);
    fn sys_icache_invalidate(start: *mut c_void, len: usize);
    fn sigaction(signal: i32, action: *const SignalAction, old: *mut SignalAction) -> i32;
}

#[repr(C)]
struct SignalAction {
    handler: usize,
    mask: u32,
    flags: i32,
}

const SIGILL: i32 = 4;
const SIGBUS: i32 = 10;
const SIGSEGV: i32 = 11;

thread_local! {
    /// The code page of the case this thread runs now, and whether its
    /// instruction turned out to be one the processor does not define or
    /// an access it faults on.
    static RUNNING: Cell<usize> = const { Cell::new(0) };
    static UNDEFINED: Cell<bool> = const { Cell::new(false) };
}

/// Steps over an undefined instruction or a faulting access in the case's
/// code, so the case ends and reports it; a fault anywhere else stays fatal.
extern "C" fn on_instruction_fault(signal: i32, _: *mut c_void, context: *mut c_void) {
    // The Darwin arm64 layout: the machine context pointer sits 48 bytes
    // into the user context, and its program counter 272 bytes into that.
    // SAFETY: the kernel passes a valid user context to the handler.
    unsafe {
        let machine = *(context.cast::<u8>().add(48).cast::<*mut u8>());
        let pc = machine.add(272).cast::<u64>();
        let base = RUNNING.with(Cell::get) as u64;
        if base != 0 && (base..base + PAGE as u64).contains(&*pc) {
            *pc += 4;
            UNDEFINED.with(|undefined| undefined.set(true));
        } else {
            let default = SignalAction {
                handler: 0,
                mask: 0,
                flags: 0,
            };
            sigaction(signal, &default, std::ptr::null_mut());
        }
    }
}

const PAGE: usize = 1 << 14;

struct Page {
    base: *mut u32,
    len: usize,
}

impl Page {
    fn new() -> Self {
        const PROT_ALL: i32 = 1 | 2 | 4;
        const MAP_PRIVATE_ANON_JIT: i32 = 0x0002 | 0x1000 | 0x0800;
        let len = PAGE;
        static HANDLER: Once = Once::new();
        HANDLER.call_once(|| {
            const SA_SIGINFO: i32 = 0x40;
            let action = SignalAction {
                handler: on_instruction_fault as *const () as usize,
                mask: 0,
                flags: SA_SIGINFO,
            };
            for signal in [SIGILL, SIGBUS, SIGSEGV] {
                // SAFETY: action is valid for this call and the handler touches only
                // the case's state. Installing signal handlers requires the OS API.
                unsafe { sigaction(signal, &action, std::ptr::null_mut()) };
            }
        });
        // SAFETY: an anonymous mapping, checked below.
        let base = unsafe {
            mmap(
                std::ptr::null_mut(),
                len,
                PROT_ALL,
                MAP_PRIVATE_ANON_JIT,
                -1,
                0,
            )
        };
        assert!(base as isize != -1, "mapping a code page");
        Self {
            base: base.cast(),
            len,
        }
    }

    /// Runs `body` between the prologue and epilogue on `state`; false when
    /// the processor does not define one of its instructions.
    fn run(&self, body: &[u32], state: &mut State) -> bool {
        let code: Vec<u32> = PROLOGUE
            .iter()
            .chain(body)
            .chain(&EPILOGUE)
            .copied()
            .collect();
        assert!(code.len() * 4 <= self.len);
        // SAFETY: the page is this thread's to write while write protection
        // is off, and the code saves and restores what the calling
        // convention requires.
        unsafe {
            pthread_jit_write_protect_np(0);
            std::ptr::copy_nonoverlapping(code.as_ptr(), self.base, code.len());
            pthread_jit_write_protect_np(1);
            sys_icache_invalidate(self.base.cast(), code.len() * 4);
            let entry: extern "C" fn(*mut u64) = std::mem::transmute(self.base);
            UNDEFINED.with(|undefined| undefined.set(false));
            RUNNING.with(|running| running.set(self.base as usize));
            entry(state.as_mut_ptr());
            RUNNING.with(|running| running.set(0));
        }
        !UNDEFINED.with(Cell::get)
    }
}

impl Drop for Page {
    fn drop(&mut self) {
        // SAFETY: the mapping made in `new`.
        unsafe { munmap(self.base.cast(), self.len) };
    }
}

fn decode(word: u32) -> Option<a64::Instruction> {
    let bytes = word.to_le_bytes();
    let mut reader = ReaderBuilder::<u64, u8>::read_from(&bytes[..]);
    a64::InstDecoder::default().decode(&mut reader).ok()
}

/// Whether every operand is a usable register, a condition or an immediate;
/// vector registers only from v0 to v7, which the harness loads.
fn register_only(instruction: &a64::Instruction) -> bool {
    instruction.operands.iter().all(|operand| match *operand {
        Operand::Nothing
        | Operand::ConditionCode(_)
        | Operand::Immediate(_)
        | Operand::Imm64(_)
        | Operand::Imm16(_)
        | Operand::ImmediateDouble(_)
        | Operand::ImmShift(..) => true,
        Operand::SIMDRegister(_, number)
        | Operand::SIMDRegisterElements(_, number, _)
        | Operand::SIMDRegisterElementsLane(_, number, ..) => number < 8,
        Operand::Register(_, index) | Operand::RegShift(_, _, _, index) => {
            index == 31 || usable(index.into())
        }
        Operand::RegisterOrSP(_, index) => index != 31 && usable(index.into()),
        _ => false,
    })
}

/// A random instruction from the data-processing groups, which read and
/// write only registers and flags.
fn instruction(seed: u64) -> Option<(u32, a64::Instruction)> {
    let bits = hash(seed, 1) as u32;
    let word = match hash(seed, 2) % 6 {
        // Advanced SIMD on vectors, and on scalars, with the destination and the first
        // source among the registers a case may use.
        4 => (bits & !(0b1111 << 25 | 1 << 31 | 0b11 << 8 | 0b11 << 3)) | (0b0111 << 25),
        5 => {
            (bits & !(0b11 << 30 | 0b1111 << 25 | 0b11 << 8 | 0b11 << 3))
                | (0b01 << 30 | 0b1111 << 25)
        }
        0 => (bits & !(0b111 << 26)) | (0b100 << 26),
        1 => (bits & !(0b111 << 25)) | (0b101 << 25),
        // Scalar floating point: data processing and conversions, and the
        // fused multiply-adds.
        2 => (bits & !(0b1_1111 << 24 | 1 << 30)) | (0b1_1110 << 24),
        _ => (bits & !(0b1_1111 << 24 | 1 << 30)) | (0b1_1111 << 24),
    };
    let decoded = decode(word)?;
    register_only(&decoded).then_some((word, decoded))
}

fn compare(seed: u64) -> u32 {
    const FORMS: [u32; 6] = [
        0xeb00_001f,
        0x6b00_001f,
        0xab00_001f,
        0x2b00_001f,
        0xea00_001f,
        0x6a00_001f,
    ];
    let register = |key| {
        let index = (hash(seed, key) % 28) as u32;
        if index == 18 { 0 } else { index }
    };
    FORMS[(hash(seed, 3) % 6) as usize] | register(4) << 16 | register(5) << 5
}

fn condition(code: u32, nzcv: u64) -> bool {
    let (n, z, c, v) = (
        nzcv >> 31 & 1 == 1,
        nzcv >> 30 & 1 == 1,
        nzcv >> 29 & 1 == 1,
        nzcv >> 28 & 1 == 1,
    );
    let base = match code >> 1 {
        0 => z,
        1 => c,
        2 => n,
        3 => v,
        4 => c && !z,
        5 => n == v,
        _ => n == v && !z,
    };
    if code & 1 == 1 { !base } else { base }
}

fn lift_words(words: &[u32]) -> Option<FunctionIr> {
    lifted(
        Isa::AArch64,
        words.iter().flat_map(|word| word.to_le_bytes()).collect(),
    )
}

fn check_instruction(page: &Page, seed: u64, findings: &mut Findings) {
    // One random instruction, or two, so that one can read the flags or
    // overwrite the operands of the other.
    let mut instructions = Vec::new();
    for (index, salt) in [0, 0x5eed].into_iter().enumerate() {
        if index == 1 && hash(seed, 7) & 1 == 0 {
            break;
        }
        let Some(instruction) = instruction(seed ^ salt) else {
            return;
        };
        instructions.push(instruction);
    }
    check_after_compare(page, seed, &instructions, false, findings);
}

/// Runs `instructions` after a random compare and checks the registers, and
/// every condition after them; a condition the flags leave open counts as
/// a difference when `decided` is set.
fn check_after_compare(
    page: &Page,
    seed: u64,
    instructions: &[(u32, a64::Instruction)],
    decided: bool,
    findings: &mut Findings,
) {
    let setter = compare(seed);
    let body: Vec<u32> = std::iter::once(setter)
        .chain(instructions.iter().map(|(word, _)| *word))
        .collect();
    let kind = instructions
        .iter()
        .map(|(_, decoded)| format!("{:?}", decoded.opcode))
        .collect::<Vec<_>>()
        .join(" then ");
    let Some(ir) = lift_words(&[body.as_slice(), &[RET]].concat()) else {
        return;
    };
    let mut state: State = [0; 46];
    for (index, slot) in state.iter_mut().enumerate().take(28) {
        if usable(index as RegisterIndex) {
            *slot = value(seed, 0x100 + index as u64);
        }
    }
    for half in 0..16 {
        state[VECTORS + half] = float_bits(seed, 0x200 + half as u64);
    }
    state[NZCV] = (hash(seed, 6) & 0xf) << 28;
    let initial = state;
    if !page.run(&body, &mut state) {
        findings.undefined += 1;
        return;
    }
    // Only an instruction the processor defines counts as one to lift.
    if let Some(name) = unsupported(&ir) {
        *findings.unsupported.entry(name).or_default() += 1;
        return;
    }
    findings.tried += 1;

    let registers = registers(&initial);
    let processor = |index: RegisterIndex| match index.checked_sub(vlk_arch::arch::aarch64::V0) {
        Some(half) => state[VECTORS + half as usize],
        None => state[index as usize],
    };
    let name = |index: RegisterIndex| match index.checked_sub(vlk_arch::arch::aarch64::V0) {
        Some(half) if half % 2 == 1 => format!("v{}_hi", half / 2),
        Some(half) => format!("d{}", half / 2),
        None => format!("x{index}"),
    };
    let describe = || {
        let inputs: Vec<String> = registers
            .iter()
            .map(|(index, value)| format!("{}={value:#x}", name(*index)))
            .collect();
        let code: Vec<String> = body
            .iter()
            .map(|word| {
                let text = decode(*word).map(|d| d.to_string()).unwrap_or_default();
                format!("{text} ({word:#010x})")
            })
            .collect();
        format!(
            "{}\n  in: {}\n{}",
            code.join(" ; "),
            inputs.join(" "),
            ir.render()
        )
    };
    if let Some(differ) = register_differences(&ir, &registers, processor, name, |index, a, b| {
        if index >= vlk_arch::arch::aarch64::V0 {
            same_float_bits(a, b)
        } else {
            a == b
        }
    }) {
        Findings::note(&mut findings.registers, kind, || {
            format!("{}\n  {differ}", describe())
        });
        return;
    }

    // b.<cond> +12; mov x0, #0; ret; mov x0, #1; ret
    let setter_kind = decode(setter).map_or(String::new(), |d| format!("{:?}", d.opcode));
    for code in 0..14 {
        let tail = [0x5400_0060 | code, 0xd280_0000, RET, 0xd280_0020, RET];
        let Some(ir) = lift_words(&[body.as_slice(), &tail].concat()) else {
            Findings::note(&mut findings.unknown, kind.clone(), String::new);
            continue;
        };
        if branches_on_unknown_flags(&ir) {
            if decided {
                Findings::note(
                    &mut findings.conditions,
                    format!("{kind}, condition {code} left open"),
                    || ir.render(),
                );
            }
            Findings::note(
                &mut findings.unknown,
                format!("{kind}, condition {code}"),
                || ir.render(),
            );
            continue;
        }
        let expected = condition(code, state[NZCV]);
        if let Some(differ) = condition_differs(&ir, &registers, expected) {
            Findings::note(
                &mut findings.conditions,
                format!("{setter_kind} then {kind}, condition {code}"),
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

#[test]
fn lifted_instructions_match_the_processor() {
    let page = Page::new();
    let mut findings = Findings::default();
    for seed in 0..200_000 {
        check_instruction(&page, seed, &mut findings);
    }
    findings.assert_agreement(0);
}

#[test]
fn flags_after_a_sum_or_difference_with_carry_match_the_processor() {
    let page = Page::new();
    let mut findings = Findings::default();
    // adc, adcs, sbc and sbcs, on w and x registers; the flag-setting forms
    // also into the zero register, as after a compare of the lower words.
    const FORMS: [u32; 8] = [
        0x1a00_0000,
        0x3a00_0000,
        0x5a00_0000,
        0x7a00_0000,
        0x9a00_0000,
        0xba00_0000,
        0xda00_0000,
        0xfa00_0000,
    ];
    for seed in 0..4_000 {
        let register = |key| {
            let index = (hash(seed, key) % 28) as u32;
            if index == 18 { 0 } else { index }
        };
        let form = FORMS[(hash(seed, 8) % 8) as usize];
        let destination = if form & 1 << 29 != 0 && hash(seed, 12).is_multiple_of(4) {
            31
        } else {
            register(11)
        };
        let word = form | register(9) << 16 | register(10) << 5 | destination;
        let decoded = decode(word).expect("a defined encoding");
        check_after_compare(
            &page,
            seed,
            &[(word, decoded)],
            word & 1 << 29 != 0,
            &mut findings,
        );
    }
    findings.assert_agreement(0);
}

#[test]
fn flag_changes_and_bounded_roundings_match_the_processor() {
    let page = Page::new();
    let mut findings = Findings::default();
    for word in [
        0xba02_842fu32, // rmif x1, #5, #15
        0xba1f_8426,    // rmif x1, #63, #6
        0xba00_0449,    // rmif x2, #0, #9
        0x3a00_082d,    // setf8 w1
        0x3a00_484d,    // setf16 w2
        0xd500_401f,    // cfinv
        0xd500_403f,    // xaflag
        0xd500_405f,    // axflag
        0x1e7e_0020,    // fjcvtzs w0, d1
        0x1e28_c020,    // frint32x s0, s1
        0x1e68_4020,    // frint32z d0, d1
        0x1e69_c020,    // frint64x d0, d1
        0x4e21_f820,    // frint64z v0.4s, v1.4s
        0x6e61_e820,    // frint32x v0.2d, v1.2d
    ] {
        let instruction = crate::lift::aarch64::decode_word(word.to_le_bytes());
        assert_ne!(instruction.opcode, a64::Opcode::Invalid, "{word:#x}");
        let instruction = [(word, instruction)];
        for seed in 0..1_000 {
            check_after_compare(&page, seed, &instruction, true, &mut findings);
        }
    }
    assert!(
        findings.unsupported.is_empty(),
        "{:?}",
        findings.unsupported
    );
    findings.assert_agreement(0);
}

#[test]
fn sqdmulh_vector_results_match_the_processor() {
    struct RestoreFpsr(u64);
    impl Drop for RestoreFpsr {
        fn drop(&mut self) {
            // SAFETY: restores only this thread's saved floating-point status.
            unsafe {
                std::arch::asm!("msr fpsr, {}", in(reg) self.0, options(nomem, nostack, preserves_flags))
            };
        }
    }
    let saved: u64;
    // SAFETY: reads this thread's status without changing it.
    unsafe {
        std::arch::asm!("mrs {}, fpsr", out(reg) saved, options(nomem, nostack, preserves_flags))
    };
    let _restore = RestoreFpsr(saved);
    let page = Page::new();
    let mut checked = 0;
    for (bits, full, base) in [
        (16u32, false, 0x0e60_b400),
        (16, true, 0x4e60_b400),
        (32, false, 0x0ea0_b400),
        (32, true, 0x4ea0_b400),
    ] {
        let limit = 1i64 << (bits - 1);
        let edges = [
            -limit,
            -limit + 1,
            -limit / 2,
            -1,
            0,
            1,
            limit / 2,
            limit - 2,
            limit - 1,
        ];
        for (d, n, m) in [(0, 1, 2), (1, 1, 2), (2, 1, 2), (0, 1, 1), (1, 1, 1)] {
            let word = base | m << 16 | n << 5 | d;
            let decoded = decode(word).expect("valid SQDMULH encoding");
            assert_eq!(decoded.opcode, a64::Opcode::SQDMULH);
            let ir = lift_words(&[word, RET]).expect("SQDMULH lift");
            assert!(unsupported(&ir).is_none(), "{}", ir.render());
            for row in 0..if n == m { 9 } else { 81 } {
                let mut state: State = std::array::from_fn(|index| hash(0x5eed, index as u64));
                state[NZCV] = (checked as u64 & 0xf) << 28;
                let mut fill = |number: RegisterIndex, second: bool| {
                    for half in 0..if full { 2 } else { 1 } {
                        let mut value = 0;
                        for lane in 0..64 / bits as usize {
                            let position = half * (64 / bits as usize) + lane;
                            let index = if second {
                                row / 9 + 3 * position
                            } else {
                                row % 9 + position
                            };
                            let element = edges[index % edges.len()] as u64 & ((1u64 << bits) - 1);
                            value |= element << (lane * bits as usize);
                        }
                        state[VECTORS + 2 * number as usize + half] = value;
                    }
                };
                fill(n, false);
                if n != m {
                    fill(m, true);
                }
                let initial = state;
                assert!(
                    page.run(&[word], &mut state),
                    "processor rejected {decoded} ({word:#010x})"
                );
                assert_eq!(state[NZCV], initial[NZCV], "{decoded}, row {row}: NZCV");
                let registers = registers(&initial);
                let setup = super::setup(&registers);
                let (after, memory) =
                    eval::state_after(&ir, &setup).expect("modeled SQDMULH result");
                assert!(memory.is_empty());
                for &(index, start) in &registers {
                    let actual = match index.checked_sub(vlk_arch::arch::aarch64::V0) {
                        Some(half) => state[VECTORS + half as usize],
                        None => state[index as usize],
                    };
                    assert_eq!(
                        after.get(&index).copied().unwrap_or(start),
                        actual,
                        "{decoded} ({word:#010x}), row {row}, register {index}"
                    );
                }
                checked += 1;
            }
        }
    }
    assert_eq!(checked, 1044);
    eprintln!("{checked} SQDMULH vector result cases agree; FPSR.QC is outside the IR comparison");
}

/// The pointer registers memory cases address through; they point into the
/// middle of the buffer, and every other register holds a small value.
const POINTERS: [RegisterIndex; 4] = [1, 2, 3, 4];
const BUFFER: usize = 8192;

/// Whether a load or store addresses only through a pointer register within the
/// buffer, and is not one the architecture leaves unpredictable (a written-back base
/// that is also loaded or stored).
fn buffer_access(instruction: &a64::Instruction) -> bool {
    use a64::Opcode as O;
    let plain = matches!(
        instruction.opcode,
        O::LDR
            | O::LDRB
            | O::LDRH
            | O::LDRSB
            | O::LDRSH
            | O::LDRSW
            | O::STR
            | O::STRB
            | O::STRH
            | O::LDUR
            | O::LDURB
            | O::LDURH
            | O::LDURSB
            | O::LDURSH
            | O::LDURSW
            | O::STUR
            | O::STURB
            | O::STURH
            | O::LDP
            | O::STP
            | O::LDPSW
            | O::LDNP
            | O::STNP
            | O::LD1
            | O::LD2
            | O::LD3
            | O::LD4
            | O::ST1
            | O::ST2
            | O::ST3
            | O::ST4
            | O::LD1R
            | O::LD2R
            | O::LD3R
            | O::LD4R
    );
    let mut base = None;
    let mut writeback = false;
    let mut data_registers = Vec::new();
    let operands_fit = instruction.operands.iter().all(|operand| match *operand {
        Operand::Nothing => true,
        Operand::Register(_, index) | Operand::RegisterOrSP(_, index) => {
            data_registers.push(index);
            index == 31 || usable(index.into()) && !POINTERS.contains(&index.into())
        }
        Operand::SIMDRegister(_, number) => number < 8,
        Operand::SIMDRegisterGroup(_, number, _, count)
        | Operand::SIMDRegisterGroupLane(number, _, count, _) => number + u16::from(count) <= 8,
        Operand::RegPreIndex(reg, offset, back) => {
            base = Some(reg);
            writeback = back;
            offset.unsigned_abs() <= 2048
        }
        Operand::RegPostIndex(reg, offset) => {
            base = Some(reg);
            writeback = true;
            offset.unsigned_abs() <= 2048
        }
        Operand::RegPostIndexReg(reg, index) => {
            base = Some(reg);
            writeback = true;
            usable(index.into()) && !POINTERS.contains(&index.into()) && index != 31
        }
        Operand::RegRegOffset(reg, index, ..) => {
            base = Some(reg);
            usable(index.into()) && !POINTERS.contains(&index.into()) && index != 31
        }
        _ => false,
    });
    let pair_loads_one = matches!(instruction.opcode, O::LDP | O::LDPSW | O::LDNP)
        && data_registers.len() == 2
        && data_registers[0] == data_registers[1];
    plain
        && operands_fit
        && !pair_loads_one
        && base.is_some_and(|base| POINTERS.contains(&base.into()))
        && !(writeback && base.is_some_and(|base| data_registers.contains(&base)))
}

fn memory_instruction(seed: u64) -> Option<(u32, a64::Instruction)> {
    let structures = [
        0x4cdf_a140u32,
        0x4dcb_8540,
        0x4d9f_8540,
        0x4cdf_0d40,
        0x4dff_e940,
        0x0d40_c140,
    ];
    if let Some(word) = structures.get(seed as usize) {
        let word = (word & !(31 << 5)) | (POINTERS[0] << 5);
        let decoded = decode(word)?;
        return buffer_access(&decoded).then_some((word, decoded));
    }
    // Loads and stores: bit 27 set and bit 25 clear, with a pointer register
    // as the base every form names in bits 5 to 9.
    let base = POINTERS[(hash(seed, 2) % 4) as usize] as u32;
    let word = ((hash(seed, 1) as u32 | 1 << 27) & !(1 << 25) & !(0x1f << 5)) | base << 5;
    let decoded = decode(word)?;
    buffer_access(&decoded).then_some((word, decoded))
}

#[test]
fn lifted_memory_accesses_match_the_processor() {
    let page = Page::new();
    let mut findings = Findings::default();
    let mut buffer = vec![0u8; BUFFER];
    let middle = buffer.as_ptr() as u64 + (BUFFER / 2) as u64;
    for seed in 0..60_000u64 {
        let Some((word, decoded)) = memory_instruction(seed) else {
            continue;
        };
        let Some(ir) = lift_words(&[word, RET]) else {
            Findings::note(&mut findings.unknown, format!("{decoded:?}"), String::new);
            continue;
        };
        if let Some(name) = unsupported(&ir) {
            *findings.unsupported.entry(name).or_default() += 1;
            continue;
        }
        let mut state: State = [0; 46];
        for (index, slot) in state.iter_mut().enumerate().take(28) {
            if POINTERS.contains(&(index as RegisterIndex)) {
                *slot = middle + hash(seed, 0x300 + index as u64) % 256;
            } else if usable(index as RegisterIndex) {
                *slot = hash(seed, 0x100 + index as u64) % 64;
            }
        }
        for half in 0..16 {
            state[VECTORS + half] = float_bits(seed, 0x200 + half as u64);
        }
        for (index, byte) in buffer.iter_mut().enumerate() {
            *byte = hash(seed, 0x400 + index as u64) as u8;
        }
        let initial = state;
        let before = buffer.clone();
        if !page.run(&[word], &mut state) {
            findings.undefined += 1;
            continue;
        }
        findings.tried += 1;
        let registers = registers(&initial);
        let words: Vec<(u64, u64)> = before
            .chunks(8)
            .enumerate()
            .map(|(index, chunk)| {
                (
                    buffer.as_ptr() as u64 + index as u64 * 8,
                    u64::from_le_bytes(chunk.try_into().expect("8 bytes")),
                )
            })
            .collect();
        let setup = eval::Setup {
            registers: &registers,
            memory: &words,
            step_limit: 100,
            ..Default::default()
        };
        let kind = format!("{:?}", decoded.opcode);
        let describe = || format!("{decoded} ({word:#010x})\n{}", ir.render());
        let (after, memory) = match eval::state_after(&ir, &setup) {
            Ok(state) => state,
            Err(reason) => {
                Findings::note(&mut findings.registers, kind, || {
                    format!("{}\n  {reason}", describe())
                });
                continue;
            }
        };
        let processor = |index: RegisterIndex| match index.checked_sub(vlk_arch::arch::aarch64::V0)
        {
            Some(half) => state[VECTORS + half as usize],
            None => state[index as usize],
        };
        let mut differ: Vec<String> = registers
            .iter()
            .filter_map(|(index, start)| {
                let lifted = after.get(index).copied().unwrap_or(*start);
                (lifted != processor(*index)).then(|| {
                    format!(
                        "register {index}: lifted {lifted:#x}, processor {:#x}",
                        processor(*index)
                    )
                })
            })
            .collect();
        for (offset, real) in buffer.iter().enumerate() {
            let address = buffer.as_ptr() as u64 + offset as u64;
            let lifted = memory.get(&address).copied().unwrap_or(before[offset]);
            if lifted != *real {
                differ.push(format!(
                    "byte {offset:#x}: lifted {lifted:#x}, processor {real:#x}"
                ));
            }
        }
        if !differ.is_empty() {
            Findings::note(&mut findings.registers, kind, || {
                format!("{}\n  {}", describe(), differ.join("\n  "))
            });
        }
    }
    findings.assert_agreement(0);
}

#[test]
fn scalar_half_immediates_match_the_processor_without_status_changes() {
    struct RestoreEnvironment {
        control: u64,
        status: u64,
    }
    impl Drop for RestoreEnvironment {
        fn drop(&mut self) {
            // SAFETY: restores this thread's original floating-point environment.
            unsafe {
                std::arch::asm!("msr fpcr, {control}", "msr fpsr, {status}",
                    control = in(reg) self.control, status = in(reg) self.status,
                    options(nomem, nostack, preserves_flags));
            }
        }
    }
    let control: u64;
    let status: u64;
    // SAFETY: reads only this thread's floating-point environment.
    unsafe {
        std::arch::asm!("mrs {control}, fpcr", "mrs {status}, fpsr",
            control = out(reg) control, status = out(reg) status,
            options(nomem, nostack, preserves_flags));
    }
    let _restore = RestoreEnvironment { control, status };
    let modes = [
        0,
        1 << 22,
        2 << 22,
        3 << 22,
        1 << 25,
        1 << 19,
        1 << 24,
        1 << 26,
    ];
    let mode_mask = (3 << 22) | (1 << 25) | (1 << 19) | (1 << 24) | (1 << 26);
    let page = Page::new();
    let mut checked = 0;
    let mut observed_modes = std::collections::BTreeSet::new();
    for (profile, mode) in modes.into_iter().enumerate() {
        let requested = (control & !mode_mask) | mode;
        let actual_control: u64;
        let requested_status =
            (status & !0x0800_009f) | if profile % 2 == 0 { 0x0800_009f } else { 0 };
        // SAFETY: changes only documented mode/status bits, restored on drop.
        unsafe {
            std::arch::asm!("msr fpcr, {requested}", "msr fpsr, {status}", "mrs {actual}, fpcr",
                requested = in(reg) requested, status = in(reg) requested_status,
                actual = out(reg) actual_control,
                options(nomem, nostack, preserves_flags));
        }
        observed_modes.insert(actual_control & mode_mask);
        for immediate in 0u32..256 {
            let bit = u64::from(immediate >> 6 & 1);
            let expected = u64::from(immediate >> 7) << 15
                | (bit ^ 1) << 14
                | (bit * 3) << 12
                | u64::from(immediate & 63) << 6;
            for destination in 0..8 {
                let word = 0x1ee0_1000 | immediate << 13 | destination;
                let ir = lift_words(&[word, RET]).expect("a scalar half immediate move");
                assert!(unsupported(&ir).is_none(), "{}", ir.render());
                let mut state: State = std::array::from_fn(|index| hash(0x5eed, index as u64));
                state[NZCV] = (checked as u64 & 15) << 28;
                let initial = state;
                let before_status: u64;
                // SAFETY: reads this thread's status immediately before execution.
                unsafe {
                    std::arch::asm!("mrs {}, fpsr", out(reg) before_status,
                        options(nomem, nostack, preserves_flags));
                }
                assert!(
                    page.run(&[word], &mut state),
                    "processor rejected {word:#010x}, FPCR={actual_control:#x}"
                );
                let after_status: u64;
                let after_control: u64;
                // SAFETY: reads this thread's environment after execution.
                unsafe {
                    std::arch::asm!("mrs {status}, fpsr", "mrs {control}, fpcr",
                        status = out(reg) after_status, control = out(reg) after_control,
                        options(nomem, nostack, preserves_flags));
                }
                assert_eq!(after_status, before_status, "{word:#010x}: FPSR");
                assert_eq!(after_control, actual_control, "{word:#010x}: FPCR");
                assert_eq!(state[NZCV], initial[NZCV], "{word:#010x}: NZCV");
                let registers = registers(&initial);
                let setup = super::setup(&registers);
                let (after, memory) = eval::state_after(&ir, &setup).expect("a complete move");
                assert!(memory.is_empty());
                for &(index, start) in &registers {
                    let processor = match index.checked_sub(vlk_arch::arch::aarch64::V0) {
                        Some(half) => state[VECTORS + half as usize],
                        None => state[index as usize],
                    };
                    let wanted = if index == vlk_arch::arch::aarch64::V0 + 2 * destination {
                        expected
                    } else if index == vlk_arch::arch::aarch64::V0 + 2 * destination + 1 {
                        0
                    } else {
                        start
                    };
                    assert_eq!(
                        processor, wanted,
                        "{word:#010x}, FPCR={actual_control:#x}, register {index}: processor"
                    );
                    assert_eq!(
                        after.get(&index).copied().unwrap_or(start),
                        processor,
                        "{word:#010x}, FPCR={actual_control:#x}, register {index}: IR"
                    );
                }
                checked += 1;
            }
        }
    }
    assert_eq!(checked, 16384);
    assert!(
        observed_modes
            .iter()
            .filter(|mode| **mode & !(3 << 22) == 0)
            .count()
            >= 4
    );
    eprintln!(
        "{checked} exact scalar half immediate cases; observed FPCR mode bits {observed_modes:x?}"
    );
}

#[test]
fn table_shift_and_aes_results_match_the_processor() {
    let page = Page::new();
    for word in [
        0x6ee2_4420,
        0x6e22_4420,
        0x4e00_2000,
        0x0e00_7020,
        0x4e28_4820,
        0x4e28_6800,
        0x4e28_5820, // aesd v0.16b, v1.16b
        0x4e28_7820, // aesimc v0.16b, v1.16b
        0x4e02_0020, // tbl v0.16b, {v1.16b}, v2.16b
        0x4e02_6060, // tbl v0.16b, {v3.16b-v6.16b}, v2.16b
        0x4e02_1020, // tbx v0.16b, {v1.16b}, v2.16b
        0x4ee2_4420, // sshl v0.2d, v1.2d, v2.2d
        0x4e22_4420, // sshl v0.16b, v1.16b, v2.16b
        0x6ea2_b420, // sqrdmulh v0.4s, v1.4s, v2.4s
        0x5e62_b420, // sqdmulh h0, h1, h2
        0x5ea2_b420, // sqdmulh s0, s1, s2
        0x7e62_b420, // sqrdmulh h0, h1, h2
        0x7ea2_b420, // sqrdmulh s0, s1, s2
        0x5f52_c020, // sqdmulh h0, h1, v2.h[1]
        0x5fa2_d020, // sqrdmulh s0, s1, v2.s[1]
        0x4f42_c020, // sqdmulh v0.8h, v1.8h, v2.h[0]
        0x0fa2_c820, // sqdmulh v0.2s, v1.2s, v2.s[3]
        0x4f42_d020, // sqrdmulh v0.8h, v1.8h, v2.h[0]
        0x0ee2_e020, // pmull v0.1q, v1.1d, v2.1d
        0x4ee0_e020, // pmull2 v0.1q, v1.2d, v0.2d
        0x0e22_e020, // pmull v0.8h, v1.8b, v2.8b
        0x4e22_e020, // pmull2 v0.8h, v1.16b, v2.16b
        0x6e22_9c20, // pmul v0.16b, v1.16b, v2.16b
        0x4e82_9420, // sdot v0.4s, v1.16b, v2.16b
        0x6e82_9420, // udot v0.4s, v1.16b, v2.16b
        0x4f82_e020, // sdot v0.4s, v1.16b, v2.4b[0]
        0x0f0f_9420, // sqshrn v0.8b, v1.8h, #1
        0x4f0f_9c20, // sqrshrn2 v0.16b, v1.8h, #1
        0x2f0f_8420, // sqshrun v0.8b, v1.8h, #1
        0x2f0f_8c20, // sqrshrun v0.8b, v1.8h, #1
        0x2f0f_9420, // uqshrn v0.8b, v1.8h, #1
        0x2f0f_9c20, // uqrshrn v0.8b, v1.8h, #1
        0x4e22_4c20, // sqshl v0.16b, v1.16b, v2.16b
        0x6ee2_4c20, // uqshl v0.2d, v1.2d, v2.2d
        0x4ea2_5c20, // sqrshl v0.4s, v1.4s, v2.4s
        0x2e62_5c20, // uqrshl v0.4h, v1.4h, v2.4h
        0x4e62_5420, // srshl v0.8h, v1.8h, v2.8h
        0x6ee2_5420, // urshl v0.2d, v1.2d, v2.2d
        0x4f13_7420, // sqshl v0.8h, v1.8h, #3
        0x2f27_7420, // uqshl v0.2s, v1.2s, #7
        0x6f0a_6420, // sqshlu v0.16b, v1.16b, #2
        0x5f45_7420, // sqshl d0, d1, #5
        0x5e22_4c20, // sqshl b0, b1, b2
        0x7ea2_5c20, // uqrshl s0, s1, s2
        0x7f10_6420, // sqshlu h0, h1, #0
        0x5ee2_5420, // srshl d0, d1, d2
        0x0e62_d020, // sqdmull v0.4s, v1.4h, v2.4h
        0x4ea2_d020, // sqdmull2 v0.2d, v1.4s, v2.4s
        0x0ea2_9020, // sqdmlal v0.2d, v1.2s, v2.2s
        0x4f72_3020, // sqdmlal2 v0.4s, v1.8h, v2.h[3]
        0x0e62_b020, // sqdmlsl v0.4s, v1.4h, v2.4h
        0x5e62_d020, // sqdmull s0, h1, h2
        0x5fa2_b020, // sqdmull d0, s1, v2.s[1]
        0x5ea2_9020, // sqdmlal d0, s1, s2
        0x5e62_b020, // sqdmlsl s0, h1, h2
        0x6e42_8420, // sqrdmlah v0.8h, v1.8h, v2.8h
        0x2e82_8420, // sqrdmlah v0.2s, v1.2s, v2.2s
        0x6e82_8c20, // sqrdmlsh v0.4s, v1.4s, v2.4s
        0x2f52_f020, // sqrdmlsh v0.4h, v1.4h, v2.h[1]
        0x7e82_8420, // sqrdmlah s0, s1, s2
        0x7e42_8c20, // sqrdmlsh h0, h1, h2
        0x4e20_3820, // suqadd v0.16b, v1.16b
        0x4ee0_3820, // suqadd v0.2d, v1.2d
        0x6e60_3820, // usqadd v0.8h, v1.8h
        0x7e20_3820, // usqadd b0, b1
        0x5ea0_3820, // suqadd s0, s1
        0x5e22_0c20, // sqadd b0, b1, b2
        0x7e62_0c20, // uqadd h0, h1, h2
        0x5ea2_2c20, // sqsub s0, s1, s2
        0x7e22_2c20, // uqsub b0, b1, b2
        0x7e20_7820, // sqneg b0, b1
        0x5e60_7820, // sqabs h0, h1
        0x5e21_4820, // sqxtn b0, h1
        0x7ea1_2820, // sqxtun s0, d1
        0x7e61_4820, // uqxtn h0, s1
        0x5f0d_9420, // sqshrn b0, h1, #3
        0x5f39_9c20, // sqrshrn s0, d1, #7
        0x7f17_8420, // sqshrun h0, s1, #9
        0x7f08_9c20, // uqrshrn b0, h1, #8
        0x5e02_0020, // sha1c q0, s1, v2.4s
        0x5e02_1020, // sha1p q0, s1, v2.4s
        0x5e02_2020, // sha1m q0, s1, v2.4s
        0x5e28_0820, // sha1h s0, s1
        0x5e02_3020, // sha1su0 v0.4s, v1.4s, v2.4s
        0x5e28_1820, // sha1su1 v0.4s, v1.4s
        0x5e02_4020, // sha256h q0, q1, v2.4s
        0x5e02_5020, // sha256h2 q0, q1, v2.4s
        0x5e28_2820, // sha256su0 v0.4s, v1.4s
        0x5e02_6020, // sha256su1 v0.4s, v1.4s, v2.4s
        0x5e00_6000, // sha256su1 v0.4s, v0.4s, v0.4s
        0xce62_8020, // sha512h q0, q1, v2.2d
        0xce60_8000, // sha512h q0, q0, v0.2d
        0xce62_8420, // sha512h2 q0, q1, v2.2d
        0xcec0_8020, // sha512su0 v0.2d, v1.2d
        0xce62_8820, // sha512su1 v0.2d, v1.2d, v2.2d
        0xce02_0c20, // eor3 v0.16b, v1.16b, v2.16b, v3.16b
        0xce22_0c20, // bcax v0.16b, v1.16b, v2.16b, v3.16b
        0xce62_8c20, // rax1 v0.2d, v1.2d, v2.2d
        0xce82_3420, // xar v0.2d, v1.2d, v2.2d, #13
        0xce82_0020, // xar v0.2d, v1.2d, v2.2d, #0
    ] {
        let ir = lift_words(&[word, RET]).expect("SIMD lift");
        assert!(unsupported(&ir).is_none(), "{}", ir.render());
        for seed in 0..256 {
            let mut state = [0; 46];
            for half in 0..16 {
                state[VECTORS + half] = match seed {
                    0 => 0,
                    1 => u64::MAX,
                    2 => 0x807f_403f_201f_100f,
                    3 => 0x8000_0000_8000_8000,
                    4 => 0x8000_0000_8000_0000,
                    _ => hash(seed, half as u64),
                };
            }
            let registers: Vec<_> = (0..16)
                .map(|half| {
                    (
                        vlk_arch::arch::aarch64::V0 + half as RegisterIndex,
                        state[VECTORS + half],
                    )
                })
                .collect();
            assert!(page.run(&[word], &mut state), "{word:08x}");
            let (after, _) =
                eval::state_after(&ir, &super::setup(&registers)).expect("SIMD evaluation");
            for (index, initial) in registers {
                assert_eq!(
                    after.get(&index).copied().unwrap_or(initial),
                    state[VECTORS + (index - vlk_arch::arch::aarch64::V0) as usize],
                    "{word:08x}, seed {seed}, register {index}"
                );
            }
        }
    }
}

/// Conversions of halves, alone and in vectors, and what a compare of two decides.
#[test]
fn conversions_of_halves_match_the_processor() {
    let page = Page::new();
    let singles = |a: f32, b: f32| u64::from(a.to_bits()) | u64::from(b.to_bits()) << 32;
    let values = [
        0,
        u64::MAX,
        1.5f64.to_bits(),
        (-2.5f64).to_bits(),
        65504f64.to_bits(),
        65520f64.to_bits(),
        2f64.powi(-25).to_bits(),
        (-1e-300f64).to_bits(),
        f64::NEG_INFINITY.to_bits(),
        0x7ff4_0000_0000_0001,
        singles(1.5, -65519.0),
        singles(65520.0, 2f32.powi(-14)),
        singles(f32::INFINITY, 1e-7),
        // Halves: numbers, the infinities, the least and signaling NaNs.
        0x3e00_c100_7bff_0400,
        0x7c00_fc00_0001_83ff,
        0x7d01_fd01_7e01_8000,
        2049,
        65520,
        -2049i64 as u64,
        i64::MAX as u64,
    ];
    for words in [
        &[0x1e23_c020][..],          // fcvt h0, s1
        &[0x1e63_c020],              // fcvt h0, d1
        &[0x1ee2_4020],              // fcvt s0, h1
        &[0x1ee2_c020],              // fcvt d0, h1
        &[0x0e21_6820],              // fcvtn v0.4h, v1.4s
        &[0x4e21_6820],              // fcvtn2 v0.8h, v1.4s
        &[0x0e21_7820],              // fcvtl v0.4s, v1.4h
        &[0x4e21_7820],              // fcvtl2 v0.4s, v1.8h
        &[0x1ee2_0020],              // scvtf h0, w1
        &[0x9ee3_0020],              // ucvtf h0, x1
        &[0x1ec2_f020],              // scvtf h0, w1, #4
        &[0x1ef8_0020],              // fcvtzs w0, h1
        &[0x9ef9_0020],              // fcvtzu x0, h1
        &[0x1ee0_0020],              // fcvtns w0, h1
        &[0x9ee5_0020],              // fcvtau x0, h1
        &[0x1ed8_f420],              // fcvtzs w0, h1, #3
        &[0x1ee1_2040, 0x1a9f_97e0], // fcmp h2, h1; cset w0, hi
        &[0x1ee0_2028, 0x1a9f_57e0], // fcmp h1, #0.0; cset w0, mi
        // fcmp h2, h1; fccmp h1, h2, #5, ne; cset w0, hi
        &[0x1ee1_2040, 0x1ee2_1425, 0x1a9f_97e0],
        &[0x1ee1_2040, 0x1ee2_1c20], // fcmp h2, h1; fcsel h0, h1, h2, ne
    ] {
        let ir = lift_words(&[words, &[RET]].concat()).expect("lifts");
        assert!(unsupported(&ir).is_none(), "{words:08x?}: {}", ir.render());
        for a in values {
            for b in values {
                let mut state = [0; 46];
                state[0] = b;
                state[1] = a;
                state[VECTORS..VECTORS + 6].copy_from_slice(&[b, a, a, b, b, a]);
                let registers = registers(&state);
                assert!(page.run(words, &mut state), "{words:08x?}");
                let (after, _) =
                    eval::state_after(&ir, &super::setup(&registers)).expect("evaluation");
                let v0 = vlk_arch::arch::aarch64::V0;
                for (register, processor) in [
                    (0, state[0]),
                    (v0, state[VECTORS]),
                    (v0 + 1, state[VECTORS + 1]),
                ] {
                    assert_eq!(
                        after[&register], processor,
                        "{words:08x?} of {a:#x} and {b:#x}, register {register}"
                    );
                }
            }
        }
    }
}

/// The extended product, the narrowing to odd, extremes across a vector and arithmetic on
/// halves.
#[test]
fn float_forms_match_the_processor() {
    let page = Page::new();
    let singles = |a: f32, b: f32| u64::from(a.to_bits()) | u64::from(b.to_bits()) << 32;
    let mut values = vec![
        0,
        1 << 63,
        1.5f64.to_bits(),
        // Between two singles, near and halfway, and past the range at either end.
        (1.0 + 2f64.powi(-40)).to_bits(),
        (-1.0 - 2f64.powi(-24)).to_bits(),
        1e300f64.to_bits(),
        (-1e-300f64).to_bits(),
        1e-40f64.to_bits(),
        f64::NEG_INFINITY.to_bits(),
        0x7ff4_0000_0000_0001,
        0xfff8_0000_0000_0007,
        singles(f32::INFINITY, -0.0),
        singles(-0.0, f32::NEG_INFINITY),
        singles(2.5, f32::MAX),
        singles(f32::from_bits(0x7fa0_0001), -3.0),
        // Halves: numbers, both zeros, the infinities, the least, NaNs of both kinds.
        0x3e00_c100_7bff_0400,
        0x7c00_8000_0000_fc00,
        0x0000_7c00_fc00_8000,
        0x7d01_fe01_0001_83ff,
        0x3c00_3c01_4248_b555,
        0xfd02_3800_7e05_4900,
    ];
    values.extend((0..12).map(|index| hash(0x4a1f, index)));
    for word in [
        0x5e62_dc20, // fmulx d0, d1, d2
        0x5e22_dc20, // fmulx s0, s1, s2
        0x5e42_1c20, // fmulx h0, h1, h2
        0x4e62_dc20, // fmulx v0.2d, v1.2d, v2.2d
        0x4e22_dc20, // fmulx v0.4s, v1.4s, v2.4s
        0x0e22_dc20, // fmulx v0.2s, v1.2s, v2.2s
        0x4e42_1c20, // fmulx v0.8h, v1.8h, v2.8h
        0x7fc2_9820, // fmulx d0, d1, v2.d[1]
        0x7fa2_9820, // fmulx s0, s1, v2.s[3]
        0x6fa2_9020, // fmulx v0.4s, v1.4s, v2.s[1]
        0x6f12_9820, // fmulx v0.8h, v1.8h, v2.h[5]
        0x7e61_6820, // fcvtxn s0, d1
        0x2e61_6820, // fcvtxn v0.2s, v1.2d
        0x6e61_6820, // fcvtxn2 v0.4s, v1.2d
        0x0f03_ff00, // fmov v0.4h, #1.5
        0x4f06_fc00, // fmov v0.8h, #-0.125
        0x1ee2_2820, // fadd h0, h1, h2
        0x1ee2_3820, // fsub h0, h1, h2
        0x1ee2_0820, // fmul h0, h1, h2
        0x1ee2_1820, // fdiv h0, h1, h2
        0x1ee2_8820, // fnmul h0, h1, h2
        0x1ee2_4820, // fmax h0, h1, h2
        0x1ee2_5820, // fmin h0, h1, h2
        0x1ee2_6820, // fmaxnm h0, h1, h2
        0x1ee2_7820, // fminnm h0, h1, h2
        0x1ee1_c020, // fsqrt h0, h1
        0x1ee0_c020, // fabs h0, h1
        0x1ee1_4020, // fneg h0, h1
        0x5f32_9820, // fmul h0, h1, v2.h[7]
        0x1fc2_0c20, // fmadd h0, h1, h2, h3
        0x1fc2_8c20, // fmsub h0, h1, h2, h3
        0x1fe2_0c20, // fnmadd h0, h1, h2, h3
        0x1fe2_8c20, // fnmsub h0, h1, h2, h3
        0x7ec2_1420, // fabd h0, h1, h2
        0x5e42_2420, // fcmeq h0, h1, h2
        0x7ec2_2c20, // facgt h0, h1, h2
        0x5e42_3c20, // frecps h0, h1, h2
        0x5ec2_3c20, // frsqrts h0, h1, h2
        0x1ee4_4020, // frintn h0, h1
        0x1ee6_4020, // frinta h0, h1
        0x1ee5_4020, // frintm h0, h1
        0x1ee4_c020, // frintp h0, h1
        0x1ee5_c020, // frintz h0, h1
        0x7e79_a820, // fcvtnu h0, h1
        0x5ef9_b820, // fcvtzs h0, h1
        0x5f1b_fc20, // fcvtzs h0, h1, #5
        0x5e79_d820, // scvtf h0, h1
        0x7f1d_e420, // ucvtf h0, h1, #3
        0x1ec3_e420, // ucvtf h0, w1, #7
        0x9ee2_0020, // scvtf h0, x1
        0x4e42_1420, // fadd v0.8h, v1.8h, v2.8h
        0x0e42_1420, // fadd v0.4h, v1.4h, v2.4h
        0x4ec2_1420, // fsub v0.8h, v1.8h, v2.8h
        0x6e42_1c20, // fmul v0.8h, v1.8h, v2.8h
        0x4f32_9020, // fmul v0.8h, v1.8h, v2.h[3]
        0x6e42_3c20, // fdiv v0.8h, v1.8h, v2.8h
        0x6ef9_f820, // fsqrt v0.8h, v1.8h
        0x4ef8_f820, // fabs v0.8h, v1.8h
        0x6ef8_f820, // fneg v0.8h, v1.8h
        0x4e42_3420, // fmax v0.8h, v1.8h, v2.8h
        0x4ec2_3420, // fmin v0.8h, v1.8h, v2.8h
        0x4e42_0420, // fmaxnm v0.8h, v1.8h, v2.8h
        0x0ec2_0420, // fminnm v0.4h, v1.4h, v2.4h
        0x4e42_0c20, // fmla v0.8h, v1.8h, v2.8h
        0x4f12_5820, // fmls v0.8h, v1.8h, v2.h[5]
        0x5f22_1020, // fmla h0, h1, v2.h[2]
        0x6ec2_1420, // fabd v0.8h, v1.8h, v2.8h
        0x4e42_2420, // fcmeq v0.8h, v1.8h, v2.8h
        0x6e42_2420, // fcmge v0.8h, v1.8h, v2.8h
        0x2ec2_2420, // fcmgt v0.4h, v1.4h, v2.4h
        0x4ef8_e820, // fcmlt v0.8h, v1.8h, #0.0
        0x7ef8_d820, // fcmle h0, h1, #0.0
        0x6e42_2c20, // facge v0.8h, v1.8h, v2.8h
        0x4e42_3c20, // frecps v0.8h, v1.8h, v2.8h
        0x4ec2_3c20, // frsqrts v0.8h, v1.8h, v2.8h
        0x6e79_8820, // frinta v0.8h, v1.8h
        0x2e79_9820, // frintx v0.4h, v1.4h
        0x4ef9_b820, // fcvtzs v0.8h, v1.8h
        0x6e79_c820, // fcvtau v0.8h, v1.8h
        0x6f17_fc20, // fcvtzu v0.8h, v1.8h, #9
        0x4e79_d820, // scvtf v0.8h, v1.8h
        0x2f10_e420, // ucvtf v0.4h, v1.4h, #16
        0x6e42_1420, // faddp v0.8h, v1.8h, v2.8h
        0x5e30_d820, // faddp h0, v1.2h
        0x2e42_3420, // fmaxp v0.4h, v1.4h, v2.4h
        0x6ec2_0420, // fminnmp v0.8h, v1.8h, v2.8h
        0x5e30_c820, // fmaxnmp h0, v1.2h
        0x4e30_f820, // fmaxv h0, v1.8h
        0x0eb0_f820, // fminv h0, v1.4h
        0x4e30_c820, // fmaxnmv h0, v1.8h
        0x0eb0_c820, // fminnmv h0, v1.4h
        0x6e30_f820, // fmaxv s0, v1.4s
        0x6eb0_f820, // fminv s0, v1.4s
        0x6e30_c820, // fmaxnmv s0, v1.4s
        0x6eb0_c820, // fminnmv s0, v1.4s
        0x5ef9_d820, // frecpe h0, h1
        0x7ef9_d820, // frsqrte h0, h1
        0x4ef9_d820, // frecpe v0.8h, v1.8h
        0x2ef9_d820, // frsqrte v0.4h, v1.4h
        0x9ec2_6020, // scvtf h0, x1, #40
        0x9ec2_3020, // scvtf h0, x1, #52
        0x9ec3_1020, // ucvtf h0, x1, #60
        0x6e82_c420, // fcmla v0.4s, v1.4s, v2.4s, #0
        0x6e82_cc20, // fcmla v0.4s, v1.4s, v2.4s, #90
        0x6e82_d420, // fcmla v0.4s, v1.4s, v2.4s, #180
        0x6e82_dc20, // fcmla v0.4s, v1.4s, v2.4s, #270
        0x2e82_cc20, // fcmla v0.2s, v1.2s, v2.2s, #90
        0x6ec2_c420, // fcmla v0.2d, v1.2d, v2.2d, #0
        0x6ec2_dc20, // fcmla v0.2d, v1.2d, v2.2d, #270
        0x6ec1_d400, // fcmla v0.2d, v0.2d, v1.2d, #180
        0x6e42_c420, // fcmla v0.8h, v1.8h, v2.8h, #0
        0x6e42_dc20, // fcmla v0.8h, v1.8h, v2.8h, #270
        0x2e42_d420, // fcmla v0.4h, v1.4h, v2.4h, #180
        0x6f82_1820, // fcmla v0.4s, v1.4s, v2.s[1], #0
        0x6f82_7020, // fcmla v0.4s, v1.4s, v2.s[0], #270
        0x6f42_3820, // fcmla v0.8h, v1.8h, v2.h[2], #90
        0x2f62_5020, // fcmla v0.4h, v1.4h, v2.h[1], #180
        0x6e82_e420, // fcadd v0.4s, v1.4s, v2.4s, #90
        0x6e82_f420, // fcadd v0.4s, v1.4s, v2.4s, #270
        0x2e82_f420, // fcadd v0.2s, v1.2s, v2.2s, #270
        0x6ec2_e420, // fcadd v0.2d, v1.2d, v2.2d, #90
        0x6ec1_f400, // fcadd v0.2d, v0.2d, v1.2d, #270
        0x6e42_e420, // fcadd v0.8h, v1.8h, v2.8h, #90
        0x2e42_f420, // fcadd v0.4h, v1.4h, v2.4h, #270
        0x4e22_ec20, // fmlal v0.4s, v1.4h, v2.4h
        0x0e22_ec20, // fmlal v0.2s, v1.2h, v2.2h
        0x6e22_cc20, // fmlal2 v0.4s, v1.4h, v2.4h
        0x2e22_cc20, // fmlal2 v0.2s, v1.2h, v2.2h
        0x4ea2_ec20, // fmlsl v0.4s, v1.4h, v2.4h
        0x0ea2_ec20, // fmlsl v0.2s, v1.2h, v2.2h
        0x6ea2_cc20, // fmlsl2 v0.4s, v1.4h, v2.4h
        0x2ea2_cc20, // fmlsl2 v0.2s, v1.2h, v2.2h
        0x4f92_0820, // fmlal v0.4s, v1.4h, v2.h[5]
        0x0fb2_0020, // fmlal v0.2s, v1.2h, v2.h[3]
        0x6fa2_8820, // fmlal2 v0.4s, v1.4h, v2.h[6]
        0x2f82_8020, // fmlal2 v0.2s, v1.2h, v2.h[0]
        0x4f92_4020, // fmlsl v0.4s, v1.4h, v2.h[1]
        0x0f82_4820, // fmlsl v0.2s, v1.2h, v2.h[4]
        0x6fb2_c820, // fmlsl2 v0.4s, v1.4h, v2.h[7]
        0x2fa2_c020, // fmlsl2 v0.2s, v1.2h, v2.h[2]
        0x5ee1_f820, // frecpx d0, d1
        0x5ea1_f820, // frecpx s0, s1
        0x5ef9_f820, // frecpx h0, h1
        0x5ee1_d820, // frecpe d0, d1
        0x7ee1_d820, // frsqrte d0, d1
        0x4ee1_d820, // frecpe v0.2d, v1.2d
        0x6ee1_d820, // frsqrte v0.2d, v1.2d
    ] {
        let ir = lift_words(&[word, RET]).expect("lifts");
        assert!(unsupported(&ir).is_none(), "{word:08x}: {}", ir.render());
        for (index, &a) in values.iter().enumerate() {
            for (other, &b) in values.iter().enumerate() {
                let (c, d) = (
                    values[(index + other) % values.len()],
                    values[(3 * index + 7 * other + 1) % values.len()],
                );
                let mut state = [0; 46];
                state[1] = a;
                state[VECTORS..VECTORS + 8].copy_from_slice(&[c, d, a, c, b, d, d, a]);
                let registers = registers(&state);
                assert!(page.run(&[word], &mut state), "{word:08x}");
                let (after, _) =
                    eval::state_after(&ir, &super::setup(&registers)).expect("evaluation");
                let v0 = vlk_arch::arch::aarch64::V0;
                for (register, processor) in [(v0, state[VECTORS]), (v0 + 1, state[VECTORS + 1])] {
                    assert_eq!(
                        after[&register], processor,
                        "{word:08x} of {a:#x} and {b:#x} with {c:#x} and {d:#x}, register {register}"
                    );
                }
            }
        }
    }
}

#[test]
fn float_extremes_and_reciprocal_steps_match_the_processor() {
    const VALUES: [f64; 6] = [0.0, -0.0, 1.5, -2.0, f64::INFINITY, f64::NAN];
    /// The largest number, whose product with another passes the range.
    const LARGEST: [u64; 2] = [0x7fef_ffff_ffff_ffff, 0x7f7f_ffff_7f7f_ffff];
    /// Signaling NaNs, as a double and as two singles.
    const SIGNALING: [u64; 2] = [0x7ff4_0000_0000_0001, 0x7fa0_0001_ffa0_0001];
    let page = Page::new();
    let doubles = VALUES.map(f64::to_bits);
    let singles = VALUES.map(|value| u64::from((value as f32).to_bits()) * 0x1_0000_0001);
    let values: Vec<u64> = doubles
        .into_iter()
        .chain(singles)
        .chain(LARGEST)
        .chain(SIGNALING)
        .collect();
    // fmax, fmin, fmaxnm and fminnm of d0, s0, v0.2d, v0.4s and v0.2s from v1 and v2, then
    // frecps and frsqrts.
    for word in [
        0x1e62_4820,
        0x1e62_5820,
        0x1e62_6820,
        0x1e62_7820,
        0x1e22_4820,
        0x1e22_5820,
        0x1e22_6820,
        0x1e22_7820,
        0x4e62_f420,
        0x4ee2_f420,
        0x4e62_c420,
        0x4ee2_c420,
        0x4e22_f420,
        0x4ea2_f420,
        0x4e22_c420,
        0x4ea2_c420,
        0x0e22_f420,
        0x0ea2_f420,
        0x0e22_c420,
        0x0ea2_c420,
        0x5e62_fc20,
        0x5e22_fc20,
        0x4e62_fc20,
        0x4e22_fc20,
        0x0e22_fc20,
        0x5ee2_fc20,
        0x5ea2_fc20,
        0x4ee2_fc20,
        0x4ea2_fc20,
        0x0ea2_fc20,
    ] {
        let ir = lift_words(&[word, RET]).expect("lifts");
        assert!(unsupported(&ir).is_none(), "{word:08x}: {}", ir.render());
        for a in &values {
            for b in &values {
                let mut state = [0; 46];
                state[VECTORS + 2..VECTORS + 6].copy_from_slice(&[*a, *b, *b, *a]);
                let registers: Vec<_> = (0..6)
                    .map(|half| {
                        (
                            vlk_arch::arch::aarch64::V0 + half as RegisterIndex,
                            state[VECTORS + half],
                        )
                    })
                    .collect();
                assert!(page.run(&[word], &mut state), "{word:08x}");
                let (after, _) =
                    eval::state_after(&ir, &super::setup(&registers)).expect("evaluation");
                for half in 0..2 {
                    let register = vlk_arch::arch::aarch64::V0 + half as RegisterIndex;
                    let (lifted, processor) = (after[&register], state[VECTORS + half]);
                    let lanes = |value: u64| [value & 0xffff_ffff, value >> 32];
                    let same = same_float_bits(lifted, processor)
                        || lanes(lifted)
                            .into_iter()
                            .zip(lanes(processor))
                            .all(|(a, b)| same_float_bits(a, b));
                    assert!(
                        same,
                        "{word:08x} of {a:#x} and {b:#x}: {lifted:#x}, processor {processor:#x}"
                    );
                }
            }
        }
    }
}

#[test]
fn literal_loads_match_the_processor() {
    let page = Page::new();
    for (word, expected) in [
        (0x1800_0040, 0xd503_201fu64),
        (0x5800_0040, 0xd503_201f_d503_201f),
        (0x9800_0040, 0xffff_ffff_d503_201f),
    ] {
        let body = [word, 0x1400_0003, 0xd503_201f, 0xd503_201f];
        let ir = lift_words(&[body.as_slice(), &[RET]].concat()).expect("literal load lift");
        assert!(unsupported(&ir).is_none(), "{}", ir.render());
        let mut state = [0; 46];
        assert!(page.run(&body, &mut state));
        assert_eq!(state[0], expected);
        let memory = [(8, 0xd503_201f_d503_201f)];
        let setup = eval::Setup {
            memory: &memory,
            ..super::setup(&[])
        };
        let (after, _) = eval::state_after(&ir, &setup).expect("literal load evaluation");
        assert_eq!(after.get(&0), Some(&expected));
    }
}
