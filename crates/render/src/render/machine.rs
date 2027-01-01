use super::expr::{Ctx, render_expr, render_word};
use super::int::Printed;
use super::lines::{Body, Code, Line};
use super::stmt::Assignment;
use vlk_ir::ir::arm32::Coprocessor;
use vlk_ir::ir::x86::System;
use vlk_ir::ir::{AtomicOp, Expr, FloatStatus, MachineInstruction, Ordering, RegRef};

/// A generic authentication code, made with a key only the machine the
/// code runs on holds: the instruction on `AArch64`, and elsewhere a
/// function the environment provides.
pub(super) const PACGA_DEFINITION: &str = "#ifndef VLK_PACGA\n#define VLK_PACGA\n#if defined(__aarch64__)\nstatic inline uint64_t vlk_pacga(uint64_t value, uint64_t modifier) {\n    uint64_t code;\n    __asm__ (\".arch_extension pauth\\n\\tpacga %0, %1, %2\" : \"=r\"(code) : \"r\"(value), \"r\"(modifier));\n    return code;\n}\n#else\nuint64_t vlk_pacga(uint64_t value, uint64_t modifier);\n#endif\n#endif\n\n";
/// A return from an exception: the instruction on `AArch64`, and elsewhere
/// a function the environment provides.
pub(super) const EXCEPTION_RETURN_DEFINITION: &str = "#ifndef VLK_EXCEPTION_RETURN\n#define VLK_EXCEPTION_RETURN\n#if defined(__aarch64__)\nstatic inline __attribute__((noreturn)) void vlk_exception_return(void) {\n    __asm__ volatile (\"eret\");\n    __builtin_unreachable();\n}\n#else\n__attribute__((noreturn)) void vlk_exception_return(void);\n#endif\n#endif\n\n";

fn slots(lanes: u8, bits: u8) -> usize {
    (usize::from(lanes) * usize::from(bits)).div_ceil(64)
}

fn lanes_name(load: bool, lanes: u8, bits: u8) -> String {
    let access = if load { "load" } else { "store" };
    format!("vlk_{access}_lanes_{lanes}x{bits}")
}

/// The name and the definition of the function that an instruction is printed as a call of.
pub(super) fn called_definition(instruction: &MachineInstruction) -> Option<(String, String)> {
    let (load, lanes, bits) = match *instruction {
        MachineInstruction::LoadLanes { lanes, bits } => (true, lanes, bits),
        MachineInstruction::StoreLanes { lanes, bits } => (false, lanes, bits),
        MachineInstruction::X86System(System::Estimate(estimate)) => {
            return Some(super::x86_system::estimate_definition(estimate));
        }
        _ => return None,
    };
    let name = lanes_name(load, lanes, bits);
    let (slots, per_slot, bytes) = (slots(lanes, bits), 64 / bits, bits / 8);
    let each = format!(
        "    for (unsigned i = 0; i < {lanes}; ++i) {{\n        uint{bits}_t lane;\n        if (!((mask >> i) & 1)) continue;\n"
    );
    let body = if load {
        format!(
            "static inline void {name}(uint64_t *slots, const void *address, uint64_t mask) {{\n    for (unsigned i = 0; i < {slots}; ++i) slots[i] = 0;\n{each}        __builtin_memcpy(&lane, (const char *)address + i * {bytes}, {bytes});\n        slots[i / {per_slot}] |= (uint64_t)lane << (i % {per_slot} * {bits});\n    }}\n}}\n"
        )
    } else {
        let parameters: String = (0..slots)
            .map(|slot| format!(", uint64_t s{slot}"))
            .collect();
        let values: Vec<String> = (0..slots).map(|slot| format!("s{slot}")).collect();
        format!(
            "static inline void {name}(void *address, uint64_t mask{parameters}) {{\n    const uint64_t slots[{slots}] = {{{}}};\n{each}        lane = (uint{bits}_t)(slots[i / {per_slot}] >> (i % {per_slot} * {bits}));\n        __builtin_memcpy((char *)address + i * {bytes}, &lane, {bytes});\n    }}\n}}\n",
            values.join(", ")
        )
    };
    let body = super::support::guarded(&name, &body);
    Some((name, body))
}

fn expected_in_output(inputs: &[Expr], outputs: &[RegRef], width: u8, ctx: &Ctx<'_>) -> bool {
    let [result] = outputs else {
        return false;
    };
    let Some(declared) = ctx.known(result.index).declared else {
        return false;
    };
    if !vlk_ir::ir::is_temp(result.index)
        || result.width != width.saturating_mul(8)
        || !declared.integer
        || declared.signed
        || declared.bits != u32::from(width) * 8
    {
        return false;
    }
    let mut reads = rustc_hash::FxHashSet::default();
    for input in inputs {
        vlk_ir::ir::visit::collect_reads(input, &mut reads);
    }
    !reads.contains(&result.index)
}

fn arm_coprocessor(
    number: u8,
    second: bool,
    operation: Coprocessor,
    input: &impl Fn(usize) -> String,
    output: &impl Fn(usize) -> String,
) -> String {
    let second = if second { "2" } else { "" };
    match operation {
        Coprocessor::Operation {
            opc1,
            d,
            n,
            m,
            opc2,
        } => format!(
            "__asm__ volatile (\"cdp{second} p{number}, {opc1}, c{d}, c{n}, c{m}, {opc2}\" : : : \"memory\");"
        ),
        Coprocessor::Transfer {
            load,
            flags,
            opc1,
            n,
            m,
            opc2,
        } => {
            let transfer = |register| {
                let name = if load { "mrc" } else { "mcr" };
                format!("{name}{second} p{number}, {opc1}, {register}, c{n}, c{m}, {opc2}")
            };
            if flags {
                format!(
                    "__asm__ volatile (\"{}\\n\\tmrs %0, apsr\" : \"=r\"({}) : : \"cc\", \"memory\");",
                    transfer("APSR_nzcv"),
                    output(0)
                )
            } else if load {
                format!(
                    "__asm__ volatile (\"{}\" : \"=r\"({}) : : \"memory\");",
                    transfer("%0"),
                    output(0)
                )
            } else {
                format!(
                    "__asm__ volatile (\"{}\" : : \"r\"((uint32_t)({})) : \"memory\");",
                    transfer("%0"),
                    input(0)
                )
            }
        }
        Coprocessor::TransferPair {
            load: true,
            opc1,
            m,
        } => format!(
            "__asm__ volatile (\"mrrc{second} p{number}, {opc1}, %0, %1, c{m}\" : \"=r\"({}), \"=r\"({}) : : \"memory\");",
            output(0),
            output(1)
        ),
        Coprocessor::TransferPair {
            load: false,
            opc1,
            m,
        } => format!(
            "__asm__ volatile (\"mcrr{second} p{number}, {opc1}, %0, %1, c{m}\" : : \"r\"((uint32_t)({})), \"r\"((uint32_t)({})) : \"memory\");",
            input(0),
            input(1)
        ),
        Coprocessor::Memory {
            load,
            long,
            d,
            option,
        } => {
            let name = if load { "ldc" } else { "stc" };
            let long = if long { "l" } else { "" };
            let option = option.map_or_else(String::new, |option| format!(", {{{option}}}"));
            format!(
                "__asm__ volatile (\"{name}{second}{long} p{number}, c{d}, [%0]{option}\" : : \"r\"((uint32_t)({})) : \"memory\");",
                input(0)
            )
        }
    }
}

/// The usual name of a cache operation of `AArch64`, by op1, `CRn`, `CRm` and op2.
fn maintenance(operation: (u8, u8, u8, u8)) -> Option<&'static str> {
    Some(match operation {
        (0, 7, 1, 0) => "ic ialluis",
        (0, 7, 5, 0) => "ic iallu",
        (3, 7, 5, 1) => "ic ivau,",
        (0, 7, 6, 1) => "dc ivac,",
        (0, 7, 6, 2) => "dc isw,",
        (0, 7, 10, 2) => "dc csw,",
        (0, 7, 14, 2) => "dc cisw,",
        (3, 7, 10, 1) => "dc cvac,",
        (3, 7, 11, 1) => "dc cvau,",
        (3, 7, 14, 1) => "dc civac,",
        _ => return None,
    })
}

pub(super) fn render(
    instruction: MachineInstruction,
    inputs: &[Expr],
    outputs: &[RegRef],
    ctx: &Ctx<'_>,
) -> Body {
    let input = |index| render_expr(&inputs[index], ctx);
    let word = |index| render_word(&inputs[index], ctx);
    let address = || match &inputs[0] {
        // Keep fixed memory addresses even when they name strings or functions.
        Expr::Const(..) | Expr::Select(_) => input(0),
        _ => super::expr::render_value_at(&inputs[0], ctx, 64, false),
    };
    let output = |index: usize| ctx.register(outputs[index].index, outputs[index].width);
    let mut reserved = rustc_hash::FxHashSet::default();
    for text in (0..inputs.len())
        .map(input)
        .chain((0..outputs.len()).map(output))
    {
        reserved.extend(
            text.split(|ch: char| !ch.is_ascii_alphanumeric() && ch != '_')
                .map(str::to_owned),
        );
    }
    let assign = |index: usize, value: String| {
        Body::of(Assignment::plain(output(index), Printed::opaque(value, 0)))
    };
    let text = match instruction {
        MachineInstruction::ArmExclusive {
            load,
            width,
            ordered,
            ..
        } if ctx.ir.isa == vlk_base::target::Isa::Arm32 => {
            let mnemonic = format!(
                "{}{}{}",
                match (load, ordered) {
                    (true, false) => "ldrex",
                    (true, true) => "ldaex",
                    (false, false) => "strex",
                    (false, true) => "stlex",
                },
                match width {
                    1 => "b",
                    2 => "h",
                    8 => "d",
                    _ => "",
                },
                if load { " %0" } else { " %0, %2" }
            );
            let pair = match (width, load) {
                (8, true) => ", %H0",
                (8, false) => ", %H2",
                _ => "",
            };
            if load {
                format!(
                    "__asm__ volatile (\"{mnemonic}{pair}, [%1]\" : \"=&r\"({}) : \"r\"({}) : \"memory\");",
                    output(0),
                    address()
                )
            } else {
                let size = if width == 8 { 64 } else { 32 };
                format!(
                    "__asm__ volatile (\"{mnemonic}{pair}, [%1]\" : \"=&r\"({}) : \"r\"({}), \"r\"((uint{size}_t)({})) : \"memory\");",
                    output(0),
                    address(),
                    input(1)
                )
            }
        }
        MachineInstruction::ArmExclusive {
            load,
            width,
            pair,
            ordered,
        } => {
            let suffix = if pair {
                "p"
            } else {
                match width {
                    1 => "rb",
                    2 => "rh",
                    _ => "r",
                }
            };
            let mnemonic = format!(
                "{}{}x{suffix}",
                if load { "ld" } else { "st" },
                if ordered {
                    if load { "a" } else { "l" }
                } else {
                    ""
                }
            );
            let reg = if width == 8 { "%x" } else { "%w" };
            if load && pair {
                format!(
                    "__asm__ volatile (\"{mnemonic} {reg}0, {reg}1, [%2]\" : \"=&r\"({}), \"=&r\"({}) : \"r\"((uint64_t)({})) : \"memory\");",
                    output(0),
                    output(1),
                    address()
                )
            } else if load {
                format!(
                    "__asm__ volatile (\"{mnemonic} {reg}0, [%1]\" : \"=&r\"({}) : \"r\"((uint64_t)({})) : \"memory\");",
                    output(0),
                    address()
                )
            } else if pair {
                format!(
                    "__asm__ volatile (\"{mnemonic} %w0, {reg}2, {reg}3, [%1]\" : \"=&r\"({}) : \"r\"((uint64_t)({})), \"r\"({}), \"r\"({}) : \"memory\");",
                    output(0),
                    address(),
                    word(1),
                    word(2)
                )
            } else {
                format!(
                    "__asm__ volatile (\"{mnemonic} %w0, {reg}2, [%1]\" : \"=&r\"({}) : \"r\"((uint64_t)({})), \"r\"({}) : \"memory\");",
                    output(0),
                    address(),
                    word(1)
                )
            }
        }
        MachineInstruction::MipsFloatControl { register, write } => {
            if write {
                format!(
                    "__asm__ volatile (\"ctc1 %0, ${register}\" : : \"r\"((uint32_t)({})));",
                    input(0)
                )
            } else {
                format!(
                    "__asm__ volatile (\"cfc1 %0, ${register}\" : \"=r\"({}));",
                    output(0)
                )
            }
        }
        // The register's condition flags stay as they are: the compiled C
        // keeps its own comparisons' flags there, and the C reads the
        // flags the machine code wrote from a variable.
        MachineInstruction::ArmFloatStatus { write: true } => format!(
            "__asm__ volatile (\"vmrs %1, fpscr\\n\\tlsr %1, %1, #28\\n\\tbfi %0, %1, #28, #4\\n\\tvmsr fpscr, %0\" : \"+r\"((uint32_t){{ {} }}), \"=&r\"((uint32_t){{ 0 }}));",
            input(0)
        ),
        MachineInstruction::ArmFloatStatus { write: false } => format!(
            "__asm__ volatile (\"vmrs %0, fpscr\" : \"=r\"({}));",
            output(0)
        ),
        MachineInstruction::ArmFloatSystem { register, write } => {
            let name = vlk_ir::ir::arm32::float_register(register);
            if write {
                format!(
                    "__asm__ volatile (\"vmsr {name}, %0\" : : \"r\"((uint32_t)({})));",
                    input(0)
                )
            } else {
                format!(
                    "__asm__ volatile (\"vmrs %0, {name}\" : \"=r\"({}));",
                    output(0)
                )
            }
        }
        MachineInstruction::ArmThreadRegister { number } => format!(
            "__asm__ volatile (\"mrc p15, 0, %0, c13, c0, {number}\" : \"=r\"({}));",
            output(0)
        ),
        MachineInstruction::ArmSpecial { register, write } => {
            if write {
                let flags = if register.holds_flags() {
                    "\"cc\", "
                } else {
                    ""
                };
                format!(
                    "__asm__ volatile (\"msr {register}, %0\" : : \"r\"((uint32_t)({})) : {flags}\"memory\");",
                    input(0)
                )
            } else {
                format!(
                    "__asm__ volatile (\"mrs %0, {}\" : \"=r\"({}) : : \"memory\");",
                    register.read_name(),
                    output(0)
                )
            }
        }
        MachineInstruction::ArmStateChange(change) => {
            let mut operands = change.interrupts();
            if let Some(mode) = change.mode {
                if !operands.is_empty() {
                    operands.push_str(", ");
                }
                operands.push_str(&format!("#{mode}"));
            }
            format!(
                "__asm__ volatile (\"{} {operands}\" : : : \"memory\");",
                change.mnemonic()
            )
        }
        MachineInstruction::ArmPrivilegedCall { call, number } => format!(
            "__asm__ volatile (\"{} #{number}\" : : : \"memory\");",
            call.mnemonic()
        ),
        MachineInstruction::ArmCoprocessor {
            number,
            second,
            operation,
        } => arm_coprocessor(number, second, operation, &input, &output),
        MachineInstruction::PowerPcFloatStatus(status) => match status {
            FloatStatus::Read => {
                format!("__asm__ volatile (\"mffs %0\" : \"=d\"({}));", output(0))
            }
            FloatStatus::Fields(fields) => format!(
                "__asm__ volatile (\"mtfsf {fields}, %0\" : : \"d\"((uint64_t)({})));",
                word(0)
            ),
            FloatStatus::Bit { bit, set } => format!(
                "__asm__ volatile (\"mtfsb{} {bit}\");",
                if set { 1 } else { 0 }
            ),
        },
        MachineInstruction::RiscvCsr { register, change } => {
            let name = match change {
                1 => "w",
                2 => "s",
                _ => "c",
            };
            match (inputs.is_empty(), outputs.is_empty()) {
                (true, _) => format!(
                    "__asm__ volatile (\"csrr %0, {register:#x}\" : \"=r\"({}) : : \"memory\");",
                    output(0)
                ),
                (false, true) => format!(
                    "__asm__ volatile (\"csr{name} {register:#x}, %0\" : : \"r\"({}) : \"memory\");",
                    word(0)
                ),
                (false, false) => format!(
                    "__asm__ volatile (\"csrr{name} %0, {register:#x}, %1\" : \"=&r\"({}) : \"r\"({}) : \"memory\");",
                    output(0),
                    word(0)
                ),
            }
        }
        MachineInstruction::ArmSystem { register, write } => {
            let name = format!(
                "s{}_{}_c{}_c{}_{}",
                2 + ((register >> 14) & 1),
                (register >> 11) & 7,
                (register >> 7) & 15,
                (register >> 3) & 15,
                register & 7
            );
            if write {
                let flags = if register == 0x5a10 { "\"cc\", " } else { "" };
                format!(
                    "__asm__ volatile (\"msr {name}, %0\" : : \"r\"({}) : {flags}\"memory\");",
                    word(0)
                )
            } else if outputs.len() == 2 {
                format!(
                    "__asm__ volatile (\"mrs %x0, {name}\\n\\tcset %w1, eq\" : \"=r\"({}), \"=r\"({}) : : \"cc\", \"memory\");",
                    output(0),
                    output(1)
                )
            } else {
                format!(
                    "__asm__ volatile (\"mrs %x0, {name}\" : \"=r\"({}) : : \"memory\");",
                    output(0)
                )
            }
        }
        MachineInstruction::ArmBarrier { kind, option } => {
            let text = match kind {
                0 => format!("dmb #{option}"),
                1 => format!("dsb #{option}"),
                2 => format!("isb #{option}"),
                // Assemblers know its name only where the extension is on.
                _ => ".inst 0xd50330ff /* sb */".to_owned(),
            };
            format!("__asm__ volatile (\"{text}\" : : : \"memory\");")
        }
        MachineInstruction::ArmHint { number } => {
            let hint = match number {
                1 => "yield".to_owned(),
                2 => "wfe".to_owned(),
                3 => "wfi".to_owned(),
                4 => "sev".to_owned(),
                5 => "sevl".to_owned(),
                _ => format!("hint #{number}"),
            };
            if outputs.is_empty() {
                format!("__asm__ volatile (\"{hint}\" : : : \"memory\");")
            } else {
                format!(
                    "__asm__ volatile (\"mov x16, %x1\\n\\t{hint}\\n\\tmov %x0, x16\" : \"=r\"({}) : \"r\"({}) : \"x16\");",
                    output(0),
                    word(0)
                )
            }
        }
        MachineInstruction::ArmMaintenance { op1, crn, crm, op2 } => {
            let name = maintenance((op1, crn, crm, op2)).map_or_else(
                || format!("sys #{op1}, c{crn}, c{crm}, #{op2}"),
                str::to_owned,
            );
            if inputs.is_empty() {
                format!("__asm__ volatile (\"{name}\" : : : \"memory\");")
            } else {
                let comma = if name.starts_with("sys") { "," } else { "" };
                format!(
                    "__asm__ volatile (\"{name}{comma} %x0\" : : \"r\"({}) : \"memory\");",
                    word(0)
                )
            }
        }
        MachineInstruction::ArmUnprivileged { width, write } => {
            let suffix = match width {
                1 => "b",
                2 => "h",
                _ => "",
            };
            let register = if width == 8 { "%x0" } else { "%w0" };
            if write {
                format!(
                    "__asm__ volatile (\"sttr{suffix} {register}, [%1]\" : : \"r\"({}), \"r\"((uint64_t)({})) : \"memory\");",
                    word(1),
                    address()
                )
            } else {
                format!(
                    "__asm__ volatile (\"ldtr{suffix} {register}, [%1]\" : \"=r\"({}) : \"r\"((uint64_t)({})) : \"memory\");",
                    output(0),
                    address()
                )
            }
        }
        MachineInstruction::ArmState { field, value } => format!(
            "__asm__ volatile (\"msr {}, #{value}\" : : : \"memory\");",
            vlk_ir::ir::arm_state_field(field).expect("a named field")
        ),
        MachineInstruction::Fence(ordering) => {
            format!("__atomic_thread_fence({});", ordering.builtin())
        }
        MachineInstruction::X86Fence { stores: true } => "__builtin_ia32_sfence();".to_owned(),
        MachineInstruction::X86Fence { stores: false } => "__builtin_ia32_lfence();".to_owned(),
        MachineInstruction::ArmCacheZero => format!(
            "__asm__ volatile (\"dc zva, %0\" : : \"r\"((uint64_t)({})) : \"memory\");",
            address()
        ),
        MachineInstruction::ArmSemihost { wide } => {
            let (instruction, register, size) = if wide {
                ("hlt #0xf000", 'x', 64)
            } else {
                ("bkpt 0xab", 'r', 32)
            };
            let operand = if wide { "%x" } else { "%" };
            format!(
                "__asm__ volatile (\"mov {register}0, {operand}2\\n\\tmov {register}1, {operand}3\\n\\t{instruction}\\n\\tmov {operand}0, {register}0\\n\\tmov {operand}1, {register}1\" : \"=r\"({}), \"=r\"({}) : \"r\"((uint{size}_t)({})), \"r\"((uint{size}_t)({})) : \"{register}0\", \"{register}1\", \"memory\");",
                output(0),
                output(1),
                word(0),
                word(1)
            )
        }
        MachineInstruction::ArmPacGeneric => {
            return assign(0, format!("vlk_pacga({}, {})", word(0), word(1)));
        }
        MachineInstruction::Atomic { .. } => {
            return render_atomic(instruction, inputs, outputs, ctx, &mut reserved);
        }
        MachineInstruction::LoadLanes { lanes, bits } => {
            let loaded = super::vacant_name("lanes", &mut reserved);
            let outputs: String = (0..outputs.len())
                .map(|slot| format!(" {} = {loaded}[{slot}];", output(slot)))
                .collect();
            format!(
                "{{ uint64_t {loaded}[{}]; {}({loaded}, (const void *)({}), {});{outputs} }}",
                slots(lanes, bits),
                lanes_name(true, lanes, bits),
                address(),
                word(1)
            )
        }
        MachineInstruction::StoreLanes { lanes, bits } => {
            let values: Vec<String> = (1..inputs.len()).map(word).collect();
            format!(
                "{}((void *)({}), {});",
                lanes_name(false, lanes, bits),
                address(),
                values.join(", ")
            )
        }
        MachineInstruction::Cpuid => {
            let a = super::vacant_name("a", &mut reserved);
            let b = super::vacant_name("b", &mut reserved);
            let c = super::vacant_name("c", &mut reserved);
            let d = super::vacant_name("d", &mut reserved);
            format!(
                "{{ unsigned int {a}, {b}, {c}, {d}; __cpuid_count({}, {}, {a}, {b}, {c}, {d}); {} = {a}; {} = {b}; {} = {c}; {} = {d}; }}",
                input(0),
                input(1),
                output(0),
                output(1),
                output(2),
                output(3)
            )
        }
        MachineInstruction::X87Word { status } => format!(
            "{{ uint16_t {word}; __asm__ volatile (\"{mnemonic} %0\" : \"=m\"({word})); {} = {word}; }}",
            output(0),
            word = super::vacant_name("word", &mut reserved),
            mnemonic = if status { "fnstsw" } else { "fnstcw" },
        ),
        MachineInstruction::WasmMemory { grow: false } => {
            return assign(0, "__builtin_wasm_memory_size(0)".to_owned());
        }
        MachineInstruction::WasmMemory { grow: true } => {
            return assign(0, format!("__builtin_wasm_memory_grow(0, {})", input(0)));
        }
        MachineInstruction::WasmWait { bytes } => {
            let (expected, bits) = if bytes == 8 {
                ("long long", 64)
            } else {
                ("int", 32)
            };
            let call = format!(
                "__builtin_wasm_memory_atomic_wait{bits}(({expected} *)({}), {}, {})",
                address(),
                input(1),
                input(2)
            );
            return assign(0, call);
        }
        MachineInstruction::WasmNotify => {
            let call = format!(
                "__builtin_wasm_memory_atomic_notify((int *)({}), {})",
                address(),
                input(1)
            );
            return assign(0, call);
        }
        MachineInstruction::Xgetbv => return assign(0, format!("_xgetbv({})", input(0))),
        MachineInstruction::Rdtsc => return assign(0, "__rdtsc()".to_owned()),
        MachineInstruction::Rdtscp => {
            let aux = super::vacant_name("aux", &mut reserved);
            format!(
                "{{ unsigned int {aux}; {} = __rdtscp(&{aux}); {} = {aux}; }}",
                output(0),
                output(1)
            )
        }
        MachineInstruction::X86System(system) => {
            return super::x86_system::render(system, inputs, outputs, ctx, &mut reserved);
        }
        MachineInstruction::ReadFlags => {
            return assign(
                0,
                format!(
                    "(__builtin_ia32_readeflags_u64() & ~((uint64_t)({}) | 0x30000ULL)) | ({})",
                    input(0),
                    input(1)
                ),
            );
        }
        MachineInstruction::WriteFlags => format!(
            "__builtin_ia32_writeeflags_u64({}); {} = __builtin_ia32_readeflags_u64();",
            input(0),
            output(0)
        ),
        MachineInstruction::Kept { .. } => String::new(),
        MachineInstruction::Allocate => {
            let to = match ctx.known(outputs[0].index).pointer {
                Some(_) => "",
                None => "(uintptr_t)",
            };
            return assign(0, format!("{to}__builtin_alloca({})", input(0)));
        }
        MachineInstruction::VaStart(_)
        | MachineInstruction::VaCopy(_)
        | MachineInstruction::VaEnd(_) => {
            return super::variadic::statement(instruction, inputs, ctx)
                .map_or_else(Body::default, |text| Body::of_text(&text));
        }
        MachineInstruction::VaArg(arg) => {
            return assign(0, super::variadic::read(arg, &inputs[0], outputs[0], ctx));
        }
    };
    Body::of_text(&text)
}

pub(super) fn in_condition(
    stmt: &vlk_ir::ir::Stmt,
    next: &super::Node,
    depth: usize,
    ctx: &Ctx<'_>,
) -> Option<Body> {
    use vlk_ir::ir::{Cond, StmtKind};
    let StmtKind::Machine {
        instruction:
            instruction @ MachineInstruction::Atomic {
                op,
                width,
                ordering,
            },
        inputs,
        outputs,
        ..
    } = &stmt.kind
    else {
        return None;
    };
    let [result] = outputs.as_slice() else {
        return None;
    };
    if !vlk_ir::ir::is_temp(result.index) {
        return None;
    }
    let super::Node::If {
        cond: cond @ (Cond::Eq | Cond::Ne),
        width: compared,
        lhs,
        rhs,
        ..
    } = next
    else {
        return None;
    };
    let whole = |value: &Expr| matches!(value, Expr::Reg { index, width } if *index == result.index && *width >= result.width);
    let other = if whole(lhs) {
        rhs
    } else if whole(rhs) {
        lhs
    } else {
        return None;
    };
    // Moving the operation into the test must not reorder another load.
    if !matches!(other, Expr::Const(..) | Expr::Reg { .. }) {
        return None;
    }
    let declared = ctx.known(result.index).declared?;
    if !declared.integer || declared.signed || declared.bits < u32::from(*width) * 8 {
        return None;
    }
    if *op == AtomicOp::CompareExchange {
        // Success compares the width-truncated expected value. Only a
        // fitting constant makes that identical to the original test.
        let Some(Expr::Const(expected, _)) = inputs.get(2) else {
            return None;
        };
        if other != &Expr::number(*expected)
            || (*width < 8 && *expected >> (u32::from(*width) * 8) != 0)
            || (!expected_in_output(inputs, outputs, *width, ctx)
                && !ctx.read_once.contains(&result.index))
            || result.width != width.saturating_mul(8)
        {
            return None;
        }
        let expression = tested_exchange(inputs, *result, *width, *ordering, ctx);
        let negate = if *cond == Cond::Ne { "!" } else { "" };
        let mut rendered = Body::default();
        super::render_node(next, depth, &mut rendered, ctx);
        rendered.lines.first_mut()?.code = format!("if ({negate}{expression}) {{").into();
        return Some(rendered);
    }
    if *op == AtomicOp::Store || result.width != width.saturating_mul(8) {
        return None;
    }
    let statement = render(*instruction, inputs, outputs, ctx);
    let name = ctx.register(result.index, result.width);
    let [
        Line {
            code: Code::Assignment(assignment, _),
            ..
        },
    ] = statement.lines.as_slice()
    else {
        return None;
    };
    let expression = &assignment.value.text;
    let first = format!(
        "if ({}) {{",
        super::condition(*cond, *compared, lhs, rhs, ctx)
    );
    let at = super::calls::only_word(&first, &name)?;
    let expression = if ctx.read_once.contains(&result.index) {
        expression.clone()
    } else {
        format!("({name} = {expression})")
    };
    let mut rendered = Body::default();
    super::render_node(next, depth, &mut rendered, ctx);
    rendered.lines.first_mut()?.code =
        format!("{}{expression}{}", &first[..at], &first[at + name.len()..]).into();
    Some(rendered)
}

fn atomic_type(width: u8) -> &'static str {
    match width {
        1 => "uint8_t",
        2 => "uint16_t",
        4 => "uint32_t",
        8 => "uint64_t",
        _ => "unsigned __int128",
    }
}

fn atomic_address(address: &Expr, width: u8, ctx: &Ctx<'_>) -> String {
    let ty = atomic_type(width);
    // Types are compared as C spells them: an integer type may also be held by name.
    let spelled = |target: &vlk_types::types::CType| target.unqualified().to_string() == ty;
    let pointer = super::expr::print_accessed(address, ctx);
    if pointer.is_pointer()
        && crate::render::naming::pointer_target(address, ctx)
            .is_some_and(|target| spelled(&target))
    {
        pointer.text
    } else if let Some(member) = crate::render::naming::member_access(address, width, ctx)
        && member
            .ty
            .integer()
            .is_some_and(|(bits, _)| bits == u32::from(width) * 8)
    {
        if spelled(&member.ty) {
            format!("&{}", member.text)
        } else {
            format!("({ty} *)&{}", member.text)
        }
    } else if width <= 8
        && crate::render::naming::pointer_target(address, ctx).is_none()
        && let Some(datum) = crate::render::naming::global_pointer(
            address,
            crate::render::globals::View::Unsigned(width),
            ctx,
        )
    {
        datum
    } else {
        super::expr::pointer_cast(ty, address, ctx)
    }
}

fn atomic_operand(operand: &Expr, ctx: &Ctx<'_>) -> String {
    let value = super::expr::print(operand, ctx, 64);
    if value.is_pointer() {
        value.address_integer().text
    } else {
        render_expr(operand, ctx)
    }
}

/// The order of an operation, and that of a compare-and-exchange that fails.
fn orders(ordering: Ordering) -> (&'static str, &'static str) {
    let failure = match ordering {
        Ordering::Release => Ordering::Relaxed,
        Ordering::AcqRel => Ordering::Acquire,
        other => other,
    };
    (ordering.builtin(), failure.builtin())
}

/// A compare-and-exchange as the value that tells whether it stored.
fn tested_exchange(
    inputs: &[Expr],
    result: RegRef,
    width: u8,
    ordering: Ordering,
    ctx: &Ctx<'_>,
) -> String {
    let ptr = atomic_address(&inputs[0], width, ctx);
    let (order, failure) = orders(ordering);
    let (new, expected) = (
        atomic_operand(&inputs[1], ctx),
        atomic_operand(&inputs[2], ctx),
    );
    if ctx.read_once.contains(&result.index) {
        let ty = atomic_type(width);
        return format!(
            "__atomic_compare_exchange_n({ptr}, ({ty}[1]){{{expected}}}, {new}, 0, {order}, {failure})"
        );
    }
    let name = ctx.register(result.index, result.width);
    format!(
        "({name} = {expected}, __atomic_compare_exchange_n({ptr}, &{name}, {new}, 0, {order}, {failure}))"
    )
}

fn render_atomic(
    instruction: MachineInstruction,
    inputs: &[Expr],
    outputs: &[RegRef],
    ctx: &Ctx<'_>,
    reserved: &mut rustc_hash::FxHashSet<String>,
) -> Body {
    let MachineInstruction::Atomic {
        op,
        width,
        ordering,
    } = instruction
    else {
        unreachable!("atomic rendering requires an atomic instruction");
    };
    let input = |index| render_expr(&inputs[index], ctx);
    let output = |index: usize| ctx.register(outputs[index].index, outputs[index].width);
    let operand = |index| atomic_operand(&inputs[index], ctx);
    let ty = atomic_type(width);
    let ptr = atomic_address(&inputs[0], width, ctx);
    let (order, failure) = orders(ordering);
    if op == AtomicOp::CompareExchange && outputs.len() == 2 {
        let expected = super::vacant_name("expected", reserved);
        let half = u32::from(width) * 4;
        let lo_ty = if width == 16 { "uint64_t" } else { "uint32_t" };
        let (low, high) = if ctx.ir.big_endian { (1, 0) } else { (0, 1) };
        return Body::of(format!(
            "{{ {ty} {expected} = ({ty})({lo_ty})({}) | (({ty})({lo_ty})({}) << {half}); __atomic_compare_exchange_n({ptr}, &{expected}, ({ty})({lo_ty})({}) | (({ty})({lo_ty})({}) << {half}), 0, {order}, {failure}); {} = ({lo_ty}){expected}; {} = ({lo_ty})({expected} >> {half}); }}",
            input(2 + 2 * low),
            input(2 + 2 * high),
            input(1 + 2 * low),
            input(1 + 2 * high),
            output(low),
            output(high)
        ));
    }
    let assign = |value: String| Body::of(Assignment::plain(output(0), Printed::opaque(value, 0)));
    match op {
        AtomicOp::Load => assign(format!("__atomic_load_n({ptr}, {order})")),
        AtomicOp::Store => Body::of(format!("__atomic_store_n({ptr}, {}, {order});", operand(1))),
        AtomicOp::CompareExchange => {
            if expected_in_output(inputs, outputs, width, ctx) {
                return Body::of(format!(
                    "{{ {} = {}; __atomic_compare_exchange_n({ptr}, &{}, {}, 0, {order}, {failure}); }}",
                    output(0),
                    operand(2),
                    output(0),
                    operand(1)
                ));
            }
            let expected = super::vacant_name("expected", reserved);
            Body::of(format!(
                "{{ {ty} {expected} = {}; __atomic_compare_exchange_n({ptr}, &{expected}, {}, 0, {order}, {failure}); {} = {expected}; }}",
                operand(2),
                operand(1),
                output(0)
            ))
        }
        AtomicOp::Min | AtomicOp::Max => {
            // The builtin compares as the pointed-to type does.
            let name = if op == AtomicOp::Min { "min" } else { "max" };
            // The value read is the bits memory held, without their sign.
            assign(format!(
                "({ty})__atomic_fetch_{name}({}, {}, {order})",
                super::expr::pointer_cast(&ty[1..], &inputs[0], ctx),
                operand(1)
            ))
        }
        AtomicOp::MinUnsigned | AtomicOp::MaxUnsigned => {
            let name = if op == AtomicOp::MinUnsigned {
                "min"
            } else {
                "max"
            };
            assign(format!(
                "__atomic_fetch_{name}({ptr}, {}, {order})",
                operand(1)
            ))
        }
        _ => {
            let name = match op {
                AtomicOp::Add => "fetch_add",
                AtomicOp::Sub => "fetch_sub",
                AtomicOp::And => "fetch_and",
                AtomicOp::Or => "fetch_or",
                AtomicOp::Xor => "fetch_xor",
                _ => "exchange_n",
            };
            assign(format!("__atomic_{name}({ptr}, {}, {order})", operand(1)))
        }
    }
}
