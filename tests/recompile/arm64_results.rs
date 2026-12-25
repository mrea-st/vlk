use super::*;

#[test]
fn vector_extremes_clear_upper_bits_and_preserve_saved_registers() {
    let mut source = String::from(".text\n");
    let shapes = [
        ("8b", "b", 8, 8),
        ("16b", "b", 8, 16),
        ("4h", "h", 16, 4),
        ("8h", "h", 16, 8),
        ("4s", "s", 32, 4),
    ];
    // The instruction, the type its lanes compare as, and the comparison that replaces the result.
    let extremes = [
        ("umaxv", "uint", ">"),
        ("smaxv", "int", ">"),
        ("uminv", "uint", "<"),
        ("sminv", "int", "<"),
    ];
    let forms: Vec<_> = extremes
        .iter()
        .flat_map(|extreme| shapes.iter().map(move |shape| (*extreme, *shape)))
        .collect();
    for (index, ((instruction, _, _), (lanes, scalar, _, _))) in forms.iter().enumerate() {
        writeln!(source, ".globl maximum_{index}\n.type maximum_{index},@function\nmaximum_{index}:\nldr q0, [x0]\n{instruction} {scalar}0, v0.{lanes}\nstr q0, [x1]\numov w0, v0.{scalar}[0]\nret\n.size maximum_{index}, .-maximum_{index}").unwrap();
    }
    source.push_str(".globl preserved_maximum\n.type preserved_maximum,@function\npreserved_maximum:\nstp x19, x30, [sp, #-16]!\nmov x19, x2\nbl maximum_0\nmov x0, x19\nldp x19, x30, [sp], #16\nret\n.size preserved_maximum, .-preserved_maximum\n");
    let mut binary = common::compiler::assembled(
        "arm64-vector-extremes",
        "aarch64-unknown-linux-gnu",
        &source,
    );
    for (index, ((_, lane, replaces), (_, _, bits, count))) in forms.iter().enumerate() {
        let name = format!("maximum_{index}");
        let address = binary.find(&name).unwrap().addr;
        let printed = binary.decompile(address, None).unwrap();
        assert!(!printed.contains("unsupported"), "{printed}");
        let mut assertions = String::new();
        // One lane differs from the rest, at every position and either way, then mixed lanes.
        writeln!(assertions, "for (unsigned trial = 0; trial < 2 * {count} + 32; ++trial) {{
struct S1 input = {{-1, -1}}; struct S2 output = {{-1, -1}};
{lane}{bits}_t expected = 0;
for (unsigned lane = 0; lane < {count}; ++lane) {{
    uint{bits}_t value = trial < {count} ? (lane == trial ? -1 : 0)
        : trial < 2 * {count} ? (lane == trial - {count} ? 0 : -1)
        : (trial + lane) * 0x9876543U;
    if (lane == 0 || ({lane}{bits}_t)value {replaces} expected) expected = value;
    for (unsigned byte = 0; byte < {bits} / 8; ++byte)
        ((uint8_t *)&input)[lane * ({bits} / 8) + byte] = value >> (byte * 8);
}}
if ((uint32_t){name}(&input, &output) != (uint{bits}_t)expected || (uint64_t)output.f_0 != (uint{bits}_t)expected || output.f_8 != 0) __builtin_trap();
}}").unwrap();
        let ir = &binary.analysis(address, None).unwrap().ir;
        for (position, placeholder) in [(0, "struct S1"), (1, "struct S2")] {
            let target = ir.declaration.params[position].ty.pointee_struct().unwrap();
            assertions = assertions.replace(placeholder, &format!("struct {target}"));
        }
        syntax::run_printed(&printed, "", &assertions);
    }
    let address = binary.find("preserved_maximum").unwrap().addr;
    let program = common::Program::default();
    let printed = program.decompile(&mut binary, address, None).unwrap();
    assert!(!printed.contains("undefined"), "{printed}");
    let callee = binary.find("maximum_0").unwrap().addr;
    let callee = program.decompile(&mut binary, callee, None).unwrap();
    syntax::run_printed(
        &program.joined(&format!("{callee}\n{printed}")),
        "",
        "uint64_t input[2] = {0}, output[2];
        if ((uint32_t)preserved_maximum((void *)input, (void *)output, 0xabcdef12U) != 0xabcdef12U) __builtin_trap();",
    );
}

#[test]
fn printed_arm64_stores_preserve_the_incoming_result() {
    let mut binary = common::compiler::assembled(
        "arm64-preserved-result",
        "aarch64-unknown-linux-gnu",
        ".text
.globl clear_byte
.type clear_byte,@function
clear_byte:
strb wzr, [x1]
ret
.size clear_byte, .-clear_byte
.globl compare_store
.type compare_store,@function
compare_store:
cmp w1, #1
cset w8, hi
str x8, [x2]
ret
.size compare_store, .-compare_store
.globl dead_epilogue
.type dead_epilogue,@function
dead_epilogue:
stp x29, x30, [sp, #-16]!
mov x29, sp
sub sp, sp, #32
str w0, [sp, #28]
ldr w0, [sp, #28]
add sp, sp, #32
ldp x29, x30, [sp], #16
ret
ldr w0, [sp, #28]
add sp, sp, #32
ret
.size dead_epilogue, .-dead_epilogue
",
    );
    let mut code = String::new();
    for name in ["clear_byte", "compare_store", "dead_epilogue"] {
        let address = binary.find(name).unwrap().addr;
        let printed = binary.decompile(address, None).unwrap();
        assert!(!printed.contains("vlk_entry_stack_pointer"), "{printed}");
        assert!(!printed.contains(&format!("void {name}(")), "{printed}");
        assert!(printed.contains("a0"), "{printed}");
        code.push_str(&printed);
    }
    syntax::run_printed(
        &code,
        "",
        "uint8_t byte = 255; uint64_t value = 0;
         uint64_t inputs[] = {0, 1, 0xffffffff, 0x8000000000000000ULL, UINT64_MAX};
         for (unsigned i = 0; i < 5; ++i) {
             byte = 255;
             if ((uint64_t)clear_byte(inputs[i], &byte) != inputs[i] || byte != 0) __builtin_trap();
             for (unsigned j = 0; j < 4; ++j) {
                 value = 99;
                 if ((uint64_t)compare_store(inputs[i], j, &value) != inputs[i] || value != (j > 1)) __builtin_trap();
             }
             if ((uint32_t)dead_epilogue(inputs[i]) != (uint32_t)inputs[i]) __builtin_trap();
         }",
    );
}

#[test]
fn constant_address_spills_are_rematerialized_across_frame_only_calls() {
    let mut binary = common::compiler::assembled(
        "arm64-constant-spill",
        "aarch64-unknown-linux-gnu",
        ".text
.globl spill_helper
.type spill_helper,@function
spill_helper:
sub sp, sp, #16
str w0, [sp, #12]
ldr w0, [sp, #12]
add w0, w0, #1
add sp, sp, #16
ret
.size spill_helper, .-spill_helper
.globl spilled_address
.type spilled_address,@function
spilled_address:
stp x29, x30, [sp, #-64]!
mov x29, sp
mov x8, #0x400000000
str x8, [sp, #16]
mov w0, #1
bl spill_helper
ldr x8, [sp, #16]
ldr w0, [x8, #16]
ldp x29, x30, [sp], #64
ret
.size spilled_address, .-spilled_address
.globl write_spill
.type write_spill,@function
write_spill:
mov x1, #0x500000000
str x1, [x0]
ret
.size write_spill, .-write_spill
.globl changed_address
.type changed_address,@function
changed_address:
stp x29, x30, [sp, #-64]!
mov x29, sp
mov x8, #0x400000000
str x8, [sp, #16]
add x0, sp, #16
bl write_spill
ldr x8, [sp, #16]
ldr w0, [x8, #16]
ldp x29, x30, [sp], #64
ret
.size changed_address, .-changed_address
.globl replaced_address
.type replaced_address,@function
replaced_address:
stp x29, x30, [sp, #-64]!
mov x29, sp
mov x8, #0x400000000
str x8, [sp, #16]
add x0, sp, #16
bl write_spill
mov x8, #0x400000000
str x8, [sp, #16]
mov w0, #1
bl spill_helper
ldr x8, [sp, #16]
ldr w0, [x8, #16]
ldp x29, x30, [sp], #64
ret
.size replaced_address, .-replaced_address
",
    );
    let program = common::Program::default();
    let mut decompile = |name: &str| {
        let address = binary.find(name).unwrap().addr;
        program.decompile(&mut binary, address, None).unwrap()
    };
    let code = decompile("spilled_address");
    assert!(!code.contains("0x400000000"), "{code}");
    assert!(code.contains("0x400000010"), "{code}");
    let changed_code = decompile("changed_address");
    assert!(!changed_code.contains("0x400000010"), "{changed_code}");
    let replaced_code = decompile("replaced_address");
    assert!(replaced_code.contains("0x400000010"), "{replaced_code}");
    let helpers = ["spill_helper", "write_spill"].map(decompile).concat();
    syntax::run_printed(
        &program.joined(&format!("{helpers}{code}{changed_code}{replaced_code}")),
        "#include <sys/mman.h>\n",
        "void *page = mmap((void *)0x400000000ULL, 16384,
        PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON | MAP_FIXED, -1, 0);
        if (page == MAP_FAILED) __builtin_trap();
        for (uint32_t i = 0; i < 20; ++i) {
            *(uint32_t *)((uint8_t *)page + 16) = i * 0x9876543U;
            if ((uint32_t)spilled_address() != i * 0x9876543U) __builtin_trap();
        }
        void *other = mmap((void *)0x500000000ULL, 16384,
            PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON | MAP_FIXED, -1, 0);
        if (other == MAP_FAILED) __builtin_trap();
        *(uint32_t *)((uint8_t *)other + 16) = 123;
        if ((uint32_t)changed_address() != 123) __builtin_trap();
        if ((uint32_t)replaced_address() != 19 * 0x9876543U) __builtin_trap();
        munmap(other, 16384);
        munmap(page, 16384);",
    );
}

#[test]
fn a_full_call_argument_keeps_bits_also_used_by_a_narrow_argument() {
    let mut binary = common::compiler::assembled(
        "arm64-mixed-arguments",
        "aarch64-unknown-linux-gnu",
        ".text
.globl mixed_arguments
.type mixed_arguments,@function
mixed_arguments:
stp x29, x30, [sp, #-16]!
ldr x2, [x0]
sxth w1, w2
mov x0, #7
bl consume_mixed
ldp x29, x30, [sp], #16
ret
.size mixed_arguments, .-mixed_arguments
.globl consume_mixed
.type consume_mixed,@function
consume_mixed:
eor x0, x2, x1
ret
.size consume_mixed, .-consume_mixed
",
    );
    let program = common::Program::default();
    let mut decompile = |name: &str| {
        let address = binary.find(name).unwrap().addr;
        program.decompile(&mut binary, address, None).unwrap()
    };
    let callee = decompile("consume_mixed");
    let printed = decompile("mixed_arguments");
    assert!(
        printed.contains("uint64_t v") || printed.contains("int64_t v"),
        "{printed}"
    );
    syntax::run_printed(
        &program.joined(&format!("{callee}{printed}")),
        "",
        "uint64_t values[] = {0, 0xffff, 0x80000000, 0xffffffff, UINT64_C(0x8123456789abcdef), UINT64_MAX};
         for (unsigned i = 0; i < 6; ++i) {
             uint64_t expected = values[i] ^ (uint32_t)(int16_t)values[i];
             if ((uint64_t)mixed_arguments(&values[i]) != expected) return 1;
         }",
    );
}
