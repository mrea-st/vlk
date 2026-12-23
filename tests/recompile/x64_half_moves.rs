use super::*;

#[test]
fn printed_half_vector_moves_preserve_the_other_half_and_store_eight_bytes() {
    let mut source = String::from(".text\n");
    for instruction in ["movlps", "movlpd", "movhps", "movhpd"] {
        for load in [false, true] {
            let name = format!("half_{instruction}_{load}");
            let body = if load {
                format!("{instruction} (%rsi), %xmm0\nmovdqu %xmm0, (%rdx)")
            } else {
                format!("{instruction} %xmm0, (%rsi)")
            };
            writeln!(source, ".globl {name}\n.type {name},@function\n{name}:\nmovdqu (%rdi), %xmm0\n{body}\nmovl $7, %eax\nret\n.size {name}, .-{name}").unwrap();
        }
    }
    let mut checked = syntax::Checked::default();
    let mut binary =
        common::compiler::assembled("x64-half-moves", "x86_64-unknown-linux-gnu", &source);
    for instruction in ["movlps", "movlpd", "movhps", "movhpd"] {
        for load in [false, true] {
            let name = format!("half_{instruction}_{load}");
            let address = binary.find(&name).unwrap().addr;
            let code = checked
                .program
                .decompile(&mut binary, address, None)
                .unwrap();
            assert!(!code.contains("unsupported"), "{code}");
            let high = instruction.starts_with("movh");
            let checks = if load {
                let expected = if high { "a[0], b" } else { "b, a[1]" };
                format!(
                    "uint64_t expected[2] = {{{expected}}}; if ({name}((uintptr_t)a, (uintptr_t)&b, (uintptr_t)out) != 7 || memcmp(out, expected, sizeof out)) return 1;"
                )
            } else {
                let half = usize::from(high);
                format!(
                    "if ({name}((uintptr_t)a, (uintptr_t)out) != 7 || out[0] != a[{half}] || out[1] != UINT64_MAX) return 1;"
                )
            };
            checked.add(
                &name,
                &code,
                &format!(
                    "uint64_t a[2] = {{UINT64_C(0xfedcba9876543210), UINT64_C(0x0123456789abcdef)}}; uint64_t b = UINT64_C(0x8877665544332211); uint64_t out[2] = {{UINT64_MAX, UINT64_MAX}}; {checks}"
                ),
            );
        }
    }
    checked.run("#include <string.h>\n");
}

#[test]
fn printed_partial_writes_keep_address_derived_upper_bits_as_numbers() {
    let mut binary = common::compiler::assembled(
        "x64-partial-address",
        "x86_64-unknown-linux-gnu",
        ".text\n.globl partial_address\n.type partial_address,@function\npartial_address:\nmovabsq $0x100019118, %rax\nmovw (%rdi), %ax\nmovq %rax, (%rsi)\nxorl %eax, %eax\nret\n.size partial_address, .-partial_address\n",
    );
    let address = binary.find("partial_address").unwrap().addr;
    let code = binary.decompile(address, None).unwrap();
    assert!(code.contains("0x100010000"), "{code}");
    syntax::run_printed(
        &code,
        "",
        "uint16_t input = 0xface; uint64_t output = 0; partial_address(&input, &output); if (output != UINT64_C(0x10001face)) return 1;",
    );
}
