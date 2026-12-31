//! The system instructions of x86, which print as themselves and keep their order.

use crate::common::{self, in_order};

const X86_64: &str = "x86_64-linux-gnu";
const I386: &str = "i386-linux-gnu";

/// The code printed for the function of `code`, which the compiler takes for the same target.
fn printed(target: &str, code: &str) -> String {
    let assembly = format!(
        ".intel_syntax noprefix\n.text\n.globl f\n.type f, @function\nf:\n{code}\n.size f, .-f\n"
    );
    let mut binary = common::compiler::assembled("x86-system", target, &assembly);
    let code = common::printed(&mut binary, "f");
    let _ = common::compiler::object(
        "x86-system-printed",
        &[
            &format!("--target={target}"),
            "-O2",
            "-ffreestanding",
            "-msse2",
        ],
        &code,
    );
    code
}

#[test]
fn accesses_stay_where_interrupts_are_disabled() {
    let code = printed(
        X86_64,
        "pushfq\n cli\n mov eax, [rdi]\n inc eax\n mov [rdi], eax\n call g\n sti\n popfq\n ret",
    );
    in_order(&code, &["cli", "++*", "g(", "sti", "return"]);
    let code = printed(I386, "cli\n invlpg [ecx]\n wbinvd\n sti\n hlt\n ret");
    in_order(&code, &["cli", "invlpg %0", "wbinvd", "sti", "hlt"]);
}

#[test]
fn registers_of_the_processor_are_read_and_written() {
    let code = printed(
        X86_64,
        "mov rax, cr0\n and rax, -65537\n mov cr0, rax\n mov ax, ds\n mov es, eax\n ret",
    );
    in_order(
        &code,
        &["%%cr0, %q0", "%q0, %%cr0", "%%ds, %k0", "%k0, %%es"],
    );
    let code = printed(
        X86_64,
        "mov ecx, edi\n rdmsr\n shl rdx, 32\n or rax, rdx\n ret",
    );
    in_order(&code, &["rdmsr", "return", "<< 32"]);
    let code = printed(I386, "mov ecx, [esp + 4]\n lgdt [ecx]\n sidt [ecx]\n ret");
    in_order(&code, &["lgdt %0", "sidt %0"]);
}

/// The new base is what later accesses through the segment add.
#[test]
fn a_written_segment_base_is_the_one_read_after() {
    let code = printed(X86_64, "wrfsbase rdi\n mov rax, fs:[8]\n ret");
    in_order(&code, &["wrfsbase %q0", "return"]);
    assert!(!code.contains("unsupported"), "{code}");
    let code = printed(
        I386,
        "mov eax, [esp + 4]\n mov gs, eax\n mov eax, gs:[8]\n ret",
    );
    in_order(&code, &["unsupported"]);
}

#[test]
fn ports_are_accessed_one_element_at_a_time() {
    let code = printed(
        X86_64,
        "mov dx, 0x3fd\n in al, dx\n test al, 32\n je 1f\n mov eax, edi\n mov dx, 0x3f8\n\
         out dx, al\n 1: ret",
    );
    in_order(&code, &["in %w1, %0", "out %1, %w0"]);
    let code = printed(
        I386,
        "push edi\n mov edi, [esp + 8]\n mov edx, [esp + 12]\n mov ecx, 256\n cld\n rep insw\n\
         pop edi\n ret",
    );
    in_order(&code, &["in %w1, %0"]);
    assert!(!code.contains("unsupported"), "{code}");
}

/// The carry says whether there was a number.
#[test]
fn a_random_number_comes_with_its_success() {
    let code = printed(X86_64, "1: rdrand rax\n jae 1b\n ret");
    in_order(&code, &["rdrand %0", "setc %1", "return"]);
    assert!(!code.contains("unsupported"), "{code}");
}

/// No C operation is equal to an estimate, and none is printed as one.
#[test]
fn an_estimate_is_named_as_the_instruction() {
    for (body, name) in [
        ("rcpss xmm0, xmm0\n ret", "vlk_rcpss"),
        ("rsqrtps xmm0, xmm0\n ret", "vlk_rsqrtps"),
        ("vrcpps ymm0, ymm0\n ret", "vlk_rcpps"),
        ("vrsqrt14pd zmm0, zmm0\n ret", "vlk_rsqrt14pd"),
    ] {
        let code = printed(X86_64, body);
        in_order(&code, &[&format!("static inline uint64_t {name}("), "f("]);
        assert!(
            common::body(&code).contains(&format!("{name}(")),
            "{name}:\n{code}"
        );
        assert!(!code.contains("unsupported"), "{code}");
    }
}

/// The interrupt is certain, the registers it uses are not.
#[test]
fn a_software_interrupt_prints_with_a_note_on_its_registers() {
    let code = printed(
        X86_64,
        "mov dword ptr [rdi], 1\n int 0x2e\n mov eax, [rdi]\n ret",
    );
    in_order(
        &code,
        &[
            "= 1",
            "int $0x2e",
            "unsupported: registers that int $0x2e takes",
        ],
    );
}
