//! The system instructions of 32-bit ARM, which print as themselves and keep their order.

use crate::common;
use vlk::service::Binary;

const M_PROFILE: &str = "thumbv7em-none-eabi";
const A_PROFILE: &str = "armv7a-none-eabi";
const VERSION_8: &str = "armv8a-none-eabi";

/// The function `code` alone in an object of `target`.
fn assembled(target: &str, code: &str) -> Binary {
    let thumb = if target.starts_with("thumb") {
        ".thumb\n.thumb_func\n"
    } else {
        ""
    };
    let assembly = format!(
        ".syntax unified\n.text\n.p2align 2\n.globl f\n.type f, %function\n{thumb}f:\n{code}\n\
         .size f, .-f\n"
    );
    common::compiler::assembled("arm32-system", target, &assembly)
}

/// The body printed for `code`, whose C the compiler takes for the same target.
fn printed(target: &str, code: &str) -> String {
    let code = common::printed(&mut assembled(target, code), "f");
    let _ = common::compiler::object(
        "arm32-system-printed",
        &[&format!("--target={target}"), "-O2", "-ffreestanding"],
        &code,
    );
    common::body(&code).to_owned()
}

/// Asserts that `parts` stand in `code` in this order, one after another.
fn in_order(code: &str, parts: &[&str]) {
    let mut rest = code;
    for part in parts {
        let at = rest
            .find(part)
            .unwrap_or_else(|| panic!("no {part:?} in its place:\n{code}"));
        rest = &rest[at + part.len()..];
    }
}

#[test]
fn accesses_and_calls_stay_where_interrupts_are_masked() {
    let code = printed(
        M_PROFILE,
        "push {r4, lr}\n mov r4, r0\n mrs r1, primask\n cpsid i\n ldr r2, [r4]\n adds r2, #1\n\
         str r2, [r4]\n bl g\n msr primask, r1\n ldr r0, [r4]\n pop {r4, pc}",
    );
    in_order(
        &code,
        &[
            "mrs %0, primask",
            "cpsid i",
            "++*",
            "g(",
            "msr primask, %0",
            "return",
        ],
    );
    let code = printed(
        M_PROFILE,
        "movs r2, #80\n msr basepri, r2\n ldr r1, [r0]\n movs r2, #0\n msr basepri, r2\n\
         mov r0, r1\n bx lr",
    );
    in_order(&code, &["basepri, %0", "*a0", "basepri, %0", "return"]);
}

#[test]
fn each_read_of_a_special_register_is_one_read() {
    let code = printed(
        M_PROFILE,
        "mrs r0, basepri\n mrs r1, basepri\n subs r0, r0, r1\n bx lr",
    );
    assert_eq!(code.matches("mrs %0, basepri").count(), 2, "{code}");
}

#[test]
fn a_write_of_a_special_register_stays_and_keeps_its_name() {
    let code = printed(
        M_PROFILE,
        "msr basepri_max, r0\n msr basepri, r0\n msr faultmask, r1\n bx lr",
    );
    in_order(
        &code,
        &[
            "msr basepri_max, %0",
            "msr basepri, %0",
            "msr faultmask, %0",
        ],
    );
}

#[test]
fn a_status_read_takes_what_the_code_decides_from_it() {
    let code = printed(A_PROFILE, "mrs r0, cpsr\n and r0, r0, #0x1f\n bx lr");
    in_order(&code, &["mrs %0, apsr", "& 0x1f"]);
    let code = printed(
        A_PROFILE,
        "cmp r0, r1\n mrs r0, cpsr\n and r0, r0, #0x40000000\n bx lr",
    );
    in_order(&code, &["return", "a0 == a1"]);
    assert!(!code.contains("mrs"), "{code}");
    // Before anything decides the flags they are the register's own.
    let code = printed(A_PROFILE, "mrs r0, cpsr\n bx lr");
    assert!(!code.contains("on entry"), "{code}");
    in_order(&code, &["mrs %0, apsr", "return"]);
}

/// The control bits hold the mode, which says what r8 to r14 are.
#[test]
fn a_status_write_is_lifted_where_the_registers_stay_the_same() {
    let code = printed(
        A_PROFILE,
        "mrs r2, cpsr\n orr r3, r2, #0x80\n msr cpsr_c, r3\n ldr r1, [r0]\n add r1, r1, #1\n\
         str r1, [r0]\n msr cpsr_c, r2\n bx lr",
    );
    assert!(!code.contains("unsupported"), "{code}");
    in_order(
        &code,
        &["mrs %0, apsr", "msr cpsr_c, %0", "++*", "msr cpsr_c, %0"],
    );
    let code = printed(A_PROFILE, "msr cpsr_c, r0\n bx lr");
    in_order(&code, &["unsupported: ARM msr cpsr_c"]);
    let code = printed(A_PROFILE, "cps #0x13\n mov r0, sp\n bx lr");
    in_order(&code, &["unsupported: ARM cps"]);
}

#[test]
fn a_write_of_the_stack_pointer_is_lifted_where_nothing_reads_it_after() {
    let code = printed(M_PROFILE, "msr psp, r0\n bx lr");
    in_order(&code, &["msr psp, %0"]);
    let code = printed(M_PROFILE, "msr msp, r0\n cpsie i\n svc #0\n nop\n bx lr");
    in_order(&code, &["msr msp, %0", "cpsie i", "svc #0"]);
    let code = printed(
        M_PROFILE,
        "msr control, r0\n isb\n push {r1}\n pop {r0}\n bx lr",
    );
    in_order(&code, &["unsupported: ARM msr control"]);
}

#[test]
fn a_supervisor_call_says_that_its_registers_are_not_known() {
    let code = printed(M_PROFILE, "movs r0, #3\n svc #5\n bx lr");
    in_order(&code, &["svc #5", "unsupported: registers that svc 0x5"]);
}

#[test]
fn coprocessor_accesses_print_as_themselves() {
    let code = printed(
        A_PROFILE,
        "mrc p15, 0, r2, c1, c0, 0\n orr r2, r2, #1\n mcr p15, 0, r2, c1, c0, 0\n\
         mrrc p15, 0, r0, r1, c14\n bx lr",
    );
    in_order(
        &code,
        &[
            "mrc p15, 0, %0, c1, c0, 0",
            "mcr p15, 0, %0, c1, c0, 0",
            "mrrc p15, 0, %0, %1, c14",
            "return",
        ],
    );
    let code = printed(A_PROFILE, "ldc p1, c2, [r0], #8\n stc p1, c2, [r0]\n bx lr");
    in_order(&code, &["ldc p1, c2, [%0]", "stc p1, c2, [%0]"]);
}

#[test]
fn exclusive_loops_are_atomic_operations() {
    let code = printed(
        M_PROFILE,
        "1: ldrex r2, [r0]\n adds r2, r2, r1\n strex r3, r2, [r0]\n cmp r3, #0\n bne 1b\n\
         mov r0, r2\n bx lr",
    );
    in_order(&code, &["__atomic_fetch_add("]);
    let code = printed(
        A_PROFILE,
        "1: ldrexb r3, [r0]\n strexb r2, r1, [r0]\n cmp r2, #0\n bne 1b\n mov r0, r3\n bx lr",
    );
    in_order(&code, &["__atomic_exchange"]);
    let code = printed(
        M_PROFILE,
        "1: ldrex r3, [r0]\n cmp r3, r1\n bne 2f\n strex r12, r2, [r0]\n cmp r12, #0\n bne 1b\n\
         2: mov r0, r3\n bx lr",
    );
    in_order(&code, &["__atomic_compare_exchange_n("]);
    assert!(!code.contains("__atomic_load_n"), "{code}");
}

/// Its result is zero where it stored.
#[test]
fn an_exclusive_store_alone_keeps_its_result() {
    let code = printed(
        M_PROFILE,
        "strex r2, r1, [r0]\n cmp r2, #0\n ite eq\n moveq r0, #1\n movne r0, #0\n bx lr",
    );
    in_order(&code, &["strex %0, %2, [%1]", "return", "== 0"]);
    let code = printed(A_PROFILE, "ldrexd r2, r3, [r0]\n eor r0, r2, r3\n bx lr");
    in_order(&code, &["ldrexd %0, %H0, [%1]"]);
}

#[test]
fn ordered_accesses_and_the_old_swap_are_atomic() {
    let code = printed(
        VERSION_8,
        "lda r1, [r0]\n stlb r1, [r2]\n mov r0, r1\n bx lr",
    );
    in_order(&code, &["__atomic_load_n(", "__atomic_store_n("]);
    let code = printed("armv5te-none-eabi", "swp r0, r1, [r2]\n bx lr");
    in_order(&code, &["__atomic_exchange_n("]);
}
