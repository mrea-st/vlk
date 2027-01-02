use std::process::Command;

use serde_json::json;
use vlk::service::Binary;

use super::execute;
use crate::common;

const MASKS: &str = r#"
#define READ(name) ({ unsigned held; __asm__ volatile("mrs %0, " name : "=r"(held)); held; })
#define WRITE(name, value) __asm__ volatile("msr " name ", %0" : : "r"(value))
unsigned masks(void) {
    unsigned failed = READ("primask") | READ("basepri") | READ("ipsr");
    __asm__ volatile("cpsid i");
    failed |= READ("primask") != 1;
    __asm__ volatile("cpsie i");
    failed |= READ("primask") != 0;
    WRITE("basepri", 0x140);
    failed |= READ("basepri") != 0x40;
    WRITE("basepri_max", 0x80);
    failed |= READ("basepri") != 0x40;
    WRITE("basepri_max", 0x20);
    failed |= READ("basepri") != 0x20;
    WRITE("basepri_max", 0);
    failed |= READ("basepri") != 0x20;
    unsigned stack, main = READ("msp");
    __asm__ volatile("mov %0, sp" : "=r"(stack));
    __asm__ volatile("dmb; dsb; isb");
    return failed | (stack != main);
}
"#;

const EXCLUSIVE: &str = r#"
static unsigned counter = 5;
static unsigned long long wide = 0xffffffff;
unsigned exclusive(void) {
    unsigned before = __atomic_fetch_add(&counter, 3, __ATOMIC_SEQ_CST);
    unsigned long long old = __atomic_fetch_add(&wide, 1, __ATOMIC_SEQ_CST);
    return before != 5 || counter != 8 || old != 0xffffffff || wide != 0x100000000;
}
"#;

fn compiled(name: &str, source: &str, arguments: &[&str]) -> Binary {
    let directory = common::scratch(&format!("processor-{name}"));
    let (path, object) = (directory.join("code.c"), directory.join("code.elf"));
    std::fs::write(&path, source).expect("writing the fixture");
    let output = common::compiler::run(
        Command::new("clang")
            .args(arguments)
            .args(["-O2", "-ffreestanding", "-nostdlib", "-static"])
            .args(["-fuse-ld=lld", "-Wl,-e,0"])
            .arg(path)
            .arg("-o")
            .arg(&object),
        None,
    );
    assert!(output.status.success(), "{name}: {output:?}");
    Binary::open(&object).expect("opening the fixture")
}

#[test]
fn interrupts_are_masked_and_exclusive_stores_succeed() {
    let m_profile = ["--target=thumbv7em-none-eabi", "-mcpu=cortex-m4"];
    let binary = compiled("masks", MASKS, &m_profile);
    let report = execute(&binary, "masks", json!({}));
    assert_eq!(report.reason, "return", "{report:?}");
    assert_eq!(report.return_value, "0x0", "{report:?}");
    for (name, arguments) in [
        ("arm", ["--target=armv7-linux-gnueabihf", "-marm"]),
        ("thumb", ["--target=armv7-linux-gnueabihf", "-mthumb"]),
        (
            "aarch64",
            ["--target=aarch64-linux-gnu", "-mno-outline-atomics"],
        ),
    ] {
        let binary = compiled(name, EXCLUSIVE, &arguments);
        let report = execute(&binary, "exclusive", json!({}));
        assert_eq!(report.reason, "return", "{name}: {report:?}");
        assert_eq!(report.return_value, "0x0", "{name}: {report:?}");
    }
}

#[test]
fn a_conditional_instruction_is_traced_once_at_its_address() {
    let source = "__attribute__((naked)) int guarded(int value) {
    __asm__(\"cmp r0, #3\\n ittt ge\\n addge r1, r0, r0\\n strge.w r1, [sp, #256]\\n\"
            \"movge r0, #7\\n bx lr\");
}";
    let binary = compiled(
        "guarded",
        source,
        &["--target=armv7-linux-gnueabihf", "-mthumb"],
    );
    let start = binary.find("guarded").expect("the function").addr;
    let report = execute(&binary, "guarded", json!({"arguments": [5], "trace": true}));
    assert_eq!(report.return_value, "0x7", "{report:?}");
    let expected = [0, 2, 4, 6, 10, 12].map(|offset| vlk::addr::format(start + offset));
    assert_eq!(report.trace, expected);
}
