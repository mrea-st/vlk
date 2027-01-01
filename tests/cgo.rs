//! Go calling C through cgo: the C functions keep the platform's calling
//! convention and the prototypes their debug information gives, and the Go
//! functions keep Go's register convention.

use crate::common;

use vlk::service::Binary;

fn decompiled(fixture: &str, address: u64) -> String {
    let mut binary =
        Binary::open(&common::root().join("tests/data/cgo").join(fixture)).expect("a fixture");
    binary
        .decompile(address, None)
        .expect("the function's code")
}

/// Whether `code` has `prototype`, where `struct S_` stands for the tag of a structure of
/// the whole binary, and declares that structure as the frame
/// Go hands a trampoline: the count, the base and the factor.
fn has_frame_prototype(code: &str, prototype: &str) -> bool {
    let (before, after) = prototype
        .split_once("struct S_")
        .expect("a frame parameter");
    let words: Vec<&str> = code.split_whitespace().collect();
    let words = words.join(" ");
    code.lines().any(|line| {
        let Some(tag) = line
            .strip_prefix(before)
            .and_then(|rest| rest.strip_suffix(after))
            .and_then(|rest| rest.strip_prefix("struct S_"))
            .filter(|tag| tag.chars().all(|c| c.is_ascii_alphanumeric() || c == '_'))
        else {
            return false;
        };
        words.contains(&format!(
            "struct S_{tag} {{ uint32_t f_0; uint8_t gap_0x4[0x4]; uint64_t f_8; uint64_t f_10; }};"
        ))
    })
}

const C_SCALE: u64 = 0x46a550;
const C_CHECKSUM: u64 = 0x46a570;
const C_GREETING: u64 = 0x46a5b0;
const CFUNC_C_SCALE: u64 = 0x46a510;
const GO_SCALE: u64 = 0x46a240;
const GO_CHECKSUM: u64 = 0x46a2c0;
const GO_ADD: u64 = 0x46a3a0;

#[test]
fn c_functions_take_their_declared_prototypes() {
    for (address, prototype) in [
        (
            C_SCALE,
            "long int c_scale(int count, long int base, double factor) {",
        ),
        (
            C_CHECKSUM,
            "unsigned int c_checksum(const unsigned char *data, long unsigned int size) {",
        ),
        (C_GREETING, "char *c_greeting(int formal) {"),
        (
            CFUNC_C_SCALE,
            "void _cgo_0042ca5c174c_Cfunc_c_scale(struct S_ *v) {",
        ),
    ] {
        let code = decompiled("cgo_probe", address);
        if prototype.contains("struct S_") {
            assert!(has_frame_prototype(&code, prototype), "{code}");
        } else {
            assert!(code.contains(prototype), "{code}");
        }
    }
    // The trampoline passes the fields of the frame Go hands it in the
    // registers of the platform's convention.
    let code = decompiled("cgo_probe", CFUNC_C_SCALE);
    assert!(
        code.contains("c_scale(v->f_0, v->f_8, *(double *)((uint8_t *)v + 0x10));"),
        "{code}"
    );
}

#[test]
fn c_functions_without_symbols_take_the_platform_convention() {
    for (address, prototype) in [
        (
            C_SCALE,
            "int64_t sub_46a550(int32_t a0, uint64_t a1, double a2) {",
        ),
        (CFUNC_C_SCALE, "int64_t sub_46a510(struct S_ *a0) {"),
    ] {
        let code = decompiled("cgo_probe_stripped", address);
        if prototype.contains("struct S_") {
            assert!(has_frame_prototype(&code, prototype), "{code}");
        } else {
            assert!(code.contains(prototype), "{code}");
        }
    }
}

#[test]
fn go_functions_keep_the_go_convention() {
    for fixture in ["cgo_probe", "cgo_probe_stripped"] {
        for (address, lines) in [
            (
                GO_SCALE,
                &[
                    "int64_t main_scale(int32_t a0, int64_t a1, double a2) {",
                    "(a0, a1, v9);",
                ][..],
            ),
            (
                GO_CHECKSUM,
                &[
                    "int32_t main_checksum(int64_t a0, int64_t a1, int64_t a2) {",
                    "(a0, a1);",
                ],
            ),
            (GO_ADD, &["int64_t main_add(uint64_t a0, uint64_t a1) {"]),
        ] {
            let code = decompiled(fixture, address);
            // An argument of 32 bits has as many in its slot, whatever sign it is printed with.
            let plain = code.replace("(uint32_t)a0", "a0");
            for line in lines {
                assert!(plain.contains(line), "{fixture}: {code}");
            }
        }
    }
}
