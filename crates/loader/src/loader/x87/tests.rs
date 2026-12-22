use super::{X87Precision, elf, on_entry};
use crate::loader::Image;
use vlk_base::target::{Format, Isa};

/// A Windows program whose entry calls the function at 0x1010, which calls the one
/// at 0x1020; `rest` follows at 0x1030.
fn program(called: &[u8], rest: &[u8]) -> Option<X87Precision> {
    let mut code = vec![0x90; 0x30];
    code[..6].copy_from_slice(&[0xe8, 0x0b, 0, 0, 0, 0xc3]);
    code[0x10..0x16].copy_from_slice(&[0xe8, 0x0b, 0, 0, 0, 0xc3]);
    code[0x20..0x20 + called.len()].copy_from_slice(called);
    code.extend(rest);
    let mut image = Image::from_code(Isa::I386, 0x1000, code);
    image.format = Format::Pe;
    image.entry = Some(0x1000);
    assert_eq!(on_entry(&image, false), None);
    on_entry(&image, true)
}

/// push 0x30000; push `value`; call [0x2000]; ret
fn asks(value: u32) -> Vec<u8> {
    let mut code = vec![0x68, 0, 0, 3, 0, 0x68];
    code.extend(value.to_le_bytes());
    code.extend([0xff, 0x15, 0, 0x20, 0, 0, 0xc3]);
    code
}

const RESET: [u8; 3] = [0xdb, 0xe3, 0xc3];

#[test]
fn the_start_code_of_a_windows_program_tells_the_precision() {
    let plain = [0xc3];
    assert_eq!(program(&RESET, &[]), Some(X87Precision::Extended));
    assert_eq!(program(&plain, &asks(0x10000)), Some(X87Precision::Double));
    assert_eq!(program(&plain, &[]), None);
    assert_eq!(program(&plain, &asks(0x20000)), None);
    assert_eq!(program(&plain, &asks(0)), None);
    // Both, and a reset in a function that does something else.
    assert_eq!(program(&RESET, &asks(0x10000)), None);
    assert_eq!(program(&[0x40, 0xdb, 0xe3, 0xc3], &[]), None);
}

#[test]
fn the_system_of_an_elf_file_tells_the_precision() {
    let of = |os_abi, section| elf(Some(os_abi), [".text", section].into_iter());
    assert_eq!(of(0, ".data"), Some(X87Precision::Extended));
    assert_eq!(of(3, ".data"), Some(X87Precision::Extended));
    assert_eq!(of(9, ".data"), Some(X87Precision::Double));
    assert_eq!(of(0, ".note.netbsd.ident"), None);
    assert_eq!(of(0, ".note.openbsd.ident"), None);
    assert_eq!(of(6, ".data"), None);
}
