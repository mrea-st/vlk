use super::{X87Precision, elf};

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
