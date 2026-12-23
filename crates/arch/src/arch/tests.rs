use super::DataModel;
use vlk_base::target::{Format, Isa};

#[test]
fn an_adrp_forms_a_page_on_either_side() {
    let page = super::aarch64::page;
    // adrp x16, +1 page; adrp x0, -1 page; adr x0, 0
    assert_eq!(page(0xb000_0010, 0x2004), Some(0x3000));
    assert_eq!(page(0xf0ff_ffe0, 0x2ffc), Some(0x1000));
    assert_eq!(page(0xf0ff_ffe0, 0), Some(0xffff_ffff_ffff_f000));
    assert_eq!(page(0x1000_0000, 0x2000), None);
}

#[test]
fn long_follows_the_data_model_of_the_target() {
    let model = |isa, format| {
        let model = DataModel::of(isa, format);
        (model.pointer, model.long, model.long_double)
    };
    // ILP32.
    assert_eq!(model(Isa::I386, Format::Elf), (4, 4, 12));
    assert_eq!(model(Isa::Arm32, Format::Elf), (4, 4, 8));
    assert_eq!(model(Isa::Mips32, Format::Elf), (4, 4, 8));
    assert_eq!(model(Isa::RiscV32, Format::Elf), (4, 4, 16));
    assert_eq!(model(Isa::PowerPc, Format::Elf), (4, 4, 16));
    assert_eq!(model(Isa::I386, Format::Pe), (4, 4, 8));
    // LLP64.
    assert_eq!(model(Isa::X86_64, Format::Pe), (8, 4, 8));
    assert_eq!(model(Isa::AArch64, Format::Coff), (8, 4, 8));
    // LP64.
    assert_eq!(model(Isa::X86_64, Format::Elf), (8, 8, 16));
    assert_eq!(model(Isa::X86_64, Format::MachO), (8, 8, 16));
    assert_eq!(model(Isa::AArch64, Format::Elf), (8, 8, 16));
    assert_eq!(model(Isa::AArch64, Format::MachO), (8, 8, 8));
    assert_eq!(model(Isa::RiscV64, Format::Elf), (8, 8, 16));
    assert_eq!(model(Isa::Mips64, Format::Elf), (8, 8, 16));
    assert_eq!(model(Isa::PowerPc64, Format::Elf), (8, 8, 16));
}
