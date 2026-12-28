use rustc_hash::FxHashSet;
use vlk_base::target::Isa;
use vlk_loader::loader::Image;
use vlk_program::program::Program;

use super::{Offset, Offsets};
use crate::analysis::lifts::lift;

/// The code each compiler makes for a frame of 36864 bytes and more, touched page by page.
#[test]
fn a_frame_made_page_by_page_is_made_at_once() {
    let cases: [(&str, Isa, &[u8], Option<i64>); 7] = [
        // lea r11, [rsp-9000h]; 1: sub rsp, 1000h; or qword ptr [rsp], 0; cmp rsp, r11; jne 1b;
        // sub rsp, 0D10h; ret.
        (
            "an end computed at once",
            Isa::X86_64,
            &[
                0x4c, 0x8d, 0x9c, 0x24, 0x00, 0x70, 0xff, 0xff, 0x48, 0x81, 0xec, 0x00, 0x10, 0x00,
                0x00, 0x48, 0x83, 0x0c, 0x24, 0x00, 0x4c, 0x39, 0xdc, 0x75, 0xef, 0x48, 0x81, 0xec,
                0x10, 0x0d, 0x00, 0x00, 0xc3,
            ],
            Some(0x9d10),
        ),
        // mov r11, rsp; sub r11, 9000h; 1: sub rsp, 1000h; mov qword ptr [rsp], 0; cmp rsp, r11;
        // jne 1b; sub rsp, 0D10h; ret.
        (
            "a copy moved to the end",
            Isa::X86_64,
            &[
                0x49, 0x89, 0xe3, 0x49, 0x81, 0xeb, 0x00, 0x90, 0x00, 0x00, 0x48, 0x81, 0xec, 0x00,
                0x10, 0x00, 0x00, 0x48, 0xc7, 0x04, 0x24, 0x00, 0x00, 0x00, 0x00, 0x4c, 0x39, 0xdc,
                0x75, 0xec, 0x48, 0x81, 0xec, 0x10, 0x0d, 0x00, 0x00, 0xc3,
            ],
            Some(0x9d10),
        ),
        // lea eax, [esp-9000h]; 1: sub esp, 1000h; or dword ptr [esp], 0; cmp esp, eax; jne 1b;
        // sub esp, 0C48h; ret.
        (
            "32 bits",
            Isa::I386,
            &[
                0x8d, 0x84, 0x24, 0x00, 0x70, 0xff, 0xff, 0x81, 0xec, 0x00, 0x10, 0x00, 0x00, 0x83,
                0x0c, 0x24, 0x00, 0x39, 0xc4, 0x75, 0xf2, 0x81, 0xec, 0x48, 0x0c, 0x00, 0x00, 0xc3,
            ],
            Some(0x9c48),
        ),
        // lui t0, 9; sub t1, sp, t0; lui t2, 1; 1: sub sp, sp, t2; sd zero, 0(sp); bne sp, t1, 1b;
        // addi sp, sp, -800h; ret.
        (
            "a page in a register",
            Isa::RiscV64,
            &[
                0xa5, 0x62, 0x33, 0x03, 0x51, 0x40, 0x85, 0x63, 0x33, 0x01, 0x71, 0x40, 0x02, 0xe0,
                0xe3, 0x1d, 0x61, 0xfe, 0x13, 0x01, 0x01, 0x80, 0x82, 0x80,
            ],
            Some(0x9800),
        ),
        // mr 0, 1; stdu 0, -3200(1); li 12, 9; mtctr 12; 1: stdu 0, -4096(1); bdnz 1b; blr.
        (
            "a count of the pages",
            Isa::PowerPc64,
            &[
                0x78, 0x0b, 0x20, 0x7c, 0x81, 0xf3, 0x01, 0xf8, 0x09, 0x00, 0x80, 0x39, 0xa6, 0x03,
                0x89, 0x7d, 0x01, 0xf0, 0x01, 0xf8, 0xfc, 0xff, 0x00, 0x42, 0x20, 0x00, 0x80, 0x4e,
            ],
            Some(0x9c80),
        ),
        // lea r11, [rsp-9000h]; 1: sub rsp, 8; mov qword ptr [rsp], 0; cmp rsp, r11; jne 1b; ret.
        (
            "an array filled with zeros",
            Isa::X86_64,
            &[
                0x4c, 0x8d, 0x9c, 0x24, 0x00, 0x70, 0xff, 0xff, 0x48, 0x83, 0xec, 0x08, 0x48, 0xc7,
                0x04, 0x24, 0x00, 0x00, 0x00, 0x00, 0x4c, 0x39, 0xdc, 0x75, 0xef, 0xc3,
            ],
            None,
        ),
        // lea r11, [rsp-9000h]; 1: sub rsp, 1000h; mov [rsp], rdi; cmp rsp, r11; jne 1b; ret.
        (
            "a value on each page",
            Isa::X86_64,
            &[
                0x4c, 0x8d, 0x9c, 0x24, 0x00, 0x70, 0xff, 0xff, 0x48, 0x81, 0xec, 0x00, 0x10, 0x00,
                0x00, 0x48, 0x89, 0x3c, 0x24, 0x4c, 0x39, 0xdc, 0x75, 0xf0, 0xc3,
            ],
            None,
        ),
    ];
    for (name, isa, code, made) in cases {
        let program = Program::new(Image::from_code(isa, 0, code.to_vec()));
        let blocks = lift(&program, 0, code.len() as u64, &FxHashSet::default()).expect("lifts");
        let Some(made) = made else {
            assert!(blocks.len() > 1, "{name}: {blocks:#?}");
            continue;
        };
        assert_eq!(blocks.len(), 1, "{name}: {blocks:#?}");
        let mut held = Offsets::new(isa);
        blocks[0].stmts.iter().for_each(|stmt| held.step(stmt));
        let sp = vlk_arch::arch::stack_pointer(isa);
        let expected = Offset {
            from: Some(sp),
            by: -made,
        };
        assert!(held.register(sp) == Some(expected), "{name}: {blocks:#?}");
    }
}

#[test]
fn a_frame_made_page_by_page_is_made_past_the_branch_around_the_loop() {
    // lea rax, [rsp-1000h]; cmp rsp, rax; je past the loop; sub rsp, 1000h;
    // or qword ptr [rsp+0FF8h], 0; cmp rsp, rax; jne back to the sub; add rsp, 1000h; ret.
    let code = [
        0x48, 0x8d, 0x84, 0x24, 0x00, 0xf0, 0xff, 0xff, 0x48, 0x39, 0xc4, 0x74, 0x15, 0x48, 0x81,
        0xec, 0x00, 0x10, 0x00, 0x00, 0x48, 0x83, 0x8c, 0x24, 0xf8, 0x0f, 0x00, 0x00, 0x00, 0x48,
        0x39, 0xc4, 0x75, 0xeb, 0x48, 0x81, 0xc4, 0x00, 0x10, 0x00, 0x00, 0xc3,
    ];
    let program =
        vlk_program::program::Program::new(Image::from_code(Isa::X86_64, 0, code.to_vec()));
    let blocks = lift(&program, 0, code.len() as u64, &FxHashSet::default()).expect("lifts");
    assert_eq!(blocks.len(), 1, "{blocks:#?}");
    let within = &blocks[0].stmts;
    assert!(
        within.iter().all(|stmt| stmt.targets().next().is_none()),
        "{within:#?}"
    );
}
