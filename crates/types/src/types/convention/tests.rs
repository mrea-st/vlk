use super::{CallKind, Convention, Extension, Registers};
use crate::types::CType;
use vlk_base::target::{Format, Isa};

fn named(name: &str) -> CType {
    CType::Named(name.to_owned())
}

fn extended(bits: u8, width: u8, signed: bool) -> Option<Extension> {
    Some(Extension {
        bits,
        width,
        signed,
    })
}

/// The extension of an argument of type `ty` and of a result of it.
fn both(convention: Convention, ty: &str) -> (Option<Extension>, Option<Extension>) {
    let ty = named(ty);
    (
        convention.argument_extension(&ty),
        convention.result_extension(&ty),
    )
}

#[test]
fn integer_results_leave_out_the_float_registers() {
    for (convention, expected) in [
        (Convention::SysV, &[0, 2][..]),
        (Convention::Win64, &[0]),
        (Convention::Aapcs64, &[0, 1]),
        (Convention::Aapcs32, &[0, 1]),
        (Convention::Lp64, &[0, 1]),
        (Convention::Ilp32, &[0, 1]),
        (Convention::O32, &[0, 1]),
        (Convention::N64, &[0, 1]),
        (Convention::PowerPc, &[0, 1]),
        (Convention::Elfv2, &[0, 1]),
        (Convention::GoAmd64, &[0, 3, 1, 7, 6, 8, 9, 10, 11]),
    ] {
        assert_eq!(convention.integer_results(), expected, "{convention:?}");
    }
}

#[test]
fn a_structure_of_floats_comes_back_in_as_many_registers_as_the_abi_gives_it() {
    for (convention, expected) in [
        (Convention::SysV, &[18, 20][..]),
        (Convention::Win64, &[18]),
        (Convention::Aapcs64, &[32, 34, 36, 38]),
        (Convention::Aapcs32, &[]),
        (Convention::Lp64, &[42, 43]),
        (Convention::Elfv2, &[37, 38, 39, 40, 41, 42, 43, 44]),
        (Convention::GoAmd64, &[18, 20, 22, 24]),
    ] {
        assert_eq!(convention.float_results(), expected, "{convention:?}");
    }
}

#[test]
fn risc_v_and_mips64_sign_extend_every_32_bit_integer() {
    for convention in [Convention::Lp64, Convention::N64] {
        for ty in [
            named("int"),
            named("unsigned int"),
            named("uint32_t"),
            CType::int(4, false),
            CType::I32,
        ] {
            assert_eq!(
                convention.argument_extension(&ty),
                extended(32, 64, true),
                "{ty:?}"
            );
            assert_eq!(
                convention.result_extension(&ty),
                extended(32, 64, true),
                "{ty:?}"
            );
        }
        for (ty, bits, signed) in [
            ("unsigned short", 16, false),
            ("short", 16, true),
            ("unsigned char", 8, false),
            ("signed char", 8, true),
            ("_Bool", 8, false),
        ] {
            let expected = extended(bits, 64, signed);
            assert_eq!(both(convention, ty), (expected, expected), "{ty}");
        }
    }
}

#[test]
fn power_elf_v2_extends_by_the_type_s_own_signedness() {
    for (ty, bits, signed) in [
        ("int", 32, true),
        ("unsigned int", 32, false),
        ("const short", 16, true),
        ("uint8_t", 8, false),
    ] {
        let expected = extended(bits, 64, signed);
        assert_eq!(both(Convention::Elfv2, ty), (expected, expected), "{ty}");
    }
}

/// The 32-bit Arm, RISC-V and PowerPC ABIs extend a narrow argument and
/// result to the word by the type's signedness; a word is the register.
#[test]
fn the_32_bit_abis_extend_bytes_and_halfwords_both_ways() {
    for convention in [Convention::Aapcs32, Convention::Ilp32, Convention::PowerPc] {
        for (ty, bits, signed) in [
            ("short", 16, true),
            ("unsigned short", 16, false),
            ("signed char", 8, true),
            ("uint8_t", 8, false),
            ("_Bool", 8, false),
        ] {
            let expected = extended(bits, 32, signed);
            assert_eq!(both(convention, ty), (expected, expected), "{ty}");
        }
        for ty in ["int", "unsigned int", "long", "long long"] {
            assert_eq!(both(convention, ty), (None, None), "{convention:?} {ty}");
        }
    }
}

/// The registers of a pair are two of those that pass arguments, in order.
#[test]
fn the_register_after_an_argument_register_passes_the_next_word() {
    for convention in [
        Convention::Aapcs32,
        Convention::O32,
        Convention::Ilp32,
        Convention::PowerPc,
        Convention::Regparm,
    ] {
        for pair in convention.arguments().windows(2) {
            assert_eq!(convention.register_after(pair[0]), pair[1]);
        }
    }
}

/// The o32 supplement has the caller promote bytes and halfwords, and
/// says nothing of the bits above a narrow result.
#[test]
fn mips_o32_extends_narrow_arguments_alone() {
    assert_eq!(
        both(Convention::O32, "short"),
        (extended(16, 32, true), None)
    );
    assert_eq!(
        both(Convention::O32, "unsigned char"),
        (extended(8, 32, false), None)
    );
    assert_eq!(both(Convention::O32, "int"), (None, None));
}

/// Apple's `AArch64` ABI has the caller extend an argument narrower than
/// 32 bits to 32 bits; the bits above, and a result's, stay undefined,
/// as everything does under the standard ABI.
#[test]
fn apple_aarch64_extends_narrow_arguments_to_32_bits() {
    let apple = |ty: &str| Convention::AppleArm64.argument_extension(&named(ty));
    assert_eq!(apple("short"), extended(16, 32, true));
    assert_eq!(apple("unsigned short"), extended(16, 32, false));
    assert_eq!(apple("bool"), extended(8, 32, false));
    assert_eq!(apple("int"), None);
    assert_eq!(apple("unsigned int"), None);
    assert_eq!(Convention::Aapcs64.result_extension(&named("short")), None);
    assert_eq!(both(Convention::Aapcs64, "short"), (None, None));
}

#[test]
fn a_plain_char_is_as_signed_as_the_abi_makes_it() {
    for (convention, signed) in [
        (Convention::N64, true),
        (Convention::O32, true),
        (Convention::Lp64, false),
        (Convention::Ilp32, false),
        (Convention::Elfv2, false),
        (Convention::PowerPc, false),
        (Convention::Aapcs32, false),
        (Convention::AppleArm32, true),
    ] {
        let width = if convention.splits_wide_arguments() {
            32
        } else {
            64
        };
        assert_eq!(
            convention.argument_extension(&named("const char")),
            extended(8, width, signed),
            "{convention:?}"
        );
    }
    assert_eq!(
        Convention::AppleArm64.argument_extension(&named("char")),
        extended(8, 32, true)
    );
}

#[test]
fn nothing_is_known_of_wide_values_or_where_the_abi_leaves_the_bits_open() {
    for convention in [Convention::Lp64, Convention::N64, Convention::Elfv2] {
        for ty in [
            named("long"),
            named("unsigned long"),
            named("uint64_t"),
            CType::U64,
            CType::pointer_to(named("int")),
            named("double"),
            named("float"),
            named("enum colour"),
            named("struct pair"),
            CType::Void,
        ] {
            assert_eq!(
                convention.argument_extension(&ty),
                None,
                "{convention:?} {ty:?}"
            );
            assert_eq!(convention.result_extension(&ty), None, "{ty:?}");
        }
    }
    for convention in [
        Convention::SysV,
        Convention::Win64,
        Convention::Aapcs64,
        Convention::GoAmd64,
        Convention::GoArm64,
        Convention::SyscallRiscv,
        Convention::SyscallMips64,
        Convention::SyscallPowerPc64,
        Convention::SyscallArm,
        Convention::SyscallMips,
        Convention::SyscallPowerPc,
        Convention::Wasm,
        Convention::Cdecl,
        Convention::Stdcall,
        Convention::Fastcall,
    ] {
        for ty in ["int", "unsigned char", "short"] {
            assert_eq!(both(convention, ty), (None, None), "{convention:?} {ty}");
        }
    }
}

#[test]
fn an_extension_repeats_the_top_bit_or_clears_the_bits_above() {
    let word = Extension {
        bits: 32,
        width: 64,
        signed: true,
    };
    assert_eq!(word.apply(0x1234_5678_8000_0000), 0xffff_ffff_8000_0000);
    assert_eq!(word.apply(0xffff_ffff_7fff_ffff), 0x7fff_ffff);
    let byte = Extension {
        bits: 8,
        width: 64,
        signed: false,
    };
    assert_eq!(byte.apply(0xffff_ffff_ffff_ff80), 0x80);
    let half = Extension {
        bits: 16,
        width: 64,
        signed: true,
    };
    assert_eq!(half.apply(0x8000), 0xffff_ffff_ffff_8000);
}

/// An extension to 32 bits leaves the bits above as they were.
#[test]
fn an_extension_to_a_word_keeps_the_bits_above_it() {
    let half = Extension {
        bits: 16,
        width: 32,
        signed: true,
    };
    assert_eq!(half.apply(0x1234_5678_0000_8000), 0x1234_5678_ffff_8000);
    assert_eq!(half.apply(0x0000_0000_ffff_7fff), 0x7fff);
    let byte = Extension {
        bits: 8,
        width: 32,
        signed: false,
    };
    assert_eq!(byte.apply(0xffff_ffff_ffff_ff80), 0xffff_ffff_0000_0080);
}

#[test]
fn call_stack_coordinates_distinguish_invoke_tail_and_syscall() {
    for (isa, convention, entry, invoke) in [
        (Isa::I386, Convention::Cdecl, 4, 0),
        (Isa::X86_64, Convention::SysV, 8, 0),
        (Isa::X86_64, Convention::Win64, 40, 32),
        (Isa::X86_64, Convention::GoAbi0, 8, 0),
        (Isa::AArch64, Convention::Aapcs64, 0, 0),
        (Isa::AArch64, Convention::GoAbi0Arm64, 8, 8),
        (Isa::AArch64, Convention::GoArm64, 8, 8),
    ] {
        assert_eq!(
            CallKind::Invoke.stack_offset(isa, convention, entry),
            Some(invoke)
        );
        assert_eq!(
            CallKind::Tail.stack_offset(isa, convention, entry),
            Some(entry)
        );
        assert_eq!(CallKind::Tail.push_bytes(isa, convention), Some(0));
    }
    for (isa, convention) in [
        (Isa::X86_64, Convention::SyscallX86),
        (Isa::AArch64, Convention::SyscallArm),
    ] {
        assert_eq!(CallKind::Syscall.push_bytes(isa, convention), Some(0));
        assert_eq!(CallKind::Syscall.stack_offset(isa, convention, 0), None);
        assert_eq!(CallKind::Invoke.push_bytes(isa, convention), None);
        assert_eq!(CallKind::Tail.push_bytes(isa, convention), None);
    }
    // The kernel reads the fifth argument where an o32 callee does.
    assert_eq!(
        CallKind::Syscall.stack_offset(Isa::Mips32, Convention::SyscallMips, 16),
        Some(16)
    );
}

#[test]
fn call_stack_coordinates_refuse_a_mismatch_and_an_overflow() {
    for convention in [
        Convention::SysV,
        Convention::Win64,
        Convention::GoAmd64,
        Convention::GoAbi0,
        Convention::GoWriteBarrier,
    ] {
        assert_eq!(CallKind::Invoke.push_bytes(Isa::AArch64, convention), None);
    }
    for (kind, isa, convention) in [
        (CallKind::Invoke, Isa::X86_64, Convention::Aapcs64),
        (CallKind::Syscall, Isa::X86_64, Convention::SyscallArm),
        (CallKind::Syscall, Isa::AArch64, Convention::SyscallX86),
        (CallKind::Invoke, Isa::Unsupported, Convention::SysV),
        (CallKind::Syscall, Isa::X86_64, Convention::SysV),
    ] {
        assert_eq!(kind.push_bytes(isa, convention), None);
    }
    assert_eq!(
        CallKind::Invoke.stack_offset(Isa::X86_64, Convention::SysV, i64::MIN),
        None
    );
    assert_eq!(
        CallKind::Tail.stack_offset(Isa::X86_64, Convention::SysV, i64::MIN),
        Some(i64::MIN)
    );
}

#[test]
fn go_s_write_barrier_returns_its_buffer_where_the_isa_puts_it() {
    for (isa, convention, result, other) in [
        (Isa::X86_64, Convention::GoWriteBarrier, 11, Isa::AArch64),
        (
            Isa::AArch64,
            Convention::GoWriteBarrierArm64,
            25,
            Isa::X86_64,
        ),
    ] {
        assert!(convention.go_write_barrier());
        assert_eq!(convention.results(), &[result]);
        assert!(convention.arguments().is_empty());
        assert!(convention.clobbers_register(None, result));
        assert!(!convention.clobbers_register(None, 0));
        assert_eq!(CallKind::Invoke.push_bytes(other, convention), None);
        assert!(CallKind::Invoke.push_bytes(isa, convention).is_some());
    }
    assert!(Convention::GoWriteBarrierArm64.clobbers_register(None, 27));
    assert!(!Convention::GoWriteBarrierArm64.clobbers_register(None, 11));
    assert!(!Convention::GoArm64.go_write_barrier());
    // It keeps the general registers alone, and what every Go function keeps.
    for (barrier, function, general) in [
        (Convention::GoWriteBarrier, Convention::GoAmd64, 16),
        (Convention::GoWriteBarrierArm64, Convention::GoArm64, 32),
    ] {
        let others = |convention: Convention| {
            let clobbered = convention.clobbered().iter().copied();
            clobbered
                .filter(|register| *register >= general)
                .collect::<Vec<_>>()
        };
        assert_eq!(others(barrier), others(function));
        assert!(!others(barrier).is_empty());
    }
}

/// The i386 System V ABI leaves the bits above a narrow argument undefined,
/// and the 32-bit Arm ABI does not.
#[test]
fn a_narrow_stack_slot_extends_its_value_whatever_the_abi_says() {
    for convention in [Convention::Cdecl, Convention::Stdcall, Convention::Aapcs32] {
        let slot = |ty: &str| convention.slot_extension(&named(ty), 32);
        assert_eq!(slot("short"), extended(16, 32, true), "{convention:?}");
        assert_eq!(
            slot("unsigned char"),
            extended(8, 32, false),
            "{convention:?}"
        );
        assert_eq!(slot("int"), None, "{convention:?}");
    }
}

/// Whatever convention a function of a target follows, the target lays its
/// types out in one way.
#[test]
fn a_definition_is_laid_out_for_every_convention_of_its_target() {
    let definition = |convention| crate::types::Definition {
        name: "struct pair".to_owned(),
        members: vec!["int a;".to_owned()],
        fields: vec!["a".to_owned()],
        contains: Vec::new(),
        size: 4,
        alignment: Some(4),
        compatible_with: vec![convention],
    };
    let targets = [
        vec![Convention::Cdecl, Convention::Thiscall, Convention::Regparm],
        vec![Convention::SysV, Convention::GoAmd64, Convention::GoAbi0],
        vec![Convention::Win64],
        vec![
            Convention::Aapcs64,
            Convention::AppleArm64,
            Convention::GoArm64,
        ],
        vec![Convention::O32],
        vec![Convention::N64],
        vec![Convention::Elfv2],
    ];
    for (at, target) in targets.iter().enumerate() {
        for known in target {
            for (other, conventions) in targets.iter().enumerate() {
                for asked in conventions {
                    assert_eq!(
                        definition(*known).laid_out_for(*asked),
                        at == other,
                        "{known:?}, {asked:?}"
                    );
                }
            }
        }
    }
}

/// Apple's 32-bit ARM code has had r9 as a scratch register since iOS 3.
#[test]
fn only_apples_32_bit_arm_calls_change_r9() {
    let of = |format| Convention::of(Isa::Arm32, format, false);
    let changed = |format| {
        of(format)
            .clobbered()
            .iter()
            .copied()
            .collect::<Registers>()
    };
    assert_eq!(of(Format::MachO), Convention::AppleArm32);
    assert_eq!(of(Format::Elf), Convention::Aapcs32);
    assert!(!changed(Format::Elf).contains(9));
    let mut expected = changed(Format::Elf);
    expected.insert(9);
    assert_eq!(changed(Format::MachO), expected);
}

/// [`Convention::clobbers_register`] searches them by halves.
#[test]
fn the_registers_a_call_may_change_are_listed_in_order() {
    for convention in [
        Convention::Aapcs64,
        Convention::AppleArm64,
        Convention::Aapcs32,
        Convention::AppleArm32,
        Convention::Lp64,
        Convention::Ilp32,
        Convention::O32,
        Convention::N64,
        Convention::SysV,
        Convention::Win64,
        Convention::Cdecl,
        Convention::Stdcall,
        Convention::Fastcall,
        Convention::Thiscall,
        Convention::Regparm,
        Convention::GoAmd64,
        Convention::GoArm64,
        Convention::SyscallX86,
        Convention::SyscallI386,
        Convention::SyscallArm,
        Convention::SyscallMips,
        Convention::SyscallMips64,
        Convention::SyscallRiscv,
        Convention::PowerPc,
        Convention::SyscallPowerPc,
        Convention::Elfv2,
        Convention::SyscallPowerPc64,
        Convention::GoWriteBarrier,
        Convention::GoWriteBarrierArm64,
        Convention::GoAbi0,
        Convention::GoAbi0Arm64,
        Convention::Wasm,
        Convention::WindowsArm64,
    ] {
        assert!(
            convention.clobbered().is_sorted_by(|one, next| one < next),
            "{convention:?}"
        );
    }
}
