use super::{FurtherFloats, SaveArea};
use crate::types::abi::{LayoutKind, TypeLayout};
use crate::types::{Abi, AbiLocation, Convention, Passing, Precision};
use vlk_base::target::Format;

const CONVENTIONS: [Convention; 14] = [
    Convention::SysV,
    Convention::Win64,
    Convention::Cdecl,
    Convention::Aapcs64,
    Convention::AppleArm64,
    Convention::WindowsArm64,
    Convention::Aapcs32,
    Convention::Lp64,
    Convention::Ilp32,
    Convention::O32,
    Convention::N64,
    Convention::PowerPc,
    Convention::Elfv2,
    Convention::Wasm,
];

fn scalar(size: u64, kind: LayoutKind) -> TypeLayout {
    TypeLayout {
        size,
        alignment: Some(size),
        kind,
        trivial: true,
    }
}

/// Where the second argument goes, after one named word.
fn further(convention: Convention, layout: TypeLayout) -> (AbiLocation, Option<AbiLocation>) {
    let word = scalar(convention.stack_slot_bytes() as u64, LayoutKind::Integer);
    let placed = Abi::new(convention, Format::Elf)
        .place(&[word, layout], Some(1), None)
        .expect("places");
    match &placed.arguments[1].passing {
        Passing::Direct(pieces) => (pieces[0].location, pieces[0].copy.map(|(place, _)| place)),
        Passing::Indirect { .. } => panic!("{convention:?} passes a scalar by reference"),
    }
}

#[test]
fn further_arguments_go_where_the_callee_looks_for_them() {
    for convention in CONVENTIONS {
        let Some(variadic) = convention.variadic() else {
            assert_eq!(convention, Convention::Wasm);
            continue;
        };
        let word = scalar(u64::from(variadic.stack.word), LayoutKind::Integer);
        let (location, _) = further(convention, word);
        let on_stack = matches!(location, AbiLocation::Stack(_));
        assert_eq!(on_stack, variadic.saves.is_none(), "{convention:?}");
        let double = scalar(8, LayoutKind::Float(Precision::Double));
        let (location, copy) = further(convention, double);
        let found = match copy.unwrap_or(location) {
            AbiLocation::Stack(_) => FurtherFloats::Stack,
            AbiLocation::Register(register) if convention.arguments().contains(&register) => {
                FurtherFloats::General
            }
            AbiLocation::Register(_) => FurtherFloats::Float,
        };
        assert_eq!(found, variadic.floats, "{convention:?}");
    }
}

#[test]
fn a_joined_save_area_ends_where_the_stack_arguments_start() {
    for convention in CONVENTIONS {
        let Some(variadic) = convention.variadic() else {
            continue;
        };
        if let Some(saves) = variadic.saves
            && let SaveArea::Joined(first) = saves.area
        {
            let end = first + convention.arguments().len() as i64 * i64::from(saves.word);
            assert_eq!(end, variadic.stack.start, "{convention:?}");
        }
    }
}
