//! What the name of a function, an import or one of a runtime, tells of it.

use std::sync::Arc;

use vlk_loader::loader::Image;
use vlk_program::program::{Arguments, Further, Returned, Source, Summary};
use vlk_types::types::{AbiLocation, Convention, Passing, Precision, ValueAbi};

use super::declared::of_type;

/// Functions of the Go and Rust runtimes that never return, which the
/// analysis cannot always prove: they throw, panic or exit through code it
/// does not follow. Names match exactly, or by prefix where they end in `*`.
const NORETURN_RUNTIME: &[&str] = &[
    "runtime.throw",
    "runtime.fatal",
    "runtime.fatalthrow",
    "runtime.fatalpanic",
    "runtime.gopanic",
    "runtime.Goexit",
    "runtime.panicdivide",
    "runtime.panicshift",
    "runtime.panicmem*",
    "runtime.panicIndex*",
    "runtime.panicSlice*",
    "runtime.goPanic*",
    "runtime.panicdottype*",
    "runtime.panicnildottype",
    "runtime.panicunsafe*",
    "os.Exit",
    "core::panicking::panic*",
    "core::panicking::assert_failed*",
    "core::option::unwrap_failed",
    "core::option::expect_failed",
    "core::result::unwrap_failed",
    "core::slice::index::slice_*",
    "core::str::slice_error_fail*",
    "alloc::alloc::handle_alloc_error",
    "alloc::raw_vec::capacity_overflow",
    "alloc::raw_vec::handle_error",
    "std::process::abort",
    "std::process::exit",
    "std::panicking::begin_panic*",
    "std::panicking::rust_panic_with_hook",
    "__rustc::rust_panic",
    "std::sys::pal::unix::abort_internal",
];

pub(crate) fn runtime_noreturn(name: &str) -> bool {
    NORETURN_RUNTIME
        .iter()
        .any(|known| match known.split_once('*') {
            Some((prefix, _)) => name.starts_with(prefix),
            None => name == *known,
        })
}

pub(crate) fn by_name(image: &Image, addr: u64) -> Summary {
    let Some(function) = image.functions.get(&addr) else {
        return Summary::default();
    };
    let Some(name) = function.name.as_deref() else {
        return Summary::default();
    };
    named(image, name, function.is_import_stub())
}

pub(crate) fn import(image: &Image, name: &str) -> Summary {
    named(image, name, true)
}

fn named(image: &Image, name: &str, imported: bool) -> Summary {
    let unprefixed = name
        .strip_prefix('_')
        .filter(|_| image.format == vlk_base::target::Format::MachO)
        .unwrap_or(name);
    // C reserves the names that begin with an underscore, so a function of the
    // program that has one is the library's own.
    let library = imported || unprefixed.starts_with('_');
    let noreturn = library && vlk_prototypes::prototypes::never_returns(unprefixed)
        || runtime_noreturn(unprefixed);
    let prototype = imported
        .then(|| vlk_prototypes::prototypes::for_image(name, image))
        .flatten();
    // Where the float ABI has no register for a float, its bits go in an
    // integer register.
    let in_float_register = |ty: &&vlk_types::types::CType| {
        ty.is_sse_float()
            && ty.precision().is_none_or(|precision| {
                image
                    .float_abi
                    .in_registers(u64::from(precision.bits() / 8))
            })
    };
    let arguments = prototype.map(|prototype| {
        let convention = vlk_prototypes::prototypes::i386_import(image, name).map_or(
            Convention::of(image.isa, image.format, false),
            |properties| properties.0,
        );
        if let Some(values) = in_declared_order(image, convention, prototype) {
            return Arc::new(Arguments {
                values,
                source: Source::Declared,
                read: None,
                further: None,
            });
        }
        let singles: Vec<bool> = prototype
            .params
            .iter()
            .filter(in_float_register)
            .map(|ty| ty.held(image.isa, image.float_abi).precision() == Some(Precision::Single))
            .collect();
        let floats = singles.len();
        let integers = prototype.params.len() - floats;
        let float_registers = convention.float_arguments();
        // On i386 those past the registers are words on the stack.
        let i386 = image.isa == vlk_base::target::Isa::I386;
        let in_registers = if i386 {
            integers
        } else {
            integers.min(convention.arguments().len())
        };
        let mut arguments = Arguments::leading(convention, in_registers, 0);
        if !i386 {
            for (slot, width) in stacked(image, convention, prototype).iter().enumerate() {
                arguments.push_stack(convention, slot, &[*width], false);
            }
        }
        // A variadic function may read floating-point arguments its format string asks for.
        let further = prototype.variadic.then_some(Further {
            integers: true,
            floats: true,
        });
        let floats = if prototype.variadic {
            0
        } else {
            floats.min(float_registers.len())
        };
        let mut arguments = arguments.with_floats(&float_registers[..floats]);
        for (register, _) in float_registers
            .iter()
            .zip(singles)
            .filter(|(_, single)| *single)
        {
            arguments.take_single(*register);
        }
        Arc::new(Arguments {
            source: Source::Declared,
            further,
            ..arguments
        })
    });
    Summary {
        arguments,
        noreturn,
        stack_results: [(0, 0); 9],
        first_unsettled: false,
        stack_bytes: None,
        stack_reached: None,
        indirect_result: false,
        narrow_return: prototype.is_some_and(vlk_prototypes::prototypes::Prototype::narrow_return),
        float_return: prototype
            .filter(|prototype| in_float_register(&&prototype.ret))
            .and_then(|prototype| prototype.ret.precision())
            .map_or(0, |precision| precision.bits() / 8),
        // The run-time ABI has it leave the other registers of arguments alone.
        clobbers: (image.isa == vlk_base::target::Isa::Arm32 && name == "__aeabi_read_tp")
            .then(|| [0, 12, 14].into_iter().collect()),
        returned: prototype.map_or(Returned::Unknown, |prototype| of_type(&prototype.ret)),
        writes_only_frame: false,
    }
}

/// The places of the parameters of `prototype` as it declares them, on a target of 64-bit
/// words: elsewhere the pairs of words are placed later.
fn in_declared_order(
    image: &Image,
    convention: Convention,
    prototype: &vlk_prototypes::prototypes::Prototype,
) -> Option<Vec<ValueAbi>> {
    if prototype.variadic || vlk_arch::arch::pointer_bytes(image.isa) != 8 {
        return None;
    }
    let params: Vec<_> = prototype.passed_params().cloned().collect();
    let abi = image.abi(convention);
    let mut values =
        crate::conventions::words::scalar_places(image.isa, abi, &params, None)?.arguments;
    for (value, ty) in values.iter_mut().zip(&params) {
        // The caller leaves the bytes past a short argument undefined. A big-endian one is
        // the last bytes of its word.
        if let Passing::Direct(pieces) = &mut value.passing
            && let [piece] = pieces.as_mut_slice()
            && matches!(piece.location, AbiLocation::Stack(_))
            && !crate::conventions::words::high_first(image)
            && let Some((bits, _)) = ty.integer()
        {
            piece.bytes = piece.bytes.min(u64::from(bits.div_ceil(8)));
        }
    }
    values
        .iter()
        .all(|value| matches!(value.passing, Passing::Direct(_)))
        .then_some(values)
}

/// The bytes a caller defines of each word of the stack the scalar parameters of
/// `prototype` take, or none where one word holds two of them or half of one.
fn stacked(
    image: &Image,
    convention: Convention,
    prototype: &vlk_prototypes::prototypes::Prototype,
) -> Vec<u8> {
    let Some(places) = crate::conventions::words::scalar_places(
        image.isa,
        image.abi(convention),
        &prototype.params,
        None,
    ) else {
        return Vec::new();
    };
    let words = places
        .stack_bytes()
        .div_ceil(u64::from(vlk_arch::arch::pointer_bytes(image.isa)));
    let pieces =
        places
            .arguments
            .iter()
            .zip(&prototype.params)
            .flat_map(|(value, ty)| match &value.passing {
                Passing::Direct(pieces) => pieces.iter().map(|piece| (piece, ty)).collect(),
                Passing::Indirect { .. } => Vec::new(),
            });
    let stacked: Vec<u8> = pieces
        .filter(|(piece, _)| matches!(piece.location, AbiLocation::Stack(_)))
        .map(|(piece, ty)| {
            let read = ty.integer().map_or(8, |(bits, _)| bits.div_ceil(8) as u8);
            // A short argument of a big-endian target is the last bytes of its word.
            if crate::conventions::words::high_first(image) {
                0
            } else {
                read.min(piece.bytes as u8)
            }
        })
        .collect();
    if stacked.len() as u64 == words {
        stacked
    } else {
        Vec::new()
    }
}
