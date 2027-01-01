//! What the name of a function tells of how it takes and returns floats.

use vlk_base::target::{FloatAbi, Isa};
use vlk_loader::loader::Image;

/// The name of the function at `address`, or of the symbol whose import
/// entry it is, and whether another module defines it.
pub(crate) fn callee_name(image: &Image, address: u64) -> Option<(&str, bool)> {
    let (name, outside) = symbol_name(image, address)?;
    // Symbols have an underscore before each C name in Mach-O, and on i386 in Windows.
    let decorated = match image.format {
        vlk_base::target::Format::MachO => true,
        vlk_base::target::Format::Pe => image.isa == Isa::I386,
        _ => false,
    };
    let helper = name
        .strip_prefix('_')
        .filter(|name| decorated && vlk_prototypes::prototypes::runtime(name).is_some());
    Some((helper.unwrap_or(name), outside))
}

fn symbol_name(image: &Image, address: u64) -> Option<(&str, bool)> {
    match image.functions.get(&address) {
        Some(function) => function
            .name
            .as_deref()
            .map(|name| (name, function.is_import_stub())),
        None => image
            .imports
            .get(&address)
            .filter(|_| {
                image
                    .import_addends
                    .get(&address)
                    .is_none_or(|addend| *addend == 0)
            })
            .map(|name| (name.as_str(), true)),
    }
}

/// The float ABI a call to the function at `address` uses: the ARM run-time
/// helpers take and return floats in core registers whatever the image's
/// own convention does.
pub(crate) fn float_abi_at(image: &Image, address: u64) -> FloatAbi {
    let helper = image.isa == Isa::Arm32
        && callee_name(image, address)
            .is_some_and(|(name, _)| vlk_prototypes::prototypes::runtime(name).is_some());
    if helper {
        FloatAbi::Soft
    } else {
        image.float_abi
    }
}

/// The float ABI of the function at `address`, declared variadic or not:
/// on ARM a variadic function takes and returns floats in core registers
/// too.
pub(crate) fn declared_float_abi(image: &Image, address: u64, variadic: bool) -> FloatAbi {
    if image.isa == Isa::Arm32 && variadic {
        FloatAbi::Soft
    } else {
        float_abi_at(image, address)
    }
}

/// The float ABI of an import called through its slot.
pub(crate) fn imported_float_abi(image: &Image, variadic: bool) -> FloatAbi {
    if image.isa == Isa::Arm32 && variadic {
        FloatAbi::Soft
    } else {
        image.float_abi
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use vlk_base::target::Format;

    /// `long long f(long long a) { return a % 3; }` calls `___moddi3` in a program for
    /// Windows and `__moddi3` elsewhere; a function of the program that only
    /// starts with an underscore keeps its name.
    #[test]
    fn a_helper_is_known_by_its_name_without_the_underscore_of_windows() {
        let name = |format, name: &str| {
            let mut image = Image::from_code(Isa::I386, 0x1000, vec![0xc3]);
            image.format = format;
            image.imports.insert(0x2000, name.to_owned());
            callee_name(&image, 0x2000).map(|(name, _)| name.to_owned())
        };
        assert_eq!(name(Format::Pe, "___moddi3").as_deref(), Some("__moddi3"));
        assert_eq!(name(Format::Elf, "___moddi3").as_deref(), Some("___moddi3"));
        assert_eq!(name(Format::Pe, "_own").as_deref(), Some("_own"));
    }
}
