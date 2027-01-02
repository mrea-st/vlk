//! The functions of a program that it gives to library functions to be called back.

use std::collections::BTreeSet;
use std::collections::hash_map::Entry;

use rustc_hash::FxHashMap;
use vlk_ir::ir::{Expr, Stmt};
use vlk_loader::loader::Image;
use vlk_program::program::{Program, Summary};
use vlk_prototypes::prototypes::{self, Prototype};
use vlk_types::types::CType;

use crate::lift;

/// How each is declared: as the parameters are that it is given for, where these agree.
pub(crate) fn declared(program: &Program) -> &FxHashMap<u64, Prototype> {
    program.facts().callbacks.get_or_init(|| {
        let image = program.image();
        let takes_one = |name: &str| {
            prototypes::for_image(name, image)
                .is_some_and(|prototype| prototype.params.iter().any(|ty| callback(ty).is_some()))
        };
        let stubs = image.functions.iter().filter_map(|(addr, function)| {
            let name = function.name.as_deref()?;
            (function.is_import_stub() && takes_one(name)).then_some(*addr)
        });
        let slots = image.imports.iter();
        let slots = slots.filter_map(|(slot, name)| takes_one(name).then_some(*slot));
        let callers: BTreeSet<u64> = stubs
            .chain(slots)
            .flat_map(|addr| lift::transfers::callers(program, addr).to_vec())
            .collect();
        let mut found = FxHashMap::<u64, Option<Prototype>>::default();
        for (addr, ty) in callers.iter().flat_map(|caller| given(program, *caller)) {
            match found.entry(addr) {
                Entry::Vacant(entry) => {
                    entry.insert(Some(ty));
                }
                Entry::Occupied(mut entry) if entry.get().as_ref() != Some(&ty) => {
                    entry.insert(None);
                }
                Entry::Occupied(_) => {}
            }
        }
        let found = found.into_iter();
        found.filter_map(|(addr, ty)| Some((addr, ty?))).collect()
    })
}

/// The functions that the one at `caller` gives to library functions, as these declare them.
fn given(program: &Program, caller: u64) -> Vec<(u64, Prototype)> {
    let image = program.image();
    let Some((size, targets)) = super::summary::lifted_as(image, caller) else {
        return Vec::new();
    };
    let unknown = |_| Summary::default();
    let Ok(blocks) = lift::lift_unpaired(program, caller, size, &targets, &unknown) else {
        return Vec::new();
    };
    let passed = lift::passed_constants(image, &blocks, &targets, |stmt| callbacks(image, stmt));
    passed
        .into_iter()
        .map(|(value, ty)| (image.code_address(value), ty))
        // The C standard declares `main` in more than one way.
        .filter(|(addr, _)| {
            image.functions.get(addr).is_some_and(|function| {
                !function.is_import_stub() && function.name.as_deref() != Some("main")
            })
        })
        .collect()
}

/// The arguments of the library function that `stmt` calls which it calls back, each with how
/// it declares that.
fn callbacks(image: &Image, stmt: &Stmt) -> Vec<(Expr, Prototype)> {
    let passed = || {
        let prototype = prototypes::called(image, stmt).filter(|found| !found.variadic)?;
        prototype.params.iter().find_map(callback)?;
        let call = stmt.call()?;
        let abi = image.abi(call.convention);
        let layouts = super::typing::parameter_layouts(&prototype.params, image.isa, abi)?;
        let placed = abi.place(&layouts, None, None).ok()?;
        let arguments = prototype.params.iter().zip(placed.arguments);
        Some(arguments.filter_map(move |(ty, value)| {
            let callback = callback(ty)?;
            let value = lift::passed_value(image.isa, call.kind, abi, &value)?;
            Some((value, callback))
        }))
    };
    passed().into_iter().flatten().collect()
}

/// The function that a parameter of type `ty` points to.
fn callback(ty: &CType) -> Option<Prototype> {
    let CType::Pointer(target) = ty else {
        return None;
    };
    let CType::Function {
        params,
        ret,
        variadic: false,
        ..
    } = &**target
    else {
        return None;
    };
    Some(Prototype {
        params: params.clone(),
        parameter_names: Vec::new(),
        ret: (**ret).clone(),
        variadic: false,
        format: None,
        scans: false,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use vlk_base::target::Isa;
    use vlk_loader::loader::NameSource;

    /// The declaration of the function at 0x1020, which `code` at 0x1000 gives to `import`,
    /// called through 0x2000 or the stub at 0x1040.
    fn declared_by(isa: Isa, code: &[u8], import: &str, name: Option<&str>) -> Option<Prototype> {
        let mut code = code.to_vec();
        code.resize(0x44, 0);
        let mut image = Image::from_code(isa, 0x1000, code);
        image.imports.insert(0x2000, import.to_owned());
        for (addr, size, name) in [(0x1000, 0x20, None), (0x1020, 4, name)] {
            let name = name.map(str::to_owned);
            let functions = &mut image.functions;
            vlk_loader::loader::upsert(functions, addr, name, Some(size), NameSource::Symtab);
        }
        let (functions, name) = (&mut image.functions, Some(import.to_owned()));
        vlk_loader::loader::upsert(functions, 0x1040, name, Some(4), NameSource::Plt);
        declared(&Program::new(image)).get(&0x1020).cloned()
    }

    /// lea rsi, [rip + 0x19]; mov edi, 2; call [rip + 0xfee]; ret
    const X86_64: &[u8] = b"\x48\x8d\x35\x19\0\0\0\xbf\x02\0\0\0\xff\x15\xee\x0f\0\0\xc3";

    #[test]
    fn a_function_given_to_be_called_back_is_declared_as_the_parameter_is() {
        // push 0x1020; push 2; call [0x2000]; add esp, 8; ret
        let i386 = b"\x68\x20\x10\0\0\x6a\x02\xff\x15\0\x20\0\0\x83\xc4\x08\xc3";
        // adrp x1, 0x1000; add x1, x1, #0x20; mov w0, #2; bl 0x1040; ret
        let words = [
            0x9000_0001u32,
            0x9100_8021,
            0x5280_0040,
            0x9400_000d,
            0xd65f_03c0,
        ];
        let aarch64: Vec<u8> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
        for (isa, code) in [
            (Isa::X86_64, X86_64),
            (Isa::I386, i386),
            (Isa::AArch64, &aarch64),
        ] {
            let found = declared_by(isa, code, "signal", None)
                .unwrap_or_else(|| panic!("no handler on {isa:?}"));
            assert_eq!((found.params.len(), found.ret), (1, CType::Void), "{isa:?}");
        }
    }

    #[test]
    fn main_and_what_is_no_callback_are_not_declared() {
        assert_eq!(
            declared_by(Isa::X86_64, X86_64, "signal", Some("main")),
            None
        );
        assert_eq!(declared_by(Isa::X86_64, X86_64, "kill", None), None);
    }
}
