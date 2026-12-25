//! The `main` that the code at the entry of a program passes to the C runtime.

use vlk_base::target::{Format, Isa};
use vlk_ir::ir::{Call, Expr, StmtKind};
use vlk_loader::loader::{Image, discover};
use vlk_program::program::Program;

const RUNTIME: &str = "__libc_start_main";

/// Names `main` and adds it, with the functions reached only through it, to the
/// functions of the image.
pub fn name_main(program: &mut Program) {
    let image = program.image();
    let scan = crate::lift::scan(image.isa);
    let main = if names_runtime(image) {
        passed_main(program)
    } else {
        scan.filter(|_| image.format == Format::Elf)
            .and_then(|scan| scan.startup_main(image))
    };
    if let Some(main) = main {
        program.rename(|image| discover::add_main(image, main, scan));
    }
}

fn names_runtime(image: &Image) -> bool {
    image
        .functions
        .values()
        .filter_map(|function| function.name.as_deref())
        .chain(image.imports.values().map(String::as_str))
        .any(|name| name == RUNTIME)
}

fn passed_main(program: &Program) -> Option<u64> {
    let image = program.image();
    let entry = image.functions.get(&image.entry?)?;
    let ir = super::analyze(program, entry, None).ok()?.ir;
    ir.code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .find_map(|stmt| {
            let StmtKind::Call(Call {
                args: Some(args), ..
            }) = &stmt.kind
            else {
                return None;
            };
            let callee = crate::lift::called(image, stmt)?;
            let (name, _) = crate::conventions::runtime::callee_name(image, callee)?;
            if name != RUNTIME {
                return None;
            }
            if !matches!(image.isa, Isa::PowerPc | Isa::PowerPc64) {
                return address(image, args.first()?);
            }
            // The runtime takes a structure there, whose second word is `main`. ELFv1, where
            // that word is the address of a descriptor, is no convention known here.
            let bytes = u64::from(vlk_arch::arch::pointer_bytes(image.isa));
            word(
                image,
                address(image, args.get(5)?)?.checked_add(bytes)?,
                bytes,
            )
        })
}

/// The address `argument` is, or the image holds where it is read from.
fn address(image: &Image, argument: &Expr) -> Option<u64> {
    match argument {
        Expr::Const(address, _) => Some(*address),
        Expr::Load { addr, width, .. } => match addr.as_ref() {
            Expr::Const(slot, _) if !image.imports.contains_key(slot) => {
                word(image, *slot, u64::from(*width))
            }
            _ => None,
        },
        _ => None,
    }
}

fn word(image: &Image, address: u64, bytes: u64) -> Option<u64> {
    image
        .read_vaddr(address, bytes)
        .map(|bytes| image.value(bytes))
}

#[cfg(test)]
mod tests {
    use super::*;
    use vlk_loader::loader::{NameSource, upsert};

    #[test]
    fn the_first_argument_of_the_runtime_call_is_main() {
        for load in [
            vec![0x48, 0xc7, 0xc7, 0x40, 0, 0, 0], // mov rdi, 64
            vec![0xbf, 0x40, 0, 0, 0],             // mov edi, 64
            vec![0x48, 0x8d, 0x3d, 0x39, 0, 0, 0], // lea rdi, [rip+57]
        ] {
            for (intervening, expected) in [
                (vec![], true),
                (vec![0x48, 0x89, 0xf7], false), // mov rdi, rsi
                (vec![0x40, 0xb7, 1], false),    // mov dil, 1
                (vec![0x66, 0xbf, 1, 0], false), // mov di, 1
                (vec![0x74, 0], true),           // a branch both of whose ways go on
                (vec![0xe8, 0, 0, 0, 0], false), // another call
            ] {
                for name in [RUNTIME, "unknown"] {
                    let mut code = load.clone();
                    code.extend_from_slice(&intervening);
                    let slot = code.len() as u64 + 6;
                    code.extend_from_slice(&[0xff, 0x15, 0, 0, 0, 0]);
                    let size = code.len() as u64;
                    code.resize(65, 0xc3);
                    let mut image = Image::from_code(Isa::X86_64, 0, code);
                    image.format = Format::Elf;
                    image.entry = Some(0);
                    image.imports.insert(slot, name.to_owned());
                    upsert(&mut image.functions, 0, None, Some(size), NameSource::Entry);
                    let mut program = Program::new(image);
                    name_main(&mut program);
                    assert_eq!(
                        program.image().functions.contains_key(&64),
                        expected && name == RUNTIME,
                        "{load:x?} {intervening:x?} {name}"
                    );
                }
            }
        }
    }
}
