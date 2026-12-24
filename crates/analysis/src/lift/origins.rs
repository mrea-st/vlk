//! Where the constants an instruction holds come from.

use vlk_base::target::Isa;
use vlk_ir::ir::{Expr, Origin, Stmt, StmtKind, visit};
use vlk_loader::loader::Image;

use super::flags::Flags;

/// Marks the constants in what the instruction from `at` to `next` became: those a
/// relocation puts there are addresses, and where the code lies at one address only, any
/// may be.
///
/// An x86 instruction holds an address whole. Elsewhere it takes several instructions:
/// the one that sets a register has the first part, and the others add numbers to it.
/// `AArch64` code forms an address from the program counter, wherever it lies, unless it
/// sets all four parts of the register, as ARM code sets both. Code for 64-bit MIPS and
/// PowerPC shifts the first parts of an address up.
pub(super) fn mark(
    image: &Image,
    at: u64,
    next: u64,
    stmts: &mut [Stmt],
    flags: Option<&mut Flags>,
) {
    let addresses: Vec<u64> = image
        .relocated
        .addresses
        .range(at..next)
        .map(|(_, address)| *address)
        .collect();
    let number =
        image.relocated.complete || image.isa == Isa::AArch64 && !sets_every_part(image, at);
    if addresses.is_empty() && number {
        return;
    }
    let mark = |value: u64, origin: &mut Origin| {
        if *origin != Origin::Number {
            return;
        }
        let relocated = match image.isa {
            Isa::I386 => addresses
                .iter()
                .any(|address| *address as u32 == value as u32),
            Isa::X86_64 => addresses.contains(&value),
            _ => !addresses.is_empty(),
        };
        if relocated {
            let part = match image.isa {
                Isa::Mips64 | Isa::PowerPc64 => {
                    // The last part adds 16 bits, with a sign or without.
                    let rest = addresses
                        .first()
                        .map_or(0, |address| address.wrapping_sub(value));
                    rest > 0xffff && rest.wrapping_neg() > 0x8000
                }
                Isa::Arm32 => true,
                Isa::AArch64 => sets_every_part(image, at),
                _ => false,
            };
            *origin = if part { Origin::Part } else { Origin::Address };
        } else if !image.relocated.complete {
            *origin = Origin::Unknown;
        }
    };
    if matches!(image.isa, Isa::I386 | Isa::X86_64) {
        let flags = flags.into_iter().flat_map(Flags::operands_mut);
        for value in stmts
            .iter_mut()
            .flat_map(Stmt::operands_mut)
            .chain(flags.map(|(value, _)| value))
        {
            each_constant(value, &mark);
        }
        return;
    }
    for stmt in stmts {
        if let StmtKind::Assign {
            value: Expr::Const(value, origin),
            ..
        } = &mut stmt.kind
        {
            mark(*value, origin);
        }
    }
}

/// Whether the instruction at `at` is the first of `movz` and three `movk` that set one
/// register, as code for addresses of any size does.
fn sets_every_part(image: &Image, at: u64) -> bool {
    let Some(code) = image.read_vaddr(at, 16) else {
        return false;
    };
    let mut words = code.as_chunks().0.iter().copied().map(u32::from_le_bytes);
    let first = words.next().unwrap_or(0);
    first & 0xff80_0000 == 0xd280_0000
        && words.all(|word| word & 0xff80_001f == 0xf280_0000 | first & 0x1f)
}

fn each_constant(expr: &mut Expr, mark: &impl Fn(u64, &mut Origin)) {
    if let Expr::Const(value, origin) = expr {
        mark(*value, origin);
    }
    for child in visit::children_mut(expr) {
        each_constant(child, mark);
    }
}

/// The word at `address`, which holds `value` on every run.
pub(crate) fn word(image: &Image, address: u64, value: u64) -> Expr {
    let origin = if image.relocated.addresses.contains_key(&address) {
        Origin::Address
    } else if image.relocated.complete {
        Origin::Number
    } else {
        Origin::Unknown
    };
    Expr::literal(value, origin)
}

#[cfg(test)]
mod tests;
