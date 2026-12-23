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
    if addresses.is_empty() && image.relocated.complete {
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
            *origin = Origin::Address;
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
