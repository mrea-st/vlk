//! Most ABIs other than x86's and the standard `AArch64` one have the caller
//! extend an integer argument narrower than its register, and many the
//! callee its result, as the declared type says
//! ([`vlk_types::types::Convention::argument_extension`] and
//! [`vlk_types::types::Convention::result_extension`]).
//! Where the debug information or a library prototype declares such a type,
//! the function enters with the register extended, and a call to a function
//! declared to return one leaves its result extended: the interpreter and
//! the whole-function check start from these facts, and so does the range
//! analysis.
//!
//! A caller extends an argument it passes on the stack to the whole slot in
//! the same way, and [`narrow_stack_reads`] has the code read the declared
//! type's bytes of it.
//!
//! C extends a value as its type says. RISC-V and MIPS n64 sign-extend an
//! unsigned word too, and no C that reads the variable shows that: there the
//! register is given the sign extension of its low half where the function
//! begins and where the call returns, so that what is read past the word is
//! in the code itself.
//!
//! A type inferred from what the code does with a value gives nothing: it
//! describes the value, and no caller extended a register because of it.

use std::collections::BTreeMap;
use vlk_arch::arch::RegisterIndex;

use rustc_hash::FxHashMap;
use vlk_ir::ir::frame::{Address, Frame, State, Value};
use vlk_ir::ir::{BinOp, Call, Expr, FunctionIr, RegRef, ResultExtensions, Stmt, StmtKind};
use vlk_loader::loader::Image;
use vlk_types::types::{CType, CallKind, Convention, Extension};

/// Gives `ir` what the ABI says of the bits above the narrow integers it is
/// passed and its calls return.
pub(super) fn apply(image: &Image, ir: &mut FunctionIr) {
    let (unlike, entry): (BTreeMap<_, _>, BTreeMap<_, _>) = entry(image, ir)
        .into_iter()
        .partition(|(_, extended)| !extended.as_declared);
    ir.declaration.entry_extensions = entry
        .into_iter()
        .map(|(register, extended)| (register, extended.extension))
        .collect();
    let (results, unlike_results) = results(image, ir);
    ir.calls.result_extensions = results;
    for block in &mut ir.code.blocks {
        let extended = |stmt: &Stmt| {
            let extension = unlike_results.of(stmt)?;
            // The caller gets what the callee of a tail call leaves.
            if stmt.call()?.kind == CallKind::Tail {
                return None;
            }
            let dest = stmt.primary_call_output()?.dest;
            let mut stated = (dest.width == 64).then(|| extend(dest.index, extension))?;
            stated.at = stmt.at;
            Some(stated)
        };
        if block.stmts.iter().all(|stmt| extended(stmt).is_none()) {
            continue;
        }
        block.stmts = std::mem::take(&mut block.stmts)
            .into_iter()
            .flat_map(|stmt| {
                let stated = extended(&stmt);
                std::iter::once(stmt).chain(stated)
            })
            .collect();
    }
    if !unlike.is_empty() {
        let stated = unlike
            .into_iter()
            .map(|(register, extended)| extend(register, extended.extension));
        drop(ir.entry_statements().splice(0..0, stated));
    }
}

/// Gives `register` the sign extension of its low bits.
fn extend(register: RegisterIndex, extension: Extension) -> Stmt {
    let value = Expr::SignExtend {
        value: Box::new(Expr::reg(register, extension.bits)),
        width: extension.bits / 8,
    };
    let dest = RegRef {
        index: register,
        width: 64,
    };
    Stmt::assign(dest, value)
}

#[derive(Clone, Copy)]
struct Extended {
    extension: Extension,
    /// Whether C extends a value of the declared type so.
    as_declared: bool,
}

impl Extended {
    fn of(extension: Extension, ty: &CType) -> Self {
        let unsigned_word =
            extension.bits == 32 && matches!(ty.integer(), Some((_, signed)) if !signed);
        Self {
            extension,
            as_declared: !(unsigned_word && extension.signed),
        }
    }

    fn choose<'a>(
        self,
        as_declared: &'a mut ResultExtensions,
        unlike: &'a mut ResultExtensions,
    ) -> &'a mut ResultExtensions {
        if self.as_declared {
            as_declared
        } else {
            unlike
        }
    }
}

/// The argument registers the debug information's declaration of the
/// function in `ir` gives integer types it takes extended.
fn entry(image: &Image, ir: &FunctionIr) -> BTreeMap<RegisterIndex, Extended> {
    if taken(ir.declaration.convention, &SHORT).is_none() {
        return BTreeMap::new();
    }
    let Some(types) = vlk_loader::loader::dwarf::function_types(image, ir.addr) else {
        return BTreeMap::new();
    };
    super::typing::declared_parameters(&types, ir)
        .into_iter()
        .filter(|(_, param)| ir.declaration.convention.arguments().contains(&param.index))
        .filter_map(|(_, param)| {
            let extension = taken(ir.declaration.convention, &param.ty)?;
            Some((param.index, Extended::of(extension, &param.ty)))
        })
        .collect()
}

/// How a function of `convention` takes an argument declared to be of type `ty`.
///
/// The x86-64 System V ABI does not say what is above a narrow argument in the low 32 bits
/// of its register. The printed C declares the parameter with its type, which says it of
/// the value, and compilers rely on callers to extend it.
fn taken(convention: Convention, ty: &CType) -> Option<Extension> {
    match convention {
        Convention::SysV => convention.slot_extension(ty, 32),
        _ => convention.argument_extension(ty),
    }
}

/// Has each read of more of a stack argument's slot than its declared
/// integer type read that many bytes and extend them, as the caller did or
/// as any code may take the slot to be where the ABI does not say. An
/// argument whose slot the function writes, or whose address it hands out,
/// is left as it is.
pub(super) fn narrow_stack_reads(image: &Image, ir: &mut FunctionIr) {
    let Some(types) = vlk_loader::loader::dwarf::function_types(image, ir.addr) else {
        return;
    };
    let slots: Vec<Slot> = super::typing::declared_stack_slots(&types, ir)
        .into_iter()
        .filter_map(|(offset, size, ty)| {
            let width = u8::try_from(size.checked_mul(8)?).ok()?;
            let extension = ir.declaration.convention.slot_extension(&ty, width)?;
            Some(Slot {
                offset,
                size: size as u8,
                extension,
            })
        })
        .collect();
    if slots.is_empty() {
        return;
    }
    let frame = Frame::of(ir);
    let mut kept = vec![true; slots.len()];
    frame.visit(&ir.code.blocks, |state, _, stmt| {
        // The slots it writes, and those it hands an address of to other code.
        let mut reached: Vec<(Value, u8)> = Vec::new();
        match &stmt.kind {
            StmtKind::Store {
                addr, width, value, ..
            } => reached.extend([(state.value(addr), *width), (state.value(value), 1)]),
            StmtKind::Assign { .. } => {}
            _ => reached.extend(
                stmt.operands()
                    .into_iter()
                    .map(|operand| (state.value(operand), 1)),
            ),
        }
        for (value, bytes) in reached {
            for (slot, kept) in slots.iter().zip(&mut kept) {
                *kept &= match value.in_frame() {
                    Some(address) => address.apart(bytes, Address::stack(slot.offset), slot.size),
                    None => !value.may_point(),
                };
            }
        }
    });
    let slots: Vec<Slot> = slots
        .into_iter()
        .zip(kept)
        .filter_map(|(slot, kept)| kept.then_some(slot))
        .collect();
    let big_endian = ir.big_endian;
    frame.edit(&mut ir.code.blocks, |state, stmt| {
        for operand in stmt.operands_mut() {
            narrow_reads(operand, state, &slots, big_endian);
        }
    });
}

/// An argument's place on the stack, from the stack pointer on entry, and
/// what its caller did to fill it.
struct Slot {
    offset: i64,
    size: u8,
    extension: Extension,
}

fn narrow_reads(expr: &mut Expr, state: &State, slots: &[Slot], big_endian: bool) {
    for child in vlk_ir::ir::visit::children_mut(expr) {
        narrow_reads(child, state, slots, big_endian);
    }
    let Expr::Load {
        addr,
        width,
        signed,
    } = expr
    else {
        return;
    };
    let Some(at) = state.stack(addr) else {
        return;
    };
    let read = i64::from(*width);
    // The low end of the slot, where the value is.
    let low = |slot: &&Slot| {
        let size = i64::from(slot.size);
        let start = if big_endian {
            slot.offset + size - read
        } else {
            slot.offset
        };
        at == start && read <= size
    };
    let Some(slot) = slots.iter().find(low) else {
        return;
    };
    let extension = slot.extension;
    let bits = u8::saturating_mul(*width, 8);
    if bits <= extension.bits || bits > extension.width {
        return;
    }
    let skipped = if big_endian {
        u64::from(*width - extension.bits / 8)
    } else {
        0
    };
    let addr = if skipped == 0 {
        addr.as_ref().clone()
    } else {
        Expr::bin(BinOp::Add, addr.as_ref().clone(), Expr::number(skipped))
    };
    let value = Expr::Load {
        addr: Box::new(addr),
        width: extension.bits / 8,
        signed: extension.signed,
    };
    // The bits above the read ones are zero unless it extends their sign.
    *expr = if extension.signed && !*signed && bits < 64 {
        Expr::bin(
            BinOp::And,
            value,
            Expr::number(vlk_ir::ir::semantics::mask(u32::from(bits))),
        )
    } else {
        value
    };
}

/// The calls in `ir` whose callees are declared to return integers the
/// call's convention extends: a function called directly, by its debug
/// information or else a library prototype; a library function called
/// through the slot that holds its address, by its prototype; and a
/// function called through a parameter the debug information declares a
/// pointer to a function, by that declaration. Those C does not extend as
/// the convention does come second.
fn results(image: &Image, ir: &FunctionIr) -> (ResultExtensions, ResultExtensions) {
    let mut found = ResultExtensions::default();
    let mut unlike = ResultExtensions::default();
    let mut seen = rustc_hash::FxHashSet::default();
    let mut through_registers = Vec::new();
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        let Stmt {
            at,
            kind:
                StmtKind::Call(Call {
                    target,
                    through,
                    convention,
                    ..
                }),
        } = stmt
        else {
            continue;
        };
        if convention.result_extension(&SHORT).is_none() {
            continue;
        }
        match (target, through, at) {
            (Some(target), None, _) if seen.insert(*target) => {
                let declared = match vlk_loader::loader::dwarf::function_types(image, *target) {
                    Some(types) => types.ret.clone(),
                    None => vlk_prototypes::prototypes::called(image, stmt)
                        .map(|prototype| prototype.ret.clone()),
                };
                if let Some(ret) = declared
                    && let Some(extension) = convention.result_extension(&ret)
                {
                    let extended = Extended::of(extension, &ret);
                    let found = extended.choose(&mut found, &mut unlike);
                    found.callees.insert(*target, extension);
                }
            }
            (None, Some(through), Some(at)) => {
                if let Some(prototype) = vlk_prototypes::prototypes::called(image, stmt) {
                    if let Some(extension) = convention.result_extension(&prototype.ret) {
                        let extended = Extended::of(extension, &prototype.ret);
                        let found = extended.choose(&mut found, &mut unlike);
                        found.sites.insert(*at, extension);
                    }
                } else if matches!(through, Expr::Reg { .. }) {
                    through_registers.push(*at);
                }
            }
            _ => {}
        }
    }
    if !through_registers.is_empty() {
        for (at, extended) in through_parameters(image, ir, &through_registers) {
            let found = extended.choose(&mut found, &mut unlike);
            found.sites.insert(at, extended.extension);
        }
    }
    (found, unlike)
}

/// The calls of `ir` at `sites` made through a parameter, unchanged since
/// the function was entered, that the debug information declares a pointer
/// to a function returning an integer the call's convention extends.
fn through_parameters(image: &Image, ir: &FunctionIr, sites: &[u64]) -> BTreeMap<u64, Extended> {
    let Some(types) = vlk_loader::loader::dwarf::function_types(image, ir.addr) else {
        return BTreeMap::new();
    };
    let pointers: FxHashMap<RegisterIndex, vlk_types::types::CType> =
        super::typing::declared_parameters(&types, ir)
            .into_iter()
            .filter_map(|(position, param)| {
                let result = types.param_function_results.get(position)?.clone()?;
                Some((param.index, result))
            })
            .collect();
    if pointers.is_empty() {
        return BTreeMap::new();
    }
    let Some(ssa) = crate::ssa::build(ir) else {
        return BTreeMap::new();
    };
    let entered: FxHashMap<RegisterIndex, &vlk_types::types::CType> = pointers
        .iter()
        .filter_map(|(register, result)| Some((*ssa.entry.get(register)?, result)))
        .collect();
    let copies: FxHashMap<RegisterIndex, RegisterIndex> = ssa
        .ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter_map(|stmt| match &stmt.kind {
            StmtKind::Assign {
                dest,
                value: Expr::Reg { index, width },
                ..
            } if dest.width >= *width && *width >= vlk_arch::arch::pointer_bits(ir.isa) => {
                Some((dest.index, *index))
            }
            _ => None,
        })
        .collect();
    let mut found = BTreeMap::new();
    for stmt in ssa.ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        let Stmt {
            at: Some(at),
            kind:
                StmtKind::Call(Call {
                    through: Some(Expr::Reg { index, width }),
                    convention,
                    ..
                }),
        } = stmt
        else {
            continue;
        };
        if !sites.contains(at) || *width < vlk_arch::arch::pointer_bits(ir.isa) {
            continue;
        }
        let mut value = *index;
        for _ in 0..copies.len() {
            match copies.get(&value) {
                Some(copied) => value = *copied,
                None => break,
            }
        }
        if let Some(result) = entered.get(&value)
            && let Some(extension) = convention.result_extension(result)
        {
            found.insert(*at, Extended::of(extension, result));
        }
    }
    found
}

/// A type each convention that extends any narrow integer extends.
const SHORT: CType = CType::Int {
    bytes: 2,
    signed: true,
};

#[cfg(test)]
mod tests;
