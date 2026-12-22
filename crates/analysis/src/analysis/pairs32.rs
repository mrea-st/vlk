use crate::lift::pairs32::{self, Location, Placed, Word};
use vlk_arch::arch::arm32::D0;
use vlk_ir::ir::{BinOp, Expr, FunctionIr};
use vlk_loader::loader::dwarf::FunctionTypes;
use vlk_types::types::{Param, StackParam};

pub(super) fn type_temporaries(ir: &mut FunctionIr) {
    if vlk_arch::arch::pointer_bytes(ir.isa) != 4 {
        return;
    }
    for (variable, register) in &ir.variable_registers {
        if pairs32::TEMPORARIES.contains(register) {
            ir.value_types
                .insert(*variable, vlk_types::types::CType::U64);
        }
    }
}

pub(super) fn place_parameters(types: &FunctionTypes, ir: &mut FunctionIr) {
    if super::abi::has_aggregate(types) {
        return;
    }
    place_named_parameters(&types.params, ir);
}

/// Places the parameters of a declaration with composites as the ARM
/// standard passes them: each register word of a composite is a parameter
/// of its own, and the address of a result returned in memory comes first.
pub(super) fn place_composites(types: &FunctionTypes, ir: &mut FunctionIr) {
    let Ok((placed, hidden)) = super::abi::aapcs32_arguments(types, ir.float_abi) else {
        return;
    };
    let Some(params) = types
        .params
        .iter()
        .map(|(_, ty)| ty.clone())
        .collect::<Option<Vec<_>>>()
    else {
        return;
    };
    let pointer = hidden.then(|| {
        ir.params
            .iter()
            .find(|param| param.index == 0)
            .cloned()
            .unwrap_or_else(|| Param {
                index: 0,
                name: "result".to_owned(),
                ty: vlk_types::types::CType::U32,
            })
    });
    // A word holding one whole scalar of the composite takes its type.
    let whole = |position: usize, offset: u64, bytes: u64| {
        let ty = types.params.get(position)?.1.as_ref()?;
        super::layouts::leaves(&types.members, ty, &[])?
            .into_iter()
            .find(|leaf| leaf.offset == offset && leaf.width == bytes)
            .map(|leaf| leaf.ty)
    };
    place(&types.params, params, placed, &whole, ir);
    if let Some(pointer) = pointer {
        ir.params.insert(0, pointer);
    }
}

pub(super) fn place_inferred(
    params: Vec<vlk_types::types::CType>,
    ret: vlk_types::types::CType,
    ir: &mut FunctionIr,
) {
    place_inferred_parameters(params, ir);
    ir.ret_type = ret;
}

pub(super) fn place_inferred_parameters(params: Vec<vlk_types::types::CType>, ir: &mut FunctionIr) {
    let named: Vec<_> = params.into_iter().map(|ty| (None, Some(ty))).collect();
    let (registers, stack) = (ir.params.clone(), ir.stack_params.clone());
    place_named_parameters(&named, ir);
    // The inference tells a word from a pair, not what a word holds: a word
    // read through as a pointer stays one.
    for param in &mut ir.params {
        if param.ty == vlk_types::types::CType::U32
            && let Some(before) = registers
                .iter()
                .find(|before| before.index == param.index && before.ty.is_pointer())
        {
            param.ty = before.ty.clone();
        }
    }
    for param in &mut ir.stack_params {
        if param.ty == vlk_types::types::CType::U32
            && let Some(before) = stack.iter().find(|before| {
                before.offset == param.offset && before.size == param.size && before.ty.is_pointer()
            })
        {
            param.ty = before.ty.clone();
        }
    }
}

/// Where the named parameters of the function in `ir` that are floats are:
/// a variadic o32 function takes them in the general registers.
pub(super) fn named_float_abi(ir: &FunctionIr, variadic: bool) -> vlk_base::target::FloatAbi {
    if variadic && ir.convention == vlk_types::types::Convention::O32 {
        vlk_base::target::FloatAbi::Soft
    } else {
        ir.float_abi
    }
}

fn place_named_parameters(
    parameters: &[(Option<String>, Option<vlk_types::types::CType>)],
    ir: &mut FunctionIr,
) {
    let params: Option<Vec<_>> = parameters.iter().map(|(_, ty)| ty.clone()).collect();
    let Some(params) = params else { return };
    let abi = named_float_abi(ir, ir.variadic);
    let Some(locations) = pairs32::locations(ir.isa, ir.convention, abi, &params, ir.stack_removed)
    else {
        return;
    };
    if ir.isa == vlk_base::target::Isa::I386 && !places_what_is_read(&locations, ir) {
        return;
    }
    let placed = locations
        .into_iter()
        .map(|(location, wide)| Placed::Scalar(location, wide))
        .collect();
    place(parameters, params, placed, &|_, _, _| None, ir);
}

/// Whether the declaration has a place for each argument register the code of
/// an i386 function reads, and where its convention passes some in registers,
/// for each word of the stack: a local function may take in registers what
/// its declaration has on the stack.
fn places_what_is_read(locations: &[(Location, bool)], ir: &FunctionIr) -> bool {
    let register = |param: &Param| {
        locations.iter().any(|(location, pair)| {
            matches!(location, Location::Register(register)
                if *register == param.index
                    || *pair && ir.convention.register_after(*register) == param.index)
        })
    };
    let stack = |param: &StackParam| {
        locations.iter().any(|(location, pair)| {
            let bytes = if *pair { 8 } else { 4 };
            matches!(location, Location::Stack(offset)
                if (*offset..offset + bytes).contains(&param.offset))
        })
    };
    ir.params.iter().all(register)
        && (ir.convention.arguments().is_empty() || ir.stack_params.iter().all(stack))
}

fn place(
    parameters: &[(Option<String>, Option<vlk_types::types::CType>)],
    params: Vec<vlk_types::types::CType>,
    locations: Vec<Placed>,
    whole: &dyn Fn(usize, u64, u64) -> Option<vlk_types::types::CType>,
    ir: &mut FunctionIr,
) {
    let mut registers = Vec::new();
    let mut stack = Vec::new();
    let mut reads = Vec::new();
    let mut high_words = Vec::new();
    let mut floats = std::collections::BTreeMap::<u16, Expr>::new();
    let singles: Vec<u8> = locations
        .iter()
        .flat_map(|placed| match placed {
            Placed::Scalar(Location::Float(first), false) => vec![*first],
            Placed::Composite(pieces) => pieces
                .iter()
                .filter_map(|piece| match piece.at {
                    Word::Single(single) => Some(single),
                    _ => None,
                })
                .collect(),
            Placed::Scalar(..) => Vec::new(),
        })
        .collect();
    let mut single =
        |first: u8, name: String, ty: vlk_types::types::CType, registers: &mut Vec<Param>| {
            let slot = D0 + u16::from(first / 2);
            // A value alone in its double register is that register.
            if first.is_multiple_of(2) && !singles.contains(&(first + 1)) {
                registers.push(Param {
                    index: slot,
                    name,
                    ty,
                });
                return;
            }
            let parameter = pairs32::SINGLE_PARAMETER_BASE + u16::from(first);
            registers.push(Param {
                index: parameter,
                name,
                ty,
            });
            // Two floats share the register, the even one in its low half.
            let single = Expr::bin(
                BinOp::And,
                Expr::reg(parameter, 64),
                Expr::constant(0xffff_ffff),
            );
            let bits = if first % 2 == 1 {
                Expr::bin(BinOp::Shl, single, Expr::constant(32))
            } else {
                single
            };
            let value = match floats.remove(&slot) {
                Some(other) => Expr::bin(BinOp::Or, other, bits),
                None => bits,
            };
            floats.insert(slot, value);
        };
    for (position, (((name, _), ty), placed)) in
        parameters.iter().zip(params).zip(locations).enumerate()
    {
        let name = name.clone().unwrap_or_else(|| format!("a{position}"));
        let (location, wide) = match placed {
            Placed::Scalar(location, wide) => (location, wide),
            Placed::Composite(pieces) => {
                // The words on the stack stay where the body reads them.
                let words = pieces.iter().filter_map(|piece| {
                    let ty =
                        whole(position, piece.offset, piece.bytes).unwrap_or(if piece.bytes > 4 {
                            vlk_types::types::CType::U64
                        } else {
                            vlk_types::types::CType::U32
                        });
                    match piece.at {
                        Word::Core(index) => Some((index, ty, None)),
                        Word::Single(first) => Some((0, ty, Some(first))),
                        Word::Double(number) => Some((D0 + u16::from(number), ty, None)),
                        Word::Stack(_) => None,
                    }
                });
                for (count, (index, ty, first)) in words.enumerate() {
                    let name = if count == 0 {
                        format!("{name}_bits")
                    } else {
                        format!("{name}_bits_{}", count + 1)
                    };
                    match first {
                        Some(first) => single(first, name, ty, &mut registers),
                        None => registers.push(Param { index, name, ty }),
                    }
                }
                continue;
            }
        };
        match location {
            Location::Register(index) => {
                let parameter = if wide {
                    pairs32::PARAMETER_BASE + index
                } else {
                    index
                };
                registers.push(Param {
                    index: parameter,
                    name,
                    ty,
                });
                if wide {
                    // The first register holds the high word where memory
                    // holds a value's high bytes first.
                    let after = ir.convention.register_after(index);
                    let (low, high) = if ir.big_endian {
                        (after, index)
                    } else {
                        (index, after)
                    };
                    reads.push((
                        low,
                        Expr::bin(
                            BinOp::And,
                            Expr::reg(parameter, 64),
                            Expr::constant(0xffff_ffff),
                        ),
                    ));
                    reads.push((
                        high,
                        Expr::bin(BinOp::Shr, Expr::reg(parameter, 64), Expr::constant(32)),
                    ));
                }
            }
            Location::Split(index, offset) => {
                let parameter = pairs32::PARAMETER_BASE + index;
                registers.push(Param {
                    index: parameter,
                    name,
                    ty,
                });
                reads.push((
                    index,
                    Expr::bin(
                        BinOp::And,
                        Expr::reg(parameter, 64),
                        Expr::constant(0xffff_ffff),
                    ),
                ));
                high_words.push((
                    offset,
                    Expr::bin(BinOp::Shr, Expr::reg(parameter, 64), Expr::constant(32)),
                ));
            }
            Location::Float(first) if wide => registers.push(Param {
                index: D0 + u16::from(first / 2),
                name,
                ty,
            }),
            Location::Float(first) => single(first, name, ty, &mut registers),
            Location::Leading(index) => registers.push(Param { index, name, ty }),
            Location::Stack(offset) => stack.push(StackParam {
                offset,
                size: if wide { 8 } else { 4 },
                name,
                ty,
                position,
            }),
        }
    }
    if let Some(entry) = ir.blocks.first_mut() {
        let mut setup = Vec::new();
        for (index, value) in reads {
            ir.value_types.insert(index, vlk_types::types::CType::U32);
            setup.push(vlk_ir::ir::Stmt::Assign {
                dest: vlk_ir::ir::RegRef { index, width: 64 },
                value,
                at: None,
            });
        }
        for (index, value) in floats {
            setup.push(vlk_ir::ir::Stmt::Assign {
                dest: vlk_ir::ir::RegRef { index, width: 64 },
                value,
                at: None,
            });
        }
        setup.append(&mut entry.stmts);
        entry.stmts = setup;
    }
    // The word of the stack holding a split value's high half reads as it.
    if !high_words.is_empty() {
        let sp = vlk_arch::arch::stack_pointer(ir.isa);
        let Some(frames) = vlk_ir::ir::memory::stack_offsets(&ir.blocks, sp, &ir.landing_pads)
        else {
            return;
        };
        for (block, frames) in ir.blocks.iter_mut().zip(frames) {
            for (stmt, frame) in block.stmts.iter_mut().zip(frames) {
                let Some(frame) = frame else { continue };
                for operand in stmt.operands_mut() {
                    replace_high_words(operand, frame, sp, &high_words);
                }
            }
        }
    }
    ir.params = registers;
    ir.stack_params = stack;
    narrow_parameter_loads(ir);
    settle_narrow_slots(ir);
}

/// Where memory holds a value's high bytes first, an integer narrower than
/// its slot is at the slot's end.
pub(super) fn settle_narrow_slots(ir: &mut FunctionIr) {
    if !ir.big_endian {
        return;
    }
    for param in &mut ir.stack_params {
        let Some((bits, _)) = param.ty.integer() else {
            continue;
        };
        let bytes = u64::from(bits / 8);
        if (1..param.size).contains(&bytes) {
            param.offset += (param.size - bytes) as i64;
            param.size = bytes;
        }
    }
}

fn narrow_parameter_loads(ir: &mut FunctionIr) {
    fn walk(expr: &mut Expr, params: &[StackParam], sp: u16) {
        for child in vlk_ir::ir::visit::children_mut(expr) {
            walk(child, params, sp);
        }
        let Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
        } = expr
        else {
            return;
        };
        let Expr::Const(mask) = rhs.as_ref() else {
            return;
        };
        let Expr::Load { addr, width: 4, .. } = lhs.as_ref() else {
            return;
        };
        let Some(offset) = crate::passes::frame_slots::frame_slot(addr, 0, sp) else {
            return;
        };
        let Some(param) = params
            .iter()
            .find(|param| param.offset == offset && param.size == 4)
        else {
            return;
        };
        let Some((bits, false)) = param.ty.integer() else {
            return;
        };
        if !matches!(bits, 8 | 16) || *mask != (1u64 << bits) - 1 {
            return;
        }
        // The ABI allocates a readable word here. Only the declared value's bytes survive
        // the mask, whose expression width equals the unsigned narrow load's width.
        *expr = Expr::Load {
            addr: addr.clone(),
            width: (bits / 8) as u8,
            signed: false,
        };
    }
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let statements = ir.blocks.iter_mut().flat_map(|block| &mut block.stmts);
    for stmt in statements {
        for operand in stmt.operands_mut() {
            walk(operand, &ir.stack_params, sp);
        }
    }
}

fn replace_high_words(expr: &mut Expr, frame: i64, sp: u16, words: &[(i64, Expr)]) {
    if let Expr::Load { addr, width: 4, .. } = expr
        && let Some(offset) = crate::passes::frame_slots::frame_slot(addr, frame, sp)
        && let Some((_, value)) = words.iter().find(|(at, _)| *at == offset)
    {
        *expr = value.clone();
        return;
    }
    for child in vlk_ir::ir::visit::children_mut(expr) {
        replace_high_words(child, frame, sp, words);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use vlk_base::target::Isa;
    use vlk_ir::ir::Stmt;
    use vlk_smt::smt::Proofs;
    use vlk_types::types::CType;

    #[test]
    fn masked_parameter_loads_preserve_values_and_signed_contexts() {
        if !Proofs::available() {
            return;
        }
        let mut proofs = Proofs::default();
        for isa in [Isa::I386, Isa::Arm32] {
            for bits in [8, 16] {
                for shift in [0, 7, 15, 31] {
                    let value = Expr::bin(
                        BinOp::And,
                        Expr::Load {
                            addr: Box::new(Expr::reg(vlk_arch::arch::stack_pointer(isa), 64)),
                            width: 4,
                            signed: false,
                        },
                        Expr::Const((1 << bits) - 1),
                    );
                    let value = Expr::Bin {
                        op: BinOp::Sar,
                        lhs: Box::new(value),
                        rhs: Box::new(Expr::Const(shift)),
                    };
                    let mut ir = FunctionIr::single_block(isa, vec![Stmt::Ret { value, at: None }]);
                    ir.stack_params.push(StackParam {
                        offset: 0,
                        size: 4,
                        name: "value".into(),
                        ty: CType::int((bits / 8) as u8, false),
                        position: 0,
                    });
                    let before = ir.clone();
                    narrow_parameter_loads(&mut ir);
                    proofs.function(
                        format!("masked parameter/{isa:?}/{bits}/{shift}"),
                        &before,
                        &ir,
                    );
                }
            }
        }
        proofs.check();
    }
}
