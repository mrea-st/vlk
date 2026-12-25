use rustc_hash::FxHashSet;

use crate::analysis::word_calls;
use crate::analysis::word_calls::Declared;
use crate::conventions::words::{Location, Placed, Word};
use vlk_arch::arch::arm32::D0;
use vlk_ir::ir::cfg::Cfg;
use vlk_ir::ir::frame::{Address, Frame, Rules, State, Value};
use vlk_ir::ir::{BinOp, Expr, FunctionIr, RegRef, Stmt, StmtKind};
use vlk_loader::loader::dwarf::FunctionTypes;
use vlk_types::types::{CType, Param, StackParam};

pub(super) fn type_temporaries(ir: &mut FunctionIr) {
    if vlk_arch::arch::pointer_bytes(ir.isa) != 4 {
        return;
    }
    for (variable, register) in &ir.code.variable_registers {
        if word_calls::TEMPORARIES.contains(register) {
            ir.types.value_types.insert(*variable, CType::U64);
        }
    }
}

pub(super) fn place_parameters(types: &FunctionTypes, ir: &mut FunctionIr) {
    if crate::conventions::declared::has_aggregate(types) {
        return;
    }
    place_named_parameters(&types.params, ir);
}

/// Places the parameters of a declaration with composites as a convention of
/// 32-bit words passes them: each register word of a composite is a parameter
/// of its own, and the address of a result returned in memory comes first.
pub(super) fn place_composites(declared: &Declared, ir: &mut FunctionIr) {
    let types = &*declared.types;
    let Some((placed, address)) = crate::conventions::declared::word_arguments(types, ir.float_abi)
    else {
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
    let pointer = address.map(|register| {
        ir.declaration
            .params
            .iter()
            .find(|param| param.index == register)
            .cloned()
            .unwrap_or_else(|| Param {
                index: register,
                name: "result".to_owned(),
                ty: CType::U32,
            })
    });
    // A word holding one whole scalar of the composite takes its type, except where the
    // scalar is in the high end of the word.
    let high = ir.big_endian;
    let whole = |position: usize, offset: u64, bytes: u64| {
        let ty = types.params.get(position)?.1.as_ref()?;
        crate::types::layouts::leaves(&declared.unit.members, ty, &[])?
            .take_while(|leaf| leaf.offset <= offset)
            .find(|leaf| leaf.offset == offset && leaf.width == bytes && !(high && bytes < 4))
            .map(|leaf| leaf.ty)
    };
    place(&types.params, params, placed, &whole, ir);
    if let Some(pointer) = pointer {
        ir.declaration.params.insert(0, pointer);
    }
}

pub(super) fn place_inferred(params: Vec<CType>, ret: CType, ir: &mut FunctionIr) {
    place_inferred_parameters(params, ir);
    ir.declaration.ret_type = ret;
}

pub(super) fn place_inferred_parameters(params: Vec<CType>, ir: &mut FunctionIr) {
    let named: Vec<_> = params.into_iter().map(|ty| (None, Some(ty))).collect();
    let (registers, stack) = (
        ir.declaration.params.clone(),
        ir.declaration.stack_params.clone(),
    );
    place_named_parameters(&named, ir);
    // The inference tells a word from a pair, not what a word holds: a word
    // read through as a pointer stays one, and a signed word stays signed.
    let told = |ty: &CType| ty.is_pointer() || *ty == CType::I32;
    for param in &mut ir.declaration.params {
        if param.ty == CType::U32
            && let Some(before) = registers
                .iter()
                .find(|before| before.index == param.index && told(&before.ty))
        {
            param.ty = before.ty.clone();
        }
    }
    for param in &mut ir.declaration.stack_params {
        if param.ty == CType::U32
            && let Some(before) = stack.iter().find(|before| {
                before.offset == param.offset && before.size == param.size && told(&before.ty)
            })
        {
            param.ty = before.ty.clone();
        }
    }
}

/// Where the named parameters of the function in `ir` that are floats are:
/// a variadic o32 function takes them in the general registers.
pub(super) fn named_float_abi(ir: &FunctionIr, variadic: bool) -> vlk_base::target::FloatAbi {
    if variadic && ir.declaration.convention == vlk_types::types::Convention::O32 {
        vlk_base::target::FloatAbi::Soft
    } else {
        ir.float_abi
    }
}

fn place_named_parameters(parameters: &[(Option<String>, Option<CType>)], ir: &mut FunctionIr) {
    let params: Option<Vec<_>> = parameters.iter().map(|(_, ty)| ty.clone()).collect();
    let Some(params) = params else { return };
    let abi = named_float_abi(ir, ir.declaration.variadic);
    let Some(locations) = crate::conventions::words::locations(
        ir.isa,
        ir.declaration.convention,
        abi,
        &params,
        ir.declaration.stack_removed,
    ) else {
        return;
    };
    if ir.isa == vlk_base::target::Isa::I386 && !places_what_is_read(&locations, ir) {
        return;
    }
    let placed = locations
        .into_iter()
        .map(|(location, wide)| Placed::Scalar(location, wide))
        .collect();
    let outside = ir.declaration.convention.outside_arguments();
    let mut others = ir.declaration.params.clone();
    others.retain(|param| outside.contains(&param.index));
    place(parameters, params, placed, &|_, _, _| None, ir);
    for mut param in others {
        param.name = format!(
            "a{}",
            ir.declaration.params.len() + ir.declaration.stack_params.len()
        );
        ir.declaration.params.push(param);
    }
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
                    || *pair && ir.declaration.convention.register_after(*register) == param.index)
        })
    };
    let stack = |param: &StackParam| {
        locations.iter().any(|(location, pair)| {
            let bytes = if *pair { 8 } else { 4 };
            matches!(location, Location::Stack(offset)
                if (*offset..offset + bytes).contains(&param.offset))
        })
    };
    ir.declaration.params.iter().all(register)
        && (ir.declaration.convention.arguments().is_empty()
            || ir.declaration.stack_params.iter().all(stack))
}

fn place(
    parameters: &[(Option<String>, Option<CType>)],
    params: Vec<CType>,
    locations: Vec<Placed>,
    whole: &dyn Fn(usize, u64, u64) -> Option<CType>,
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
            Placed::Scalar(..) | Placed::Address(_) => Vec::new(),
        })
        .collect();
    let mut single = |first: u8, name: String, ty: CType, registers: &mut Vec<Param>| {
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
        let parameter = vlk_ir::ir::SINGLE_PARAMETER_BASE + u16::from(first);
        registers.push(Param {
            index: parameter,
            name,
            ty,
        });
        // Two floats share the register, the even one in its low half.
        let single = Expr::bin(
            BinOp::And,
            Expr::reg(parameter, 64),
            Expr::number(0xffff_ffff),
        );
        let bits = if first % 2 == 1 {
            Expr::bin(BinOp::Shl, single, Expr::number(32))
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
        let (location, wide, ty) = match placed {
            Placed::Scalar(location, wide) => (location, wide, ty),
            Placed::Address(location) => (location, false, CType::pointer_to(ty)),
            Placed::Composite(pieces) => {
                // The words on the stack stay where the body reads them.
                let words = pieces.iter().filter_map(|piece| {
                    let ty =
                        whole(position, piece.offset, piece.bytes).unwrap_or(if piece.bytes > 4 {
                            CType::U64
                        } else {
                            CType::U32
                        });
                    match piece.at {
                        Word::Core(index) | Word::Whole(index) => Some((index, ty, None)),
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
                    vlk_ir::ir::PARAMETER_BASE + index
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
                    let after = ir.declaration.convention.register_after(index);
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
                            Expr::number(0xffff_ffff),
                        ),
                    ));
                    reads.push((
                        high,
                        Expr::bin(BinOp::Shr, Expr::reg(parameter, 64), Expr::number(32)),
                    ));
                }
            }
            Location::Split(index, offset) => {
                let parameter = vlk_ir::ir::PARAMETER_BASE + index;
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
                        Expr::number(0xffff_ffff),
                    ),
                ));
                high_words.push((offset, parameter));
            }
            Location::Float(first) if wide => registers.push(Param {
                index: D0 + u16::from(first / 2),
                name,
                ty,
            }),
            Location::Float(first) => single(first, name, ty, &mut registers),
            Location::Whole(index) => registers.push(Param { index, name, ty }),
            Location::Stack(offset) => stack.push(StackParam {
                offset,
                size: if wide { 8 } else { 4 },
                name,
                ty,
                position,
            }),
        }
    }
    for (offset, parameter) in high_words {
        place_high_word(ir, offset, parameter);
    }
    let setup: Vec<_> = reads
        .into_iter()
        .inspect(|(index, _)| {
            ir.types.value_types.insert(*index, CType::U32);
        })
        .chain(floats)
        .map(|(index, value)| Stmt::assign(RegRef { index, width: 64 }, value))
        .collect();
    if !setup.is_empty() {
        ir.entry_statements().splice(0..0, setup);
    }
    ir.declaration.params = registers;
    ir.declaration.stack_params = stack;
    narrow_parameter_loads(ir);
    settle_narrow_slots(ir);
}

/// Where memory holds a value's high bytes first, an integer narrower than
/// its slot is at the slot's end.
pub(super) fn settle_narrow_slots(ir: &mut FunctionIr) {
    if !ir.big_endian {
        return;
    }
    for param in &mut ir.declaration.stack_params {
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
    fn walk(expr: &mut Expr, params: &[StackParam], sp: u16, big_endian: bool) {
        for child in vlk_ir::ir::visit::children_mut(expr) {
            walk(child, params, sp, big_endian);
        }
        let Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } = expr
        else {
            return;
        };
        let Expr::Const(mask, _) = rhs.as_ref() else {
            return;
        };
        let Expr::Load { addr, width: 4, .. } = lhs.as_ref() else {
            return;
        };
        let Some(offset) = vlk_ir::ir::frame::frame_slot(addr, 0, sp) else {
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
        if !matches!(bits, 8 | 16) || *mask != vlk_ir::ir::semantics::mask(bits) {
            return;
        }
        // The ABI allocates a readable word here. Only the declared value's bytes survive
        // the mask, whose expression width equals the unsigned narrow load's width.
        let width = (bits / 8) as u8;
        let addr = if big_endian {
            let skipped = Expr::number(u64::from(4 - width));
            Expr::bin(BinOp::Add, addr.as_ref().clone(), skipped)
        } else {
            addr.as_ref().clone()
        };
        *expr = Expr::Load {
            addr: Box::new(addr),
            width,
            signed: false,
        };
    }
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let statements = ir.code.blocks.iter_mut().flat_map(|block| &mut block.stmts);
    for stmt in statements {
        for operand in stmt.operands_mut() {
            walk(operand, &ir.declaration.stack_params, sp, ir.big_endian);
        }
    }
}

/// Makes the word at `offset` of the stack on entry the high half of
/// `parameter`: a variable of its own, or where something else than whole loads
/// and stores of it may reach the word, what the entry stores there.
fn place_high_word(ir: &mut FunctionIr, offset: i64, parameter: u16) {
    let high = Expr::bin(BinOp::Shr, Expr::reg(parameter, 64), Expr::number(32));
    let variable = ir.unused_variable();
    let frame = Frame::following(&ir.code.blocks, &Cfg::of(ir), Rules::of(ir), variable);
    let (Some(variable), Some(stored)) = (variable, whole_accesses(ir, &frame, offset)) else {
        let sp = vlk_arch::arch::stack_pointer(ir.isa);
        let place = Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset as u64));
        ir.entry_statements().insert(0, Stmt::store(place, high, 4));
        return;
    };
    let word = if stored {
        Expr::reg(variable, 32)
    } else {
        high.clone()
    };
    let assign = |value| {
        let dest = RegRef {
            index: variable,
            width: 64,
        };
        Stmt::assign(dest, value)
    };
    frame.edit(&mut ir.code.blocks, |state, stmt| {
        for operand in stmt.operands_mut() {
            replace_word(operand, state, offset, &word);
        }
        if let StmtKind::Store { addr, value, .. } = &stmt.kind
            && state.stack(addr) == Some(offset)
        {
            let value = Expr::bin(BinOp::And, value.clone(), Expr::number(0xffff_ffff));
            *stmt = assign(value).with_origin(stmt.at);
        }
    });
    if stored {
        ir.types
            .value_types
            .insert(variable, vlk_types::types::CType::U32);
        ir.entry_statements().insert(0, assign(high));
    }
}

/// Whether the function stores to the word at `offset` of the stack on entry,
/// none where it reaches the word otherwise than by loads and stores of the
/// whole word: by a part of it, or through an address in the caller's frame it
/// hands on or moves by an amount not known.
fn whole_accesses(ir: &FunctionIr, frame: &Frame, offset: i64) -> Option<bool> {
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let callers = |value: Value| value.stack().is_some_and(|at| at >= 0);
    let mut based = FxHashSet::default();
    frame.visit(&ir.code.blocks, |state, _, stmt| {
        if let StmtKind::Assign { dest, value, .. } = &stmt.kind
            && callers(state.value(value))
        {
            based.insert(dest.index);
        }
    });
    let (mut whole, mut stored) = (true, false);
    frame.visit(&ir.code.blocks, |state, _, stmt| {
        let mut accesses = vlk_ir::ir::visit::statement_loads(stmt);
        match &stmt.kind {
            StmtKind::Store {
                addr, value, width, ..
            } => {
                accesses.push((addr, *width));
                stored |= state.stack(addr) == Some(offset);
                whole &= !callers(state.value(value));
            }
            StmtKind::Call(_) => {
                whole &= !stmt
                    .operands()
                    .into_iter()
                    .any(|operand| callers(state.value(operand)))
                    && !stmt
                        .unnamed_call_reads()
                        .into_iter()
                        .any(|register| register != sp && callers(state.register(register)));
            }
            _ => {}
        }
        whole &= accesses.into_iter().all(|(addr, bytes)| {
            let address = state.value(addr);
            match address.in_frame() {
                Some(at) => {
                    at == Address::stack(offset) && bytes == 4
                        || at.apart(bytes, Address::stack(offset), 4)
                }
                None if address.may_point() => !any_part(addr, &|part| {
                    callers(state.value(part))
                        || matches!(part, Expr::Reg { index, .. } if based.contains(index))
                }),
                None => true,
            }
        });
    });
    whole.then_some(stored)
}

fn any_part(expr: &Expr, holds: &impl Fn(&Expr) -> bool) -> bool {
    holds(expr)
        || vlk_ir::ir::visit::children(expr)
            .into_iter()
            .any(|part| any_part(part, holds))
}

fn replace_word(expr: &mut Expr, state: &State, offset: i64, word: &Expr) {
    if let Expr::Load { addr, width: 4, .. } = expr
        && state.stack(addr) == Some(offset)
    {
        *expr = word.clone();
        return;
    }
    for child in vlk_ir::ir::visit::children_mut(expr) {
        replace_word(child, state, offset, word);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use vlk_base::target::Isa;
    use vlk_smt::smt::Proofs;

    #[test]
    fn a_loop_from_the_entry_splits_its_wide_parameter_once() {
        let convention = vlk_types::types::Convention::O32;
        let [low, high] = [0, 1].map(|at| convention.arguments()[at]);
        let assign = |index, value| Stmt::assign(RegRef { index, width: 64 }, value);
        let tripled = Expr::bin(BinOp::Mul, Expr::reg(low, 64), Expr::number(3));
        let mut ir = FunctionIr::single_block(
            Isa::Mips32,
            vec![
                assign(low, tripled),
                Stmt::brif(
                    vlk_ir::ir::Cond::Ne,
                    Expr::bin(BinOp::And, Expr::reg(low, 64), Expr::number(8)),
                    Expr::number(0),
                    0,
                ),
            ],
        );
        ir.code.blocks.push(vlk_ir::ir::Block {
            start: 8,
            stmts: vec![Stmt::ret(Expr::bin(
                BinOp::Add,
                Expr::reg(low, 64),
                Expr::reg(high, 64),
            ))],
        });
        ir.declaration.convention = convention;
        place_inferred_parameters(vec![CType::U64], &mut ir);
        let setup = vlk_eval::eval::Setup {
            registers: &[(vlk_ir::ir::PARAMETER_BASE + low, 100 << 32 | 3)],
            ..Default::default()
        };
        // 3, 9 with the bit set, 27 with it set, 81 without.
        let outcome = vlk_eval::eval::run(&ir, &setup);
        assert!(
            matches!(outcome, vlk_eval::eval::Outcome::Return { value: 181, .. }),
            "{outcome:?}"
        );
    }

    #[test]
    fn a_signed_word_beside_a_pair_stays_signed() {
        let convention = vlk_types::types::Convention::O32;
        let [first, _, low, high] = [0, 1, 2, 3].map(|at| convention.arguments()[at]);
        for ty in [CType::I32, CType::U32] {
            let sum = [low, high]
                .into_iter()
                .fold(Expr::reg(first, 64), |sum, register| {
                    Expr::bin(BinOp::Add, sum, Expr::reg(register, 64))
                });
            let mut ir = FunctionIr::single_block(Isa::Mips32, vec![Stmt::ret(sum)]);
            ir.declaration.convention = convention;
            ir.declaration.params = vec![Param::new(first, "a0", ty.clone())];
            place_inferred_parameters(vec![CType::U32, CType::U64], &mut ir);
            assert_eq!(ir.declaration.params[0].ty, ty);
        }
    }

    #[test]
    fn the_high_word_of_a_split_parameter_is_read_until_it_is_stored_over() {
        let convention = vlk_types::types::Convention::Ilp32;
        let whole = vlk_ir::ir::PARAMETER_BASE + convention.arguments()[7];
        let sp = vlk_arch::arch::stack_pointer(Isa::RiscV32);
        let loaded = |width| Expr::Load {
            addr: Box::new(Expr::reg(sp, 64)),
            width,
            signed: false,
        };
        let load = || loaded(4);
        let result = |stmts: Vec<Stmt>| {
            let mut ir = FunctionIr::single_block(Isa::RiscV32, stmts);
            ir.declaration.convention = convention;
            let params = [CType::I32; 7].into_iter().chain([CType::U64]).collect();
            place_inferred_parameters(params, &mut ir);
            assert!(
                ir.declaration
                    .params
                    .iter()
                    .any(|param| param.index == whole)
            );
            let registers = [(sp, 0x1000), (whole, 7 << 32 | 1)];
            let setup = vlk_eval::eval::Setup {
                registers: &registers,
                ..Default::default()
            };
            let stored = ir.code.blocks[0]
                .stmts
                .iter()
                .any(|stmt| matches!(stmt.kind, StmtKind::Store { .. }));
            let vlk_eval::eval::Outcome::Return { value, .. } = vlk_eval::eval::run(&ir, &setup)
            else {
                panic!("the function returns");
            };
            (value, stored)
        };
        let word = |value| Expr::bin(BinOp::And, value, Expr::number(0xffff_ffff));
        let kept = result(vec![Stmt::ret(word(load()))]);
        assert_eq!(kept, (7, false));
        let changed = result(vec![
            Stmt::store(
                Expr::reg(sp, 64),
                Expr::bin(BinOp::Add, load(), Expr::number(3)),
                4,
            ),
            Stmt::ret(word(load())),
        ]);
        assert_eq!(changed, (10, false));
        let bytes = result(vec![Stmt::ret(loaded(1))]);
        assert_eq!(bytes, (7, true));
        let handed = result(vec![
            Stmt::store(Expr::number(0x5000), Expr::reg(sp, 64), 4),
            Stmt::ret(word(load())),
        ]);
        assert_eq!(handed, (7, true));
    }

    #[test]
    fn a_pair_split_with_the_stack_is_placed_whole_wherever_the_stack_pointer_goes() {
        // Seven words, then a pair in the last register and on the stack.
        let mut parameters = vec![(None, Some(CType::U32)); 7];
        parameters.push((None, Some(CType::U64)));
        let sp = vlk_arch::arch::stack_pointer(Isa::RiscV32);
        let moved = |by: Expr| {
            Stmt::assign(
                vlk_ir::ir::RegRef {
                    index: sp,
                    width: 64,
                },
                Expr::bin(BinOp::Sub, Expr::reg(sp, 64), by),
            )
        };
        for by in [Expr::number(16), Expr::reg(10, 64)] {
            let ret = Stmt::ret(Expr::number(0));
            let mut ir = FunctionIr::single_block(Isa::RiscV32, vec![moved(by), ret]);
            ir.declaration.convention = vlk_types::types::Convention::Ilp32;
            place_named_parameters(&parameters, &mut ir);
            assert_eq!(ir.declaration.params.len(), 8);
        }
    }

    #[test]
    fn masked_parameter_loads_preserve_values_and_signed_contexts() {
        if !Proofs::available() {
            return;
        }
        let mut proofs = Proofs::default();
        for (isa, big_endian) in [
            (Isa::I386, false),
            (Isa::Arm32, false),
            (Isa::Arm32, true),
            (Isa::Mips32, true),
        ] {
            for bits in [8, 16] {
                for shift in [0, 7, 15, 31] {
                    let value = Expr::bin(
                        BinOp::And,
                        Expr::Load {
                            addr: Box::new(Expr::reg(vlk_arch::arch::stack_pointer(isa), 64)),
                            width: 4,
                            signed: false,
                        },
                        Expr::number((1 << bits) - 1),
                    );
                    let value = Expr::unfolded(BinOp::Sar, value, Expr::number(shift));
                    let mut ir = FunctionIr::single_block(isa, vec![Stmt::ret(value)]);
                    ir.big_endian = big_endian;
                    ir.declaration.stack_params.push(StackParam {
                        offset: 0,
                        size: 4,
                        name: "value".into(),
                        ty: CType::int((bits / 8) as u8, false),
                        position: 0,
                    });
                    let before = ir.clone();
                    narrow_parameter_loads(&mut ir);
                    let loads = vlk_ir::ir::visit::statement_loads(&ir.code.blocks[0].stmts[0]);
                    assert!(matches!(loads[..], [(_, width)] if u32::from(width) * 8 == bits));
                    proofs.function(
                        format!("masked parameter/{isa:?}/{big_endian}/{bits}/{shift}"),
                        &before,
                        &ir,
                    );
                }
            }
        }
        proofs.check();
    }
}
