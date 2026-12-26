//! The vectors that a function nothing declares takes and returns, as its code shows: those of
//! 16 bytes on `AArch64` and 64-bit `PowerPC`, and those of any size on x86-64. On `AArch64` an
//! instruction on a scalar clears the upper half of the register it writes and reads no upper
//! half; on `PowerPC` scalars are passed in other registers. What a vectorized loop leaves in
//! such a register serves something other than the return, and a result does not. On x86-64
//! compilers clear what is past 16 bytes of every register before a return, for the code that
//! follows may be slow otherwise, unless it holds the result.

pub(crate) mod halves;

use std::collections::BTreeMap;
use std::ops::Range;
use std::sync::Arc;
use vlk_arch::arch::RegisterIndex;

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_base::target::Isa;
use vlk_ir::ir::cfg::Cfg;
use vlk_ir::ir::visit::{for_each_expr_read, for_each_read, for_each_write, reads_memory};
use vlk_ir::ir::{BinOp, Block, Call, CallOutput, Expr, FunctionIr, Operation, Stmt, StmtKind};
use vlk_loader::loader::Image;
use vlk_program::program::{Program, Returned, Summary, WideValues};
use vlk_types::types::abi::TypeLayout;
use vlk_types::types::{
    AbiLocation, CType, Convention, DeclaredSignature, Passing, RegisterClass, Registers, ValueAbi,
};

use crate::analysis::word_calls;
use crate::ssa::Ssa;

/// How many calls in a row may each pass such a value on.
const PASSED_ON: u8 = 2;

pub(crate) fn of(program: &Program, address: u64) -> Option<Arc<WideValues>> {
    found(program, address, PASSED_ON)
}

fn found(program: &Program, address: u64, passes: u8) -> Option<Arc<WideValues>> {
    let image = program.image();
    let function = image.functions.get(&address)?;
    if !matches!(image.isa, Isa::AArch64 | Isa::PowerPc64 | Isa::X86_64)
        || image.byte_order() == Some(object::Endianness::Big)
        || function.is_import_stub()
        || image.go_code(address)
        || word_calls::function_types(program, address).is_some()
    {
        return None;
    }
    program.facts().wide_values.get_or((address, passes), || {
        if none_shown(program, address, passes) {
            return None;
        }
        if let Some(fewer) = passes.checked_sub(1)
            && same_with(program, address, fewer)
        {
            return found(program, address, fewer);
        }
        read(program, address, passes)
            .filter(|values| {
                !values.results.is_empty() || !values.params.is_empty() || values.open.is_some()
            })
            .map(Arc::new)
    })
}

/// Whether the function has the same values where only `fewer` calls in a row may pass one
/// on as with one more: where each of its callees does. With none, callers are not asked how
/// they use the upper half of an xmm register.
fn same_with(program: &Program, address: u64, fewer: u8) -> bool {
    if fewer == 0 && program.image().isa == Isa::X86_64 {
        return false;
    }
    let shown = super::body_shown::of_code(program, address);
    shown
        .iter()
        .flat_map(|shown| shown.callees.functions(address))
        .all(|target| {
            if super::abi::composite_call(program, target).is_some() {
                return true;
            }
            let few = || found(program, target, fewer.checked_sub(1)?);
            match (found(program, target, fewer), few()) {
                (None, None) => true,
                (Some(values), Some(few)) => Arc::ptr_eq(&values, &few),
                _ => false,
            }
        })
}

/// Whether the code of the function uses no vector in a register, nor does any function it
/// calls take or return one there, nor do its callers read more than a scalar of the xmm
/// register that returns one, which a call may have left there.
fn none_shown(program: &Program, address: u64, passes: u8) -> bool {
    let Some(shown) = super::body_shown::of_code(program, address) else {
        return true;
    };
    let none = |target| {
        super::abi::composite_call(program, target).is_none()
            && passes
                .checked_sub(1)
                .is_none_or(|fewer| found(program, target, fewer).is_none())
    };
    let isa = program.image().isa;
    let returning = match isa {
        Isa::X86_64 => whole_register(isa, vlk_arch::arch::x86::XMM0),
        _ => Vec::new(),
    };
    let left = |register: &RegisterIndex| {
        vector_alone(isa, *register)
            && shown.written.contains(*register)
            && super::results::read_by_callers(program, address, *register)
    };
    !shown.vectors
        && shown.callees.interior.iter().copied().all(none)
        && shown.callees.functions(address).all(none)
        && !returning.iter().any(left)
}

/// Whether `blocks` may use a vector in a register, apart from what the functions they call
/// take and return. On x86 the upper half of an xmm register may be part of one, and what a
/// function passes on to an unknown one.
pub(super) fn uses_vectors(program: &Program, blocks: &[Block]) -> bool {
    let isa = program.image().isa;
    let mut stmts = blocks.iter().flat_map(|block| &block.stmts);
    stmts.any(|stmt| {
        uses_vector(isa, stmt)
            || isa == Isa::X86_64
                && (halves::uses_upper(stmt) || super::wide_calls::unknown(program, stmt))
    })
}

fn uses_vector(isa: Isa, stmt: &Stmt) -> bool {
    let alone = |register| vector_alone(isa, register);
    matches!(&stmt.kind, StmtKind::Assign { dest, value, .. }
        if alone(dest.index) && (isa.powerpc() || !matches!(value, Expr::Const(..) | Expr::Apply { op: Operation::Undefined, .. })))
        || stmt
            .operands()
            .into_iter()
            .any(|operand| vlk_ir::ir::visit::reads_any(operand, alone))
}

/// The vectors of more than 16 bytes that the Go function at `address`, which only assembly
/// writes, returns in any registers.
pub(crate) fn of_go(program: &Program, address: u64) -> Option<Arc<WideValues>> {
    let image = program.image();
    if image.isa != Isa::X86_64 || !image.go_code(address) {
        return None;
    }
    program
        .facts()
        .wide_values
        .get_or((address, PASSED_ON), || {
            if none_shown(program, address, PASSED_ON) {
                return None;
            }
            read(program, address, PASSED_ON)
                .filter(|values| !values.results.is_empty())
                .map(Arc::new)
        })
}

/// The low halves of the registers that pass vectors.
fn low_halves(convention: Convention) -> Vec<RegisterIndex> {
    match convention.vector_arguments() {
        [] => convention.float_arguments().to_vec(),
        // The second doubleword is the low one.
        firsts => firsts.iter().map(|first| first + 1).collect(),
    }
}

fn upper_half(isa: Isa, low: RegisterIndex) -> RegisterIndex {
    if isa.powerpc() { low - 1 } else { low + 1 }
}

/// The slots of a value of type `ty` in the vector register whose low half is `low`, that one
/// first.
pub(crate) fn slots(isa: Isa, low: RegisterIndex, ty: &CType) -> Vec<RegisterIndex> {
    match ty.vector_bytes() {
        Some(bytes) if isa == Isa::X86_64 => vlk_arch::arch::vector_slots(isa, low, bytes),
        _ => vec![low, upper_half(isa, low)],
    }
}

/// The slots of the whole register whose low half is `low`.
fn whole_register(isa: Isa, low: RegisterIndex) -> Vec<RegisterIndex> {
    let most = if isa == Isa::X86_64 { 64 } else { 16 };
    slots(isa, low, &CType::vector(most))
}

/// The type of a vector that has a value in the slot `part` of its register, and in none
/// after it.
fn up_to(part: usize) -> CType {
    CType::vector((part as u64 + 1).next_power_of_two() * 8)
}

/// Whether the slot holds part of a vector and never a scalar a call passes.
pub(super) fn vector_alone(isa: Isa, register: RegisterIndex) -> bool {
    use vlk_arch::arch::{powerpc, vector_half, x86};
    if isa == Isa::X86_64 {
        // An instruction on a scalar keeps the upper half of 16 bytes.
        return x86::vector_part(register).is_some_and(|(_, part)| part > 1);
    }
    vector_half(isa, register) == Some(true)
        || isa.powerpc() && (powerpc::V0..powerpc::V0 + 64).contains(&register)
}

/// The parameters of a function with `values` among them, each by its register or that of
/// its low half, as its `summary` places them; none where that leaves out one or places
/// one elsewhere than a declaration would.
pub(crate) fn parameters(
    image: &Image,
    summary: &Summary,
    values: &WideValues,
) -> Option<Vec<(RegisterIndex, CType, TypeLayout)>> {
    let arguments = summary.arguments.as_ref()?;
    if summary.indirect_result || arguments.further.is_some() {
        return None;
    }
    let abi = image.platform_abi().ok()?;
    let general = abi.convention.arguments();
    let wide = |register: RegisterIndex| {
        let mut params = values.params.iter();
        params.find(|(wide, _)| *wide == register).map(|(_, ty)| ty)
    };
    let mut params = Vec::new();
    for value in &arguments.values {
        let Passing::Direct(pieces) = &value.passing else {
            return None;
        };
        let [piece] = pieces.as_slice() else {
            return None;
        };
        let AbiLocation::Register(register) = piece.location else {
            return None;
        };
        let ty = match wide(register) {
            Some(ty) => ty.clone(),
            None if piece.class != Some(RegisterClass::Simd) => CType::I64,
            None if piece.bytes == 4 => CType::Named("float".to_owned()),
            None => CType::Named("double".to_owned()),
        };
        params.push((register, ty));
    }
    let mut integers = params
        .iter()
        .filter(|(register, _)| general.contains(register));
    if values.unread.is_some() && integers.next().is_some() && integers.next().is_none() {
        params.retain(|(register, _)| Some(*register) != values.unread);
    }
    if !abi.convention.vector_arguments().is_empty() {
        // The summary has none of these. One the code leaves alone still has its place.
        let lows = low_halves(abi.convention);
        let taken = lows.iter().rposition(|low| wide(*low).is_some());
        for low in lows.into_iter().take(taken.map_or(0, |last| last + 1)) {
            params.push((low, wide(low).cloned().unwrap_or_else(|| CType::vector(16))));
        }
    }
    let lows = low_halves(abi.convention);
    if image.isa == Isa::X86_64
        && let Some(last) = lows.iter().rposition(|low| wide(*low).is_some())
    {
        // The summary lists none of which only the upper half is read.
        for low in &lows[..=last] {
            if !params.iter().any(|(register, _)| register == low) {
                let ty = wide(*low).cloned();
                params.push((
                    *low,
                    ty.unwrap_or_else(|| CType::Named("double".to_owned())),
                ));
            }
        }
        params.sort_by_key(|(register, _)| lows.iter().position(|low| low == register));
    }
    let params = params.into_iter().map(|(register, ty)| {
        let layout = crate::conventions::undescribed::value_layout(&ty, image.isa)?;
        Some((register, ty, layout))
    });
    let params: Vec<_> = params.collect::<Option<_>>()?;
    let layouts: Vec<_> = params.iter().map(|(.., layout)| layout.clone()).collect();
    let placed = abi.place(&layouts, None, None).ok()?;
    let mut places = params.iter().zip(&placed.arguments);
    let agree = places.all(|((register, ..), value)| {
        matches!(&value.passing, Passing::Direct(pieces)
            if pieces[0].location == AbiLocation::Register(*register))
    });
    let all = values
        .params
        .iter()
        .all(|(wide, _)| params.iter().any(|(register, ..)| register == wide));
    (agree && all).then_some(params)
}

/// The declaration of the function at `address` where it takes or returns such a value.
pub(crate) fn declaration(program: &Program, address: u64) -> Option<word_calls::Declared> {
    let values = of(program, address)
        .filter(|values| !values.results.is_empty() || !values.params.is_empty())?;
    let image = program.image();
    let summary = super::summary(program, address);
    let params = parameters(image, &summary, &values)?;
    let mut unit = vlk_loader::loader::dwarf::UnitTypes::default();
    let ret = match (
        values.results.first(),
        summary.float_return,
        summary.returned,
    ) {
        (Some((_, ty)), ..) => Some(ty.clone()),
        (None, 4, _) => Some(CType::Named("float".to_owned())),
        (None, 8, _) => Some(CType::Named("double".to_owned())),
        (None, _, Returned::Nothing | Returned::Never) => None,
        _ => Some(CType::I64),
    };
    let abi = image.platform_abi().ok()?;
    let ret = match ret {
        Some(ty) if values.results.len() > 1 => {
            let layout = crate::conventions::undescribed::value_layout(&ty, image.isa)?;
            let count = values.results.len() as u8;
            let ret;
            (ret, unit) = crate::conventions::undescribed::homogeneous_structure(
                &ty,
                &layout,
                count,
                abi.convention,
            );
            Some(ret)
        }
        Some(ty) => {
            let layout = crate::conventions::undescribed::value_layout(&ty, image.isa)?;
            Some((ty, layout))
        }
        None => None,
    };
    let params = params.into_iter().map(|(_, ty, layout)| (ty, Ok(layout)));
    Some(word_calls::Declared {
        types: Arc::new(crate::conventions::undescribed::undescribed(
            params.collect(),
            ret,
            abi,
        )),
        unit: Arc::new(unit),
    })
}

/// The slots of a vector of type `ty` in the register whose low half is `low`, as a call
/// returns them.
pub(crate) fn outputs(isa: Isa, low: RegisterIndex, ty: &CType) -> Vec<CallOutput> {
    let slots = slots(isa, low, ty).into_iter();
    slots.map(vlk_ir::ir::CallOutput::whole).collect()
}

fn read(program: &Program, address: u64, passes: u8) -> Option<WideValues> {
    let image = program.image();
    let isa = image.isa;
    let blocks = super::results::body(program, address)?;
    let convention = crate::lift::convention_of(program, address);
    let mut ir = super::summary::whole(image, address, &blocks);
    super::import_arguments::pass_floats(program, address, &mut ir.code.blocks);
    super::import_arguments::pass_shown(program, &mut ir.code.blocks);
    halves::pass(program, address, &mut ir.code.blocks, passes);
    // The registers of Go have only what its assembly puts there.
    let halves = isa == Isa::X86_64 && !image.go_code(address);
    let mut calls = FxHashMap::default();
    for (block, body) in ir.code.blocks.iter_mut().enumerate() {
        let mut position = 0;
        while position < body.stmts.len() {
            if let Some(values) = called(program, &mut body.stmts[position], passes) {
                super::wide_calls::keep_outputs(&mut body.stmts, position);
                calls.insert((block, position), values);
            }
            position += 1;
        }
    }
    let alone = |register| vector_alone(isa, register);
    let stmts = || ir.code.blocks.iter().flat_map(|block| &block.stmts);
    let read = |register| super::results::read_by_callers(program, address, register);
    // Where each result may be: the slots of its register.
    let go = image.go_code(address);
    let lows = match convention {
        // Vectors are passed in memory.
        Convention::Win64 => Vec::new(),
        _ if go => Vec::new(),
        _ => low_halves(convention),
    };
    let returning: Vec<Vec<RegisterIndex>> = if go {
        let kept = Convention::GoAmd64.fixed();
        (0..32)
            .filter_map(|number| vlk_arch::arch::x86::vector_slot(number, 0))
            .filter(|low| !kept.contains(low))
            .map(|low| whole_register(isa, low))
            .collect()
    } else if isa == Isa::X86_64 {
        vec![whole_register(isa, vlk_arch::arch::x86::XMM0)]
    } else {
        vec![whole_register(isa, *lows.first()?)]
    };
    // A constant alone, as the clearing of a register, tells no vector but to its callers.
    let set = |slot: &RegisterIndex| {
        alone(*slot)
            && stmts().any(|stmt| vlk_ir::ir::visit::statement_writes_register(stmt, *slot))
            && read(*slot)
    };
    // How callers use a value that one passes on is not asked again.
    let used_by_callers = || {
        let asked = passes > 0;
        asked.then(|| halves::used_by_callers(program, address))?
    };
    // An upper half may cross the bounds of the function only as one that it reads before it
    // sets it, or that it leaves in the result register.
    let crosses = || {
        let crossings = halves::Crossings::of(&ir.code.blocks, &lows);
        let halves::Crossing { constant, made, .. } = crossings.returned;
        crossings.takes()
            || (constant || made)
                && match used_by_callers() {
                    Some(used) => used,
                    None => made,
                }
                && !read(vlk_arch::arch::RETURN)
    };
    // On `AArch64` a result has an upper half that the function computes, or is one of several
    // that its callers read.
    let returns = |left: Registers| {
        let lows = convention.float_results().iter();
        let mut highs = lows.map(|low| upper_half(isa, *low));
        (highs.next().is_some_and(|first| left.contains(first))
            || highs.any(|high| left.contains(high) || read(high)))
            && !read(vlk_arch::arch::RETURN)
    };
    if isa == Isa::AArch64 && calls.is_empty() {
        let (takes, left) = crossing_uppers(&ir, &lows);
        if !takes && !returns(left) {
            return None;
        }
    }
    if calls.is_empty()
        && !stmts().any(|stmt| uses_vector(isa, stmt))
        && !(halves && (returning.iter().flatten().any(set) || crosses()))
    {
        return None;
    }
    if halves {
        let mut kept = FxHashMap::default();
        for (block, body) in ir.code.blocks.iter_mut().enumerate() {
            let count = body.stmts.len();
            let mut position = 0;
            while position < body.stmts.len() {
                let before = position + count - body.stmts.len();
                if let Some(values) = calls.remove(&(block, before)) {
                    kept.insert((block, position), values);
                }
                if halves::leave_upper(&mut body.stmts[position]) {
                    super::wide_calls::keep_outputs(&mut body.stmts, position);
                }
                position += 1;
            }
        }
        calls = kept;
        halves::keep_spills(&mut ir);
    }
    // Either the vectors or scalars in other registers are what it returns.
    let mut returned = returning.concat();
    let scalars = returned.len();
    returned.push(vlk_arch::arch::RETURN);
    let floats = convention.float_results().iter();
    returned.extend(floats.filter(|float| !returning.iter().any(|slots| slots.contains(float))));
    let scalars = scalars..returned.len();
    // A structure of vectors has a register for each: the upper halves of the further ones.
    let further: Vec<RegisterIndex> = match isa {
        Isa::AArch64 => {
            let lows = convention.float_results().iter().skip(1);
            lows.map(|low| upper_half(isa, *low)).collect()
        }
        _ => Vec::new(),
    };
    returned.extend(&further);
    let returned = returned.into_iter().map(|register| Expr::reg(register, 64));
    let returned = Expr::apply(Operation::Results, returned.collect());
    super::lifted::set_returns(&mut ir.code.blocks, &returned);
    super::wide_calls::hand_on(program, &mut ir.code.blocks);
    let ssa = crate::ssa::build(&ir)?;
    let mut values = Values::of(&ssa, &calls, &lows);
    let mut open = None;
    // A constant put in the result register for nothing else is what the function returns.
    let integer = || super::results::leaves_unread(program, &blocks, vlk_arch::arch::RETURN, true);
    let results = if go {
        values.go_results(&returning, &read)
    } else {
        let slots = &returning[0];
        let mut result = values.result(slots, &read).filter(|_| {
            !read(vlk_arch::arch::RETURN)
                && (slots[1..].iter().any(|slot| alone(*slot) && read(*slot))
                    || values.returns_vector(slots, scalars.clone()) && !integer())
        });
        if halves && result.is_none() && !read(vlk_arch::arch::RETURN) {
            let constant = |addr, width: u8| {
                let bytes = image.read_vaddr(addr, u64::from(width.min(8)))?;
                Some(image.value(bytes))
            };
            let used = || used_by_callers().or_else(|| integer().then_some(false));
            match values.upper_half(scalars.clone(), used, &constant) {
                halves::Shown::Vector => result = Some(CType::vector(16)),
                halves::Shown::Open => open = Some(values.upper_arguments()),
                halves::Shown::Nothing => {}
            }
        }
        let members = match further.is_empty() || read(vlk_arch::arch::RETURN) {
            true => 0,
            false => values.members(&scalars, &further, &read),
        };
        if members > 1 {
            let lows = convention.float_results()[..members].iter();
            lows.map(|low| (*low, CType::vector(16))).collect()
        } else {
            result.map(|ty| (slots[0], ty)).into_iter().collect()
        }
    };
    if go {
        return Some(WideValues {
            results,
            ..WideValues::default()
        });
    }
    let result: Option<&CType> = results.first().map(|(_, ty)| ty);
    if halves {
        values.unsure = values.left_over(program, 0..result.map_or(0, slots_of));
    }
    // Without one the low half may be a scalar the function returns.
    let scalar = !alone(returning[0][0]);
    let members = member_places(&scalars, results.len());
    let observed = match result {
        Some(_) if results.len() > 1 => {
            let members = members.iter().flatten();
            members.fold(FxHashSet::default(), |mut observed, at| {
                observed.extend(values.observed(*at..at + 1));
                observed
            })
        }
        Some(ty) => values.observed(0..slots(isa, returning[0][0], ty).len()),
        None => {
            let mut observed = values.observed(scalars);
            if scalar {
                observed.extend(values.observed_bits(0..1, values.returned_bits()));
            }
            observed
        }
    };
    let mut taken = Taken {
        values: &values,
        observed: &observed,
        arguments: &lows,
        params: BTreeMap::new(),
    };
    let integer = convention.arguments().first().copied();
    let unread = integer.filter(|register| {
        let entered = ssa.entry.get(register);
        entered.is_none_or(|value| !observed.contains(value))
    });
    for (block, body) in ssa.ir.code.blocks.iter().enumerate() {
        for (position, stmt) in body.stmts.iter().enumerate() {
            match &stmt.kind {
                StmtKind::Ret { .. } => {}
                StmtKind::Assign { value, .. } if values.kept(value).is_some() => {}
                StmtKind::Store {
                    value: Expr::Reg { index, .. },
                    ..
                } => taken.at(*index, None, true),
                StmtKind::Call(call)
                    if let Some(args) = &call.args
                        && let Some(passed) = calls.get(&(block, position)) =>
                {
                    let Some(Call {
                        args: Some(registers),
                        ..
                    }) = ir.code.blocks[block].stmts[position].call()
                    else {
                        continue;
                    };
                    for (arg, register) in args.iter().zip(registers) {
                        let wide = passed.params.iter().find(|(low, ty)| {
                            matches!(register, Expr::Reg { index, .. }
                                if slots(isa, *low, ty)[1..].contains(index))
                        });
                        let ty = wide.map(|(_, ty)| ty);
                        for_each_expr_read(arg, &mut |value| taken.at(value, ty, false));
                    }
                }
                _ => {
                    for operand in stmt.operands() {
                        for_each_expr_read(operand, &mut |value| taken.at(value, None, false));
                    }
                }
            }
        }
    }
    let returned = match result {
        Some(ty) => slots(isa, returning[0][0], ty).len(),
        None => usize::from(scalar),
    };
    for value in values.returned(0..returned) {
        taken.at(value, result, false);
    }
    for at in members.iter().skip(1).flatten() {
        for value in values.returned(*at..at + 1) {
            taken.at(value, result, false);
        }
    }
    let unset = |low| halves && super::import_arguments::left_unset(program, address, low);
    Some(WideValues {
        params: taken.params(&unset),
        unread: unread.filter(|_| result.is_some()),
        results,
        open,
    })
}

/// Whether the function may read an upper half of the registers `lows` as its caller left it,
/// and the registers it may leave at a return set to more than a constant.
fn crossing_uppers(ir: &FunctionIr, lows: &[RegisterIndex]) -> (bool, Registers) {
    /// The upper halves that no instruction set yet, and what instructions set.
    #[derive(Clone, Copy, Default, PartialEq)]
    struct State {
        entered: Registers,
        set: Registers,
    }
    impl State {
        fn or(self, other: Self) -> Self {
            Self {
                entered: self.entered.union(other.entered),
                set: self.set.union(other.set),
            }
        }
    }
    let blocks = &ir.code.blocks;
    let cfg = Cfg::with_unknown_cases(ir);
    let mut takes = false;
    let mut left = Registers::default();
    let mut entries: Vec<Option<State>> = vec![None; blocks.len()];
    entries[0] = Some(State {
        entered: lows.iter().map(|low| upper_half(ir.isa, *low)).collect(),
        set: Registers::default(),
    });
    let mut pending = vec![0];
    while let Some(index) = pending.pop() {
        let mut state = entries[index].unwrap_or_default();
        // A call may unwind before it changes anything.
        let mut anywhere = state;
        for stmt in &blocks[index].stmts {
            if matches!(stmt.kind, StmtKind::Ret { .. }) {
                left = left.union(state.set);
                continue;
            }
            for_each_read(stmt, |register| takes |= state.entered.contains(register));
            for_each_write(stmt, |register| {
                state.entered.remove(register);
                state.set.remove(register);
            });
            if let StmtKind::Assign { dest, value } = &stmt.kind
                && !matches!(value, Expr::Const(..))
            {
                state.set.insert(dest.index);
            }
            anywhere = anywhere.or(state);
        }
        let branches = cfg.branches(index).iter().map(|next| (next, state));
        let unwinding = cfg.landing_pads(index).iter().map(|pad| (pad, anywhere));
        for (&next, state) in branches.chain(unwinding) {
            let joined = entries[next].unwrap_or_default().or(state);
            if entries[next] != Some(joined) {
                entries[next] = Some(joined);
                pending.push(next);
            }
        }
    }
    (takes, left)
}

/// The vectors a call passes and returns in registers. It reads no other upper half, whatever
/// else it passes; of the rest only the integers are kept.
fn called(program: &Program, stmt: &mut Stmt, passes: u8) -> Option<Arc<WideValues>> {
    let call = stmt.call_mut()?;
    let Call {
        target,
        through,
        convention,
        args,
        ..
    } = call;
    let target = target.filter(|_| through.is_none());
    if let Some(signature) = target.and_then(|target| super::abi::composite_call(program, target)) {
        return declared(program.image().isa, &signature).map(Arc::new);
    }
    let values = target.and_then(|target| found(program, target, passes.checked_sub(1)?));
    let isa = program.image().isa;
    let general = convention.arguments();
    let unread = values.as_ref().and_then(|values| values.unread);
    let mut passed = match args.take() {
        Some(args) => args,
        // Nothing tells whether it passes the first.
        None => general
            .iter()
            .take(1)
            .map(|index| Expr::reg(*index, 64))
            .collect(),
    };
    passed.retain(|arg| match arg {
        Expr::Reg { index, .. } => general.contains(index) && Some(*index) != unread,
        // A vector.
        Expr::Apply { op, .. } => *op == vlk_ir::ir::Operation::Results,
        _ => false,
    });
    for (low, ty) in values.iter().flat_map(|values| &values.params) {
        let slots = slots(isa, *low, ty).into_iter();
        passed.extend(slots.map(|slot| Expr::reg(slot, 64)));
    }
    *args = Some(passed);
    let results = values.iter().flat_map(|values| &values.results);
    let returned: Vec<CallOutput> = results
        .flat_map(|(register, ty)| outputs(isa, *register, ty))
        .collect();
    if !returned.is_empty() {
        call.set_outputs(returned);
    }
    values
}

fn declared(isa: Isa, signature: &DeclaredSignature) -> Option<WideValues> {
    let abi = signature.abi.as_ref().ok()?;
    let wide = |ty: &CType, value: &ValueAbi| {
        let Passing::Direct(pieces) = &value.passing else {
            return None;
        };
        match pieces.as_slice() {
            [low, _, ..] if !value.aggregate && low.class == Some(RegisterClass::Simd) => {
                let AbiLocation::Register(register) = low.location else {
                    return None;
                };
                // The two doubles of a pair are in two registers.
                let places = pieces.iter().map(|piece| piece.location);
                places
                    .eq(slots(isa, register, ty)
                        .into_iter()
                        .map(AbiLocation::Register))
                    .then(|| (register, ty.unqualified()))
            }
            _ => None,
        }
    };
    let params = signature.params.iter().zip(&abi.arguments);
    Some(WideValues {
        params: params
            .filter_map(|((_, ty), value)| wide(ty, value))
            .collect(),
        results: abi
            .result
            .iter()
            .filter_map(|value| wide(&signature.ret, value))
            .collect(),
        unread: None,
        open: None,
    })
}

/// Where a return lists the halves of each of `count` vectors in registers of their own,
/// `scalars` being the places of the integer and of the lower halves after the first.
fn member_places(scalars: &Range<usize>, count: usize) -> Vec<[usize; 2]> {
    let further = (1..count).map(|at| [scalars.start + at, scalars.end + at - 1]);
    std::iter::once([0, 1]).chain(further).collect()
}

/// How many slots a vector of type `ty` has.
fn slots_of(ty: &CType) -> usize {
    ty.vector_bytes().unwrap_or(16) as usize / 8
}

/// Only an operation on quads tells that a value is one. Of two vectors the wider holds both.
fn settle(ty: &mut CType, shown: Option<&CType>) {
    let wider = |shown: &CType| {
        let bytes = ty.vector_bytes();
        bytes.is_some_and(|bytes| shown.vector_bytes().is_some_and(|other| other > bytes))
    };
    if let Some(shown) = shown.filter(|shown| shown.is_quad() || wider(shown)) {
        *ty = shown.clone();
    }
}

/// How a value comes to be.
enum Made<'a> {
    Computed(&'a Expr),
    Joined(&'a [RegisterIndex]),
    /// By a call that returns one, of this type where that is known.
    Returned(Option<&'a CType>),
}

enum Origin<'a> {
    /// Nothing did: a call may have changed the register.
    Unset,
    /// A call of what no code is known of may have returned it.
    Called,
    /// An instruction set it to a constant, which on `AArch64` one on a scalar does too.
    Constant,
    /// The register held it as the function was called.
    Entry(RegisterIndex),
    Made(Option<&'a CType>),
}

struct Values<'a> {
    ssa: &'a Ssa,
    /// The low halves of the registers the function takes vectors in.
    arguments: &'a [RegisterIndex],
    /// The values that serve anything but a return.
    used: FxHashSet<RegisterIndex>,
    entered: FxHashMap<RegisterIndex, RegisterIndex>,
    made: FxHashMap<RegisterIndex, Made<'a>>,
    /// The address of the instruction that sets each value.
    placed: FxHashMap<RegisterIndex, u64>,
    /// The φ-functions, by their values, with those of their operands that are left out: what a
    /// call left in the register, where nothing tells that it is a value.
    unsure: FxHashSet<(RegisterIndex, RegisterIndex)>,
    /// The calls of which it is asked what they pass, whose arguments are no use of a value.
    asked: FxHashSet<(usize, usize)>,
    /// What stands for the values a return lists, where it is asked of a call.
    listed: Option<Vec<RegisterIndex>>,
}

impl<'a> Values<'a> {
    fn of(
        ssa: &'a Ssa,
        calls: &'a FxHashMap<(usize, usize), Arc<WideValues>>,
        arguments: &'a [RegisterIndex],
    ) -> Self {
        let mut made = FxHashMap::default();
        let mut placed = FxHashMap::default();
        for phi in ssa.phis.iter().flatten() {
            made.insert(phi.value, Made::Joined(&phi.args));
        }
        for (block, body) in ssa.ir.code.blocks.iter().enumerate() {
            for (position, stmt) in body.stmts.iter().enumerate() {
                if let StmtKind::Assign { dest, value, .. } = &stmt.kind {
                    made.insert(dest.index, Made::Computed(value));
                    placed.extend(stmt.at.map(|at| (dest.index, at)));
                }
                let results = calls.get(&(block, position)).into_iter();
                let known: Vec<_> = results
                    .flat_map(|values| &values.results)
                    .map(|(low, ty)| (slots(ssa.ir.isa, *low, ty), ty))
                    .collect();
                for output in stmt.call_outputs() {
                    let of =
                        |(slots, _): &&(Vec<RegisterIndex>, _)| slots.contains(&output.register);
                    let returned = match known.iter().find(of) {
                        Some((_, ty)) => Some(*ty),
                        // The vector another call returns is as wide as its reads show.
                        None if ssa.ir.isa == Isa::X86_64
                            && (vector_alone(ssa.ir.isa, output.register)
                                || halves::upper(ssa.ir.isa, output.register)) =>
                        {
                            None
                        }
                        None => continue,
                    };
                    made.insert(output.dest.index, Made::Returned(returned));
                }
            }
        }
        let entered = ssa.entry.iter();
        let mut values = Self {
            ssa,
            arguments,
            used: FxHashSet::default(),
            entered: entered
                .map(|(register, value)| (*value, *register))
                .collect(),
            made,
            placed,
            unsure: FxHashSet::default(),
            asked: FxHashSet::default(),
            listed: None,
        };
        values.used = values.observed(0..0);
        values
    }

    /// The values whose bits `expr` moves or masks, and whether it masks; none where it
    /// computes, or makes an upper half of anything else. Compilers mask whole registers
    /// for scalars too, as to change the sign of one.
    fn kept(&self, expr: &Expr) -> Option<(Vec<RegisterIndex>, bool)> {
        match expr {
            Expr::Const(..) => Some((Vec::new(), false)),
            Expr::Reg { index, .. } => {
                let register = self.ssa.register_of(*index);
                let isa = self.ssa.ir.isa;
                (register >= vlk_ir::ir::TEMP_BASE
                    || vector_alone(isa, register)
                    || halves::upper(isa, register))
                .then(|| (vec![*index], false))
            }
            Expr::Bin {
                op: BinOp::And | BinOp::Or | BinOp::Xor,
                lhs,
                rhs,
                ..
            } => {
                let mut found = Vec::new();
                for side in [lhs, rhs] {
                    if !matches!(side.as_ref(), Expr::Load { .. }) {
                        found.extend(self.kept(side)?.0);
                    }
                }
                Some((found, true))
            }
            _ => None,
        }
    }

    /// Where the bits of `value` come from: the values computed, and those of the entry.
    fn origins(&self, value: RegisterIndex) -> Vec<(RegisterIndex, Origin<'a>)> {
        let mut found = Vec::new();
        let mut seen = FxHashSet::default();
        let mut pending = vec![(value, false)];
        while let Some((value, masked)) = pending.pop() {
            if !seen.insert((value, masked)) {
                continue;
            }
            match self.made.get(&value) {
                None => {
                    let entered = self.entered.get(&value);
                    found.extend(entered.map(|register| (value, Origin::Entry(*register))));
                }
                Some(Made::Joined(args)) => {
                    pending.extend(args.iter().map(|value| (*value, masked)));
                }
                Some(Made::Returned(Some(ty))) => found.push((value, Origin::Made(Some(*ty)))),
                Some(Made::Returned(None)) => found.push((value, Origin::Called)),
                Some(Made::Computed(Expr::Apply {
                    op: Operation::Undefined,
                    ..
                })) => found.push((value, Origin::Unset)),
                Some(Made::Computed(expr)) => match self.kept(expr) {
                    Some((from, _)) if from.is_empty() => found.push((value, Origin::Constant)),
                    Some((from, masks)) => {
                        pending.extend(from.into_iter().map(|value| (value, masked || masks)));
                    }
                    // What masks a value may be loaded before.
                    None if masked && matches!(expr, Expr::Load { .. }) => {}
                    None if self.constant(value) => found.push((value, Origin::Constant)),
                    None => found.push((value, Origin::Made(None))),
                },
            }
        }
        found
    }

    /// Whether instructions compute `value` from constants alone.
    fn constant(&self, value: RegisterIndex) -> bool {
        let mut seen = FxHashSet::default();
        let mut pending = vec![value];
        while let Some(value) = pending.pop() {
            if !seen.insert(value) {
                continue;
            }
            match self.made.get(&value) {
                Some(Made::Computed(expr)) if !reads_memory(expr) => {
                    for_each_expr_read(expr, &mut |value| pending.push(value));
                }
                _ => return false,
            }
        }
        true
    }

    /// What each return leaves in the registers `at` of those it lists.
    fn returned(&self, at: Range<usize>) -> impl Iterator<Item = RegisterIndex> {
        let listed = self.listed.iter();
        let listed = listed.flat_map({
            let at = at.clone();
            move |listed| listed.get(at.clone()).unwrap_or_default()
        });
        let blocks = self.ssa.ir.code.blocks.iter();
        let stmts = blocks.flat_map(|block| &block.stmts);
        let stmts = stmts.filter(|_| self.listed.is_none());
        let returned = stmts.flat_map(move |stmt| {
            let args = match &stmt.kind {
                StmtKind::Ret {
                    value: Expr::Apply { args, .. },
                    ..
                } => args.get(at.clone()).unwrap_or_default(),
                _ => &[],
            };
            args.iter()
        });
        let returned = returned.filter_map(|value| match value {
            Expr::Reg { index, .. } => Some(*index),
            _ => None,
        });
        listed.copied().chain(returned)
    }

    /// The type of the vector the function may return in the register of `slots`, the first a
    /// return lists: one it makes, or on `PowerPC` a constant. On x86-64 it is as wide as the
    /// function makes it or callers `read` it, and each slot of it is set on every path.
    fn result(
        &self,
        slots: &[RegisterIndex],
        read: &dyn Fn(RegisterIndex) -> bool,
    ) -> Option<CType> {
        let isa = self.ssa.ir.isa;
        if isa == Isa::X86_64 {
            return self.wide_result(0, slots, read, &|_| true);
        }
        let mut result = None;
        for (_, origin) in self.returned(1..2).flat_map(|high| self.origins(high)) {
            match origin {
                Origin::Made(ty) => settle(result.get_or_insert_with(|| CType::vector(16)), ty),
                Origin::Constant if isa.powerpc() => {
                    result.get_or_insert_with(|| CType::vector(16));
                }
                Origin::Constant | Origin::Entry(_) | Origin::Unset | Origin::Called => {}
            }
        }
        result
    }

    /// How many vectors the function returns as members of one structure: those up to the last
    /// that callers `read`, or that the function makes for its return alone. `scalars` and
    /// `further` are the places and the registers of what a return lists after the first.
    fn members(
        &self,
        scalars: &Range<usize>,
        further: &[RegisterIndex],
        read: &dyn Fn(RegisterIndex) -> bool,
    ) -> usize {
        let places = member_places(scalars, further.len() + 1);
        let origins = |at: usize| {
            let highs = self.returned(places[at][1]..places[at][1] + 1);
            highs
                .flat_map(|value| self.origins(value))
                .collect::<Vec<_>>()
        };
        // An instruction on a scalar clears the upper half.
        let set = |at: usize, read: bool| {
            let origins = origins(at);
            !origins.is_empty()
                && origins.iter().all(|(value, origin)| match origin {
                    Origin::Made(_) | Origin::Called => read || !self.used.contains(value),
                    Origin::Entry(register) => self.arguments.contains(&(register - 1)),
                    Origin::Constant => read,
                    Origin::Unset => false,
                })
        };
        let last = (1..places.len()).rev().find(|&last| {
            let read = read(further[last - 1]);
            if !(0..=last).all(|at| set(at, read)) {
                return false;
            }
            let alone = || {
                let mut others = FxHashSet::default();
                for at in (0..scalars.end + further.len()).filter(|at| !places[last].contains(at)) {
                    others.extend(self.observed(at..at + 1));
                }
                origins(last).iter().any(|(value, origin)| {
                    matches!(origin, Origin::Made(_) | Origin::Called) && !others.contains(value)
                })
            };
            read || alone()
        });
        last.map_or(0, |last| last + 1)
    }

    /// The type of the vector of more than 16 bytes in the x86-64 register of `slots`, which
    /// each return lists from `first` on: up to the last slot that callers `read`, or for
    /// which the function makes a value that `counts`.
    fn wide_result(
        &self,
        first: usize,
        slots: &[RegisterIndex],
        read: &dyn Fn(RegisterIndex) -> bool,
        counts: &dyn Fn(RegisterIndex) -> bool,
    ) -> Option<CType> {
        let origins = |part: usize| {
            let returned = self.returned(first + part..first + part + 1);
            returned
                .flat_map(|value| self.origins(value))
                .collect::<Vec<_>>()
        };
        let last = (2..slots.len()).rev().find(|&part| {
            let origins = origins(part);
            // What a call returned shows only where the function uses it.
            let made = |(value, origin): &(RegisterIndex, Origin<'_>)| match origin {
                Origin::Made(_) => counts(*value),
                Origin::Called => self.used.contains(value) && counts(*value),
                _ => false,
            };
            let set = |(_, origin): &(RegisterIndex, Origin<'_>)| {
                matches!(origin, Origin::Made(_) | Origin::Called | Origin::Constant)
            };
            origins.iter().any(made) || origins.iter().any(set) && read(slots[part])
        })?;
        let ty = up_to(last);
        let parts = slots_of(&ty);
        // What the function was entered with is set only where it is an argument.
        let set = |(_, origin): &(RegisterIndex, Origin<'_>)| match origin {
            Origin::Made(_) | Origin::Called | Origin::Constant => true,
            Origin::Entry(_) => self.arguments.contains(&slots[0]),
            Origin::Unset => false,
        };
        (0..parts)
            .all(|part| origins(part).iter().all(set))
            .then_some(ty)
    }

    /// What a function written in assembly returns, where vectors of more than 16 bytes are
    /// among it: of the registers whose slots each return lists, and the integer after them,
    /// those its callers `read` or it makes for nothing else, as the value of another.
    fn go_results(
        &self,
        registers: &[Vec<RegisterIndex>],
        read: &dyn Fn(RegisterIndex) -> bool,
    ) -> Vec<(RegisterIndex, CType)> {
        let width = registers.first().map_or(0, Vec::len);
        let integer = registers.len() * width;
        let places = (0..registers.len()).map(|at| at * width..(at + 1) * width);
        let behind: Vec<FxHashSet<RegisterIndex>> = places
            .clone()
            .map(|place| self.behind(self.returned(place).collect()))
            .collect();
        let returned: Vec<Vec<RegisterIndex>> =
            places.map(|place| self.returned(place).collect()).collect();
        let part_of = |one: usize, other: usize| {
            let mut values = returned[one].iter();
            values.any(|value| self.made.contains_key(value) && behind[other].contains(value))
        };
        let served = |at: usize| {
            returned[at].iter().any(|value| self.used.contains(value))
                || (0..registers.len())
                    .any(|other| other != at && part_of(at, other) && !part_of(other, at))
        };
        let mut found = Vec::new();
        for (at, slots) in registers.iter().enumerate() {
            let known = slots[2..].iter().any(|slot| read(*slot));
            if known || !served(at) {
                let ty = self.wide_result(at * width, slots, read, &|_| true);
                found.extend(ty.map(|ty| (slots[0], ty)));
            }
        }
        let made = |value: RegisterIndex| {
            let made =
                |(_, origin): &(RegisterIndex, Origin<'_>)| matches!(origin, Origin::Made(_));
            self.origins(value).iter().any(made) && !self.used.contains(&value)
        };
        if !found.is_empty()
            && (read(vlk_arch::arch::RETURN) || self.returned(integer..integer + 1).any(made))
        {
            found.insert(0, (vlk_arch::arch::RETURN, CType::I64));
        }
        found
    }

    /// Whether the function makes the vector in `slots`, the first a return lists, for its
    /// return alone, and no scalar for that in the registers `scalars`. On x86-64 it may use
    /// the vector itself too, for it would have cleared another. The lifter writes a constant
    /// where an instruction reads it, so that one shows no use: it is a result only of a
    /// function that does nothing else.
    fn returns_vector(&self, slots: &[RegisterIndex], scalars: Range<usize>) -> bool {
        let stmts = || {
            self.ssa
                .ir
                .code
                .blocks
                .iter()
                .flat_map(|block| &block.stmts)
        };
        if stmts().any(|stmt| {
            matches!(
                stmt.kind,
                StmtKind::Unsupported { .. } | StmtKind::BrIndirect { .. }
            )
        }) {
            return false;
        }
        let otherwise = self.observed(0..slots.len());
        let made = |at| {
            let mut made = self.returned(at).flat_map(|value| self.origins(value));
            made.any(|(value, origin)| {
                matches!(origin, Origin::Made(_)) && !otherwise.contains(&value)
            })
        };
        let served = self.observed(scalars.clone());
        let shown = if self.ssa.ir.isa == Isa::X86_64 {
            2..slots.len()
        } else {
            0..slots.len()
        };
        let vector = self.returned(shown).flat_map(|value| self.origins(value));
        let mut computed = false;
        for (value, origin) in vector {
            let called = matches!(origin, Origin::Called) && self.used.contains(&value);
            if called || matches!(origin, Origin::Made(_)) {
                if served.contains(&value) && self.ssa.ir.isa != Isa::X86_64 {
                    return false;
                }
                computed = true;
            }
        }
        if computed {
            return !made(scalars);
        }
        self.returned(scalars)
            .all(|value| self.entered.contains_key(&value))
            && !stmts().any(|stmt| matches!(stmt.kind, StmtKind::Store { .. } | StmtKind::Call(_)))
    }

    /// The values of `pending` and all that those are made of.
    fn behind(&self, mut pending: Vec<RegisterIndex>) -> FxHashSet<RegisterIndex> {
        let mut found = FxHashSet::default();
        while let Some(value) = pending.pop() {
            if !found.insert(value) {
                continue;
            }
            match self.made.get(&value) {
                Some(Made::Joined(args)) => {
                    let args = args.iter().copied();
                    pending.extend(args.filter(|arg| !self.unsure.contains(&(value, *arg))));
                }
                Some(Made::Computed(expr)) => {
                    for_each_expr_read(expr, &mut |value| pending.push(value));
                }
                Some(Made::Returned(_)) | None => {}
            }
        }
        found
    }

    /// The values that serve an effect of the function or the registers `returned` of those
    /// a return lists.
    fn observed(&self, returned: Range<usize>) -> FxHashSet<RegisterIndex> {
        self.observed_bits(returned, u64::MAX)
    }

    /// The same where only `bits` of each of the registers are returned.
    fn observed_bits(&self, returned: Range<usize>, bits: u64) -> FxHashSet<RegisterIndex> {
        let masks: Vec<u64> = (0..returned.end.max(1))
            .map(|at| if returned.contains(&at) { bits } else { 0 })
            .collect();
        let mut pending: Vec<RegisterIndex> = self.returned(returned).collect();
        for (block, body) in self.ssa.ir.code.blocks.iter().enumerate() {
            for (position, stmt) in body.stmts.iter().enumerate() {
                if matches!(stmt.kind, StmtKind::Ret { .. } | StmtKind::Assign { .. }) {
                    continue;
                }
                let asked = self.asked.contains(&(block, position));
                let through = stmt.call().and_then(|call| call.through.as_ref());
                let through = through.into_iter().filter(|_| asked);
                let operands = stmt.operands().into_iter().filter(|_| !asked);
                for operand in operands.chain(through) {
                    for_each_expr_read(operand, &mut |value| pending.push(value));
                }
                let named: Vec<RegisterIndex> = stmt.unnamed_call_reads().collect();
                let implicit = self.ssa.implicit_reads.get(&(block, position));
                let implicit = implicit.into_iter().flatten();
                pending.extend(
                    implicit
                        .filter(|(register, _)| named.contains(register))
                        .map(|(_, value)| *value),
                );
            }
        }
        let mut observed = self.behind(pending);
        // Of a register an instruction writes in part, the rest may be read by nothing.
        let bits = crate::ssa::demanded_bits(self.ssa, &masks, &FxHashMap::default());
        observed.retain(|value| bits.get(*value).is_some_and(|bits| *bits != 0));
        observed
    }
}

/// The argument registers whose upper half the function reads as its caller left it, or
/// either half where they pass no scalar: the type of each, and whether it only stores it.
struct Taken<'a> {
    values: &'a Values<'a>,
    /// The values the function does anything with.
    observed: &'a FxHashSet<RegisterIndex>,
    /// The low halves of the argument registers.
    arguments: &'a [RegisterIndex],
    params: BTreeMap<RegisterIndex, (CType, bool)>,
}

impl Taken<'_> {
    fn at(&mut self, value: RegisterIndex, ty: Option<&CType>, stored: bool) {
        let isa = self.values.ssa.ir.isa;
        for (value, origin) in self.values.origins(value) {
            let Origin::Entry(register) = origin else {
                continue;
            };
            if !self.observed.contains(&value) {
                continue;
            }
            let part = |low: RegisterIndex| {
                let mut slots = whole_register(isa, low).into_iter();
                slots.position(|slot| slot == register)
            };
            let mut arguments = self.arguments.iter();
            let Some((low, part)) = arguments.find_map(|low| Some((*low, part(*low)?))) else {
                continue;
            };
            if part == 0 && !vector_alone(isa, register) {
                continue;
            }
            let param = self.params.entry(low).or_insert((CType::vector(16), true));
            settle(&mut param.0, Some(&up_to(part.max(1))));
            settle(&mut param.0, ty);
            param.1 &= stored;
        }
    }

    /// A variadic function saves its registers up to the last one. One of 16 bytes that is only
    /// stored may be what its callers left `unset`.
    fn params(self, unset: &dyn Fn(RegisterIndex) -> bool) -> Vec<(RegisterIndex, CType)> {
        let last = self.arguments.last().and_then(|last| self.params.get(last));
        let saves = last.is_some_and(|(_, stored)| *stored);
        let params = self.params.into_iter();
        params
            .filter(|(_, (_, stored))| !(saves && *stored))
            .filter(|(low, (ty, stored))| {
                !(*stored && ty.vector_bytes() == Some(16) && unset(*low))
            })
            .map(|(register, (ty, _))| (register, ty))
            .collect()
    }
}
