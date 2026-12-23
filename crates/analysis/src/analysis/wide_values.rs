//! The values of 16 bytes that a function nothing declares takes and returns in vector
//! registers of `AArch64` and 64-bit `PowerPC`, as its code shows. On `AArch64` an instruction
//! on a scalar clears the upper half of the register it writes and reads no upper half; on
//! `PowerPC` scalars are passed in other registers.

use std::collections::BTreeMap;
use std::sync::Arc;

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_base::target::Isa;
use vlk_ir::ir::visit::for_each_expr_read;
use vlk_ir::ir::{BinOp, Call, CallOutput, Expr, Operation, Stmt, StmtKind};
use vlk_loader::loader::Image;
use vlk_loader::loader::dwarf::FunctionTypes;
use vlk_program::program::{Program, Returned, Summary, WideValues};
use vlk_types::types::abi::TypeLayout;
use vlk_types::types::{
    AbiLocation, CType, Convention, DeclaredSignature, Passing, RegisterClass, ValueAbi,
};

use crate::lift::pairs32;
use crate::ssa::Ssa;

/// How many calls in a row may each pass such a value on.
const PASSED_ON: u8 = 2;

pub(crate) fn of(program: &Program, address: u64) -> Option<Arc<WideValues>> {
    found(program, address, PASSED_ON)
}

fn found(program: &Program, address: u64, passes: u8) -> Option<Arc<WideValues>> {
    let image = program.image();
    let function = image.functions.get(&address)?;
    if !matches!(image.isa, Isa::AArch64 | Isa::PowerPc64)
        || image.byte_order() == Some(object::Endianness::Big)
        || function.is_import_stub()
        || image.go_code(address)
        || pairs32::function_types(program, address).is_some()
    {
        return None;
    }
    program.facts().wide_values.get_or((address, passes), || {
        read(program, address, passes)
            .filter(|values| values.result.is_some() || !values.params.is_empty())
            .map(Arc::new)
    })
}

/// The low halves of the registers that pass vectors.
fn low_halves(convention: Convention) -> Vec<u16> {
    match convention.vector_arguments() {
        [] => convention.float_arguments().to_vec(),
        // The second doubleword is the low one.
        firsts => firsts.iter().map(|first| first + 1).collect(),
    }
}

pub(crate) fn upper_half(isa: Isa, low: u16) -> u16 {
    if isa.powerpc() { low - 1 } else { low + 1 }
}

/// Whether the slot holds part of a vector and never a scalar a call passes.
fn vector_alone(isa: Isa, register: u16) -> bool {
    use vlk_arch::arch::{powerpc, vector_half};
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
) -> Option<Vec<(u16, CType, TypeLayout)>> {
    let arguments = summary.arguments.as_ref()?;
    if summary.indirect_result || arguments.further.is_some() {
        return None;
    }
    let abi = image.platform_abi().ok()?;
    let general = abi.convention.arguments();
    let wide = |register: u16| {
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
            params.push((low, wide(low).cloned().unwrap_or_else(CType::vector)));
        }
    }
    let params = params.into_iter().map(|(register, ty)| {
        let layout = pairs32::value_layout(&ty, image.isa)?;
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
pub(crate) fn function_types(program: &Program, address: u64) -> Option<FunctionTypes> {
    let values = of(program, address)?;
    let image = program.image();
    let summary = super::summary(program, address);
    let params = parameters(image, &summary, &values)?;
    let ret = match (&values.result, summary.float_return, summary.returned) {
        (Some((_, ty)), ..) => Some(ty.clone()),
        (None, 4, _) => Some(CType::Named("float".to_owned())),
        (None, 8, _) => Some(CType::Named("double".to_owned())),
        (None, _, Returned::Nothing | Returned::Never) => None,
        _ => Some(CType::I64),
    };
    let ret = match ret {
        Some(ty) => {
            let layout = pairs32::value_layout(&ty, image.isa)?;
            Some((ty, layout))
        }
        None => None,
    };
    let params = params.into_iter().map(|(_, ty, layout)| (ty, Ok(layout)));
    Some(pairs32::undescribed(
        params.collect(),
        ret,
        image.platform_abi().ok()?,
    ))
}

/// The two halves of the vector register whose low one is `register`, as a call returns
/// them.
pub(crate) fn halves(isa: Isa, register: u16) -> Vec<CallOutput> {
    let half = |register| CallOutput {
        register,
        dest: vlk_ir::ir::RegRef {
            index: register,
            width: 64,
        },
    };
    vec![half(register), half(upper_half(isa, register))]
}

fn read(program: &Program, address: u64, passes: u8) -> Option<WideValues> {
    let image = program.image();
    let blocks = super::results::body(program, address)?;
    let convention = crate::lift::convention_of(program, address);
    let mut ir = super::summary::whole(image, address, &blocks);
    let mut calls = FxHashMap::default();
    for (block, body) in ir.blocks.iter_mut().enumerate() {
        for (position, stmt) in body.stmts.iter_mut().enumerate() {
            if let Some(values) = called(program, stmt, passes) {
                calls.insert((block, position), values);
            }
        }
    }
    let alone = |register| vector_alone(image.isa, register);
    let touched = |stmt: &Stmt| {
        matches!(&stmt.kind, StmtKind::Assign { dest, value, .. }
            if alone(dest.index)
                && (image.isa.powerpc() || !matches!(value, Expr::Const(..))))
            || stmt
                .operands()
                .into_iter()
                .any(|operand| vlk_ir::ir::visit::reads_any(operand, alone))
    };
    if calls.is_empty() && !ir.blocks.iter().flat_map(|block| &block.stmts).any(touched) {
        return None;
    }
    let lows = low_halves(convention);
    let first = *lows.first()?;
    let returned = vec![
        Expr::reg(first, 64),
        Expr::reg(upper_half(image.isa, first), 64),
    ];
    super::lifted::set_returns(&mut ir.blocks, &Expr::apply(Operation::Results, returned));
    let ssa = crate::ssa::build(&ir)?;
    let values = Values::of(&ssa, &calls);
    let used = values.used();
    let mut result = None;
    let mut taken = Taken {
        values: &values,
        arguments: &lows,
        params: BTreeMap::new(),
    };
    let integer = convention.arguments().first().copied();
    let unread = integer.filter(|register| {
        let entered = ssa.entry.get(register);
        entered.is_none_or(|value| !used.contains(value))
    });
    for (block, body) in ssa.ir.blocks.iter().enumerate() {
        for (position, stmt) in body.stmts.iter().enumerate() {
            match &stmt.kind {
                StmtKind::Ret { value, .. } => {
                    let Some((low, high)) = returned_halves(value) else {
                        continue;
                    };
                    if used.contains(&low) {
                        continue;
                    }
                    for (value, origin) in values.origins(high) {
                        if let Origin::Made(ty) = origin
                            && !used.contains(&value)
                        {
                            settle(result.get_or_insert_with(CType::vector), ty);
                        }
                    }
                }
                StmtKind::Assign { value, .. } if values.kept(value).is_some() => {}
                StmtKind::Store {
                    value: Expr::Reg { index, .. },
                    ..
                } => taken.at(*index, None, true),
                StmtKind::Call(Call {
                    args: Some(args), ..
                }) if let Some(passed) = calls.get(&(block, position)) => {
                    let StmtKind::Call(Call {
                        args: Some(registers),
                        ..
                    }) = &ir.blocks[block].stmts[position].kind
                    else {
                        continue;
                    };
                    for (arg, register) in args.iter().zip(registers) {
                        let wide = passed.params.iter().find(|(low, _)| {
                            matches!(register, Expr::Reg { index, .. }
                                if *index == upper_half(image.isa, *low))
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
    if let Some(ty) = &result {
        for stmt in ssa.ir.blocks.iter().flat_map(|block| &block.stmts) {
            if let StmtKind::Ret { value, .. } = &stmt.kind
                && let Some((_, high)) = returned_halves(value)
            {
                taken.at(high, Some(ty), false);
            }
        }
    }
    Some(WideValues {
        params: taken.params(),
        unread: unread.filter(|_| result.is_some()),
        result: result.map(|ty| (first, ty)),
    })
}

/// The values of 16 bytes a call passes and returns in vector registers. It reads no other
/// upper half, whatever else it passes; of the rest only the integers are kept.
fn called(program: &Program, stmt: &mut Stmt, passes: u8) -> Option<Arc<WideValues>> {
    let StmtKind::Call(Call {
        target,
        through,
        convention,
        args,
        outputs,
        ..
    }) = &mut stmt.kind
    else {
        return None;
    };
    let target = target.filter(|_| through.is_none());
    if let Some(signature) = target.and_then(|target| super::abi::composite_result(program, target))
    {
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
    passed.retain(|arg| {
        matches!(arg, Expr::Reg { index, .. }
            if general.contains(index) && Some(*index) != unread)
    });
    for (low, _) in values.iter().flat_map(|values| &values.params) {
        passed.extend([*low, upper_half(isa, *low)].map(|half| Expr::reg(half, 64)));
    }
    *args = Some(passed);
    if let Some((register, _)) = values.as_ref().and_then(|values| values.result.as_ref()) {
        *outputs = halves(isa, *register);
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
            [low, high] if !value.aggregate && low.class == Some(RegisterClass::Simd) => {
                let AbiLocation::Register(register) = low.location else {
                    return None;
                };
                // The two doubles of a pair are in two registers.
                (high.location == AbiLocation::Register(upper_half(isa, register)))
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
        result: abi
            .result
            .as_ref()
            .and_then(|value| wide(&signature.ret, value)),
        unread: None,
    })
}

fn returned_halves(value: &Expr) -> Option<(u16, u16)> {
    let Expr::Apply { args, .. } = value else {
        return None;
    };
    match args.as_slice() {
        [Expr::Reg { index: low, .. }, Expr::Reg { index: high, .. }] => Some((*low, *high)),
        _ => None,
    }
}

/// Only an operation on quads tells that a value is one.
fn settle(ty: &mut CType, shown: Option<&CType>) {
    if let Some(shown) = shown.filter(|shown| shown.is_quad()) {
        *ty = shown.clone();
    }
}

/// How a value comes to be.
enum Made<'a> {
    Computed(&'a Expr),
    Joined(&'a [u16]),
    /// By a call that returns one of this type.
    Returned(&'a CType),
}

enum Origin<'a> {
    /// The register held it as the function was called.
    Entry(u16),
    Made(Option<&'a CType>),
}

struct Values<'a> {
    ssa: &'a Ssa,
    entered: FxHashMap<u16, u16>,
    made: FxHashMap<u16, Made<'a>>,
}

impl<'a> Values<'a> {
    fn of(ssa: &'a Ssa, calls: &'a FxHashMap<(usize, usize), Arc<WideValues>>) -> Self {
        let mut made = FxHashMap::default();
        for phi in ssa.phis.iter().flatten() {
            made.insert(phi.value, Made::Joined(&phi.args));
        }
        for (block, body) in ssa.ir.blocks.iter().enumerate() {
            for (position, stmt) in body.stmts.iter().enumerate() {
                if let StmtKind::Assign { dest, value, .. } = &stmt.kind {
                    made.insert(dest.index, Made::Computed(value));
                }
                if let Some((register, ty)) = calls
                    .get(&(block, position))
                    .and_then(|values| values.result.as_ref())
                {
                    let halves = [*register, upper_half(ssa.ir.isa, *register)];
                    let outputs = stmt.call_outputs().iter();
                    made.extend(
                        outputs
                            .filter(|output| halves.contains(&output.register))
                            .map(|output| (output.dest.index, Made::Returned(ty))),
                    );
                }
            }
        }
        let entered = ssa.entry.iter();
        Self {
            ssa,
            entered: entered
                .map(|(register, value)| (*value, *register))
                .collect(),
            made,
        }
    }

    /// The values whose bits `expr` moves or masks, and whether it masks; none where it
    /// computes, or makes an upper half of anything else. Compilers mask whole registers
    /// for scalars too, as to change the sign of one.
    fn kept(&self, expr: &Expr) -> Option<(Vec<u16>, bool)> {
        match expr {
            Expr::Const(..) => Some((Vec::new(), false)),
            Expr::Reg { index, .. } => {
                let register = self.ssa.register_of(*index);
                (register >= vlk_ir::ir::TEMP_BASE || vector_alone(self.ssa.ir.isa, register))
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
    fn origins(&self, value: u16) -> Vec<(u16, Origin<'a>)> {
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
                Some(Made::Returned(ty)) => found.push((value, Origin::Made(Some(*ty)))),
                Some(Made::Computed(expr)) => match self.kept(expr) {
                    // On AArch64 a scalar leaves a zero.
                    Some((from, _)) if from.is_empty() && self.ssa.ir.isa.powerpc() => {
                        found.push((value, Origin::Made(None)));
                    }
                    Some((from, masks)) => {
                        pending.extend(from.into_iter().map(|value| (value, masked || masks)));
                    }
                    // What masks a value may be loaded before.
                    None if masked && matches!(expr, Expr::Load { .. }) => {}
                    None => found.push((value, Origin::Made(None))),
                },
            }
        }
        found
    }

    /// The values that serve more than what the function returns.
    fn used(&self) -> FxHashSet<u16> {
        let mut pending = Vec::new();
        for stmt in self.ssa.ir.blocks.iter().flat_map(|block| &block.stmts) {
            match &stmt.kind {
                StmtKind::Ret { .. } => {}
                StmtKind::Assign { value, .. } if self.kept(value).is_some() => {}
                _ => {
                    for operand in stmt.operands() {
                        for_each_expr_read(operand, &mut |value| pending.push(value));
                    }
                }
            }
        }
        let mut used = FxHashSet::default();
        while let Some(value) = pending.pop() {
            if !used.insert(value) {
                continue;
            }
            match self.made.get(&value) {
                Some(Made::Joined(args)) => pending.extend(*args),
                Some(Made::Computed(expr)) => {
                    pending.extend(self.kept(expr).into_iter().flat_map(|(from, _)| from));
                }
                Some(Made::Returned(_)) | None => {}
            }
        }
        used
    }
}

/// The argument registers whose upper half the function reads as its caller left it, or
/// either half where they pass no scalar: the type of each, and whether it only stores it.
struct Taken<'a> {
    values: &'a Values<'a>,
    /// The low halves of the argument registers.
    arguments: &'a [u16],
    params: BTreeMap<u16, (CType, bool)>,
}

impl Taken<'_> {
    fn at(&mut self, value: u16, ty: Option<&CType>, stored: bool) {
        for (_, origin) in self.values.origins(value) {
            let Origin::Entry(register) = origin else {
                continue;
            };
            let isa = self.values.ssa.ir.isa;
            let low = self.arguments.iter().find(|low| {
                upper_half(isa, **low) == register
                    || **low == register && vector_alone(isa, register)
            });
            if let Some(low) = low {
                let param = self.params.entry(*low).or_insert((CType::vector(), true));
                settle(&mut param.0, ty);
                param.1 &= stored;
            }
        }
    }

    /// A variadic function saves its registers up to the last one.
    fn params(self) -> Vec<(u16, CType)> {
        let last = self.arguments.last().and_then(|last| self.params.get(last));
        let saves = last.is_some_and(|(_, stored)| *stored);
        let params = self.params.into_iter();
        params
            .filter(|(_, (_, stored))| !(saves && *stored))
            .map(|(register, (ty, _))| (register, ty))
            .collect()
    }
}
