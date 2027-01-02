//! The parameters that the signature has as integers and the code uses as pointers.

use std::cell::LazyCell;
use std::collections::{BTreeMap, BTreeSet};

use rustc_hash::FxHashMap;
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::cfg::{Cfg, analysis, forward};
use vlk_ir::ir::visit::{for_each_named_write, loads, low_word};
use vlk_ir::ir::{BinOp, Cond, Expr, FunctionIr, Stmt, StmtKind};
use vlk_types::types::CType;

use super::declared_pointers::parameter_loads;
use super::variables::{MixedAccess, base, only_offset, starts_far, types_of};

/// The registers that hold pointers where `value` is one: what it copies, adds to or chooses
/// between.
pub(crate) fn pointer_sources(value: &Expr) -> Vec<RegisterIndex> {
    let values = alternatives(value).into_iter();
    values.filter_map(pointed_from).collect()
}

fn alternatives(value: &Expr) -> Vec<&Expr> {
    let value = low_word(value);
    match value.as_select() {
        Some(select) => {
            let mut values = alternatives(&select.then);
            values.extend(alternatives(&select.els));
            values
        }
        None => vec![value],
    }
}

fn pointed_from(value: &Expr) -> Option<RegisterIndex> {
    base(value).filter(|_| !starts_far(value))
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Parameter {
    Register(RegisterIndex),
    Stack(usize),
}

/// Gives each parameter that is an integer as wide as a pointer the type of a pointer where
/// the code reaches memory through what it came with, or makes a pointer of it. `passed`
/// gives the arguments that a statement passes where a function takes a pointer, `in_data`
/// whether data of the image lies at an address.
pub(crate) fn type_parameters(
    ir: &mut FunctionIr,
    passed: &dyn Fn(&Stmt) -> Vec<&Expr>,
    in_data: &dyn Fn(u64) -> bool,
) {
    let pointer = vlk_arch::arch::pointer_bytes(ir.isa);
    let open = |ty: &CType| matches!(ty, CType::Int { bytes, .. } if *bytes == pointer);
    // One bit of the state for each.
    let registers: Vec<RegisterIndex> = (ir.declaration.params.iter())
        .filter(|param| open(&param.ty))
        .map(|param| param.index)
        .take(64)
        .collect();
    let mut on_stack = parameter_loads(ir);
    on_stack.retain(|_, at| open(&ir.declaration.stack_params[*at].ty));
    if registers.is_empty() && on_stack.is_empty() {
        return;
    }
    let found = pointers(ir, &registers, &on_stack, passed, in_data);
    for (parameter, ty) in found {
        match parameter {
            Parameter::Register(register) => {
                let mut params = ir.declaration.params.iter_mut();
                if let Some(param) = params.find(|param| param.index == register) {
                    param.ty = ty;
                }
            }
            Parameter::Stack(at) => ir.declaration.stack_params[at].ty = ty,
        }
    }
}

fn pointers(
    ir: &FunctionIr,
    registers: &[RegisterIndex],
    on_stack: &FxHashMap<&Expr, usize>,
    passed: &dyn Fn(&Stmt) -> Vec<&Expr>,
    in_data: &dyn Fn(u64) -> bool,
) -> BTreeMap<Parameter, CType> {
    let bit = |register| {
        let at = registers.iter().position(|known| *known == register);
        at.map_or(0, |at| 1u64 << at)
    };
    let mut assigned = 0;
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        for_each_named_write(stmt, |register| assigned |= bit(register));
    }
    let types = LazyCell::new(|| {
        let narrow = super::widths::registers_read_narrow(ir);
        let (held, mixed) = (ir.held_result(), MixedAccess::Untyped);
        types_of(ir, &narrow, held, mixed, |index| {
            vlk_ir::ir::is_temp(index) || bit(index) & !assigned != 0
        })
    });
    let pointer = |index: &RegisterIndex| {
        let known = types.get(index).filter(|ty| ty.is_pointer());
        known.or_else(|| ir.types.value_types.get(index).filter(|ty| ty.is_pointer()))
    };
    let mut found = Found {
        on_stack,
        in_data,
        types: BTreeMap::new(),
        added: BTreeSet::new(),
        bounded: BTreeSet::new(),
    };
    let mut step = analysis(
        |held: &mut u64, _, stmt: &Stmt| {
            for_each_named_write(stmt, |register| *held &= !bit(register))
        },
        |known: &mut u64, other: &u64| {
            let all = *known | *other;
            std::mem::replace(known, all) != all
        },
    );
    let cfg = Cfg::of(ir);
    let entries = forward(&mut step, &ir.code.blocks, &cfg, [(0, u64::MAX)]);
    for (block, held) in ir.code.blocks.iter().zip(entries) {
        let Some(mut held) = held else { continue };
        for stmt in &block.stmts {
            let holds = |register| held & bit(register) != 0;
            match &stmt.kind {
                StmtKind::Assign { dest, value } => {
                    if found.sources(value, &holds).next().is_some()
                        && let Some(ty) = pointer(&dest.index)
                    {
                        found.offer(value, Some(ty), &holds);
                    }
                }
                StmtKind::Store { addr, .. } => found.reach(addr, &holds),
                StmtKind::Brif { cond, lhs, rhs, .. } if !matches!(cond, Cond::Eq | Cond::Ne) => {
                    found.compare(lhs, rhs, &holds);
                    found.compare(rhs, lhs, &holds);
                }
                _ => {}
            }
            for operand in stmt.operands() {
                for (addr, _) in loads(operand) {
                    found.reach(addr, &holds);
                }
            }
            for argument in passed(stmt) {
                found.offer(argument, None, &holds);
            }
            for_each_named_write(stmt, |register| held &= !bit(register));
        }
    }
    let mut types = found.types;
    for register in registers {
        if bit(*register) & assigned == 0
            && let Some(ty) = pointer(register)
        {
            types.insert(Parameter::Register(*register), Some(ty.clone()));
        }
    }
    types.retain(|parameter, _| {
        let index = found.added.contains(parameter) && found.bounded.contains(parameter);
        !index
            && match parameter {
                Parameter::Register(register) => only_offset(ir, *register),
                Parameter::Stack(_) => true,
            }
    });
    let untyped = || CType::pointer_to(CType::Void);
    let types = types.into_iter();
    types
        .map(|(parameter, ty)| (parameter, ty.unwrap_or_else(untyped)))
        .collect()
}

struct Found<'a> {
    on_stack: &'a FxHashMap<&'a Expr, usize>,
    /// Whether data of the image lies at an address.
    in_data: &'a dyn Fn(u64) -> bool,
    /// None for a pointer to what is not known.
    types: BTreeMap<Parameter, Option<CType>>,
    /// Those that the code adds to what may be where a table is, and those it compares with
    /// a number for the order: with both, an index into the table.
    added: BTreeSet<Parameter>,
    bounded: BTreeSet<Parameter>,
}

impl Found<'_> {
    /// Notes the parameters that are pointers where `value` is one, to `ty` where it is known.
    fn offer(&mut self, value: &Expr, ty: Option<&CType>, holds: &dyn Fn(RegisterIndex) -> bool) {
        let sources: Vec<(bool, Parameter)> = self.sources(value, holds).collect();
        for (whole, parameter) in sources {
            let ty = ty.filter(|_| whole);
            let known = self.types.entry(parameter);
            known
                .and_modify(|known| match (&*known, ty) {
                    (None, Some(ty)) => *known = Some(ty.clone()),
                    (Some(one), Some(other)) if one != other => {
                        *known = Some(CType::pointer_to(CType::Void));
                    }
                    _ => {}
                })
                .or_insert_with(|| ty.cloned());
        }
    }

    /// Notes the parameters that memory is reached through at `addr`.
    fn reach(&mut self, addr: &Expr, holds: &dyn Fn(RegisterIndex) -> bool) {
        self.offer(addr, None, holds);
        if let Expr::Bin { rhs, .. } = low_word(addr)
            && matches!(**rhs, Expr::Const(place, _) if (self.in_data)(place))
        {
            let added: Vec<_> = self.sources(addr, holds).map(|(_, added)| added).collect();
            self.added.extend(added);
        }
    }

    fn compare(&mut self, value: &Expr, with: &Expr, holds: &dyn Fn(RegisterIndex) -> bool) {
        if matches!(with, Expr::Const(1.., _)) && !with.is_address() {
            let bounded: Vec<_> = (self.sources(value, holds))
                .filter_map(|(whole, bounded)| whole.then_some(bounded))
                .collect();
            self.bounded.extend(bounded);
        }
    }

    /// The parameters that are pointers where `value` is one, and whether it is all of each.
    fn sources<'b>(
        &'b self,
        value: &'b Expr,
        holds: &'b dyn Fn(RegisterIndex) -> bool,
    ) -> impl Iterator<Item = (bool, Parameter)> + 'b {
        alternatives(value).into_iter().filter_map(|value| {
            let whole = matches!(value, Expr::Reg { .. } | Expr::Load { .. });
            Some((whole, self.source(value, holds)?))
        })
    }

    fn source(&self, value: &Expr, holds: &dyn Fn(RegisterIndex) -> bool) -> Option<Parameter> {
        if let Some(register) = pointed_from(value) {
            return holds(register).then_some(Parameter::Register(register));
        }
        match value {
            Expr::Load { addr, .. } => self.on_stack.get(&**addr).copied().map(Parameter::Stack),
            Expr::Bin {
                op: BinOp::Add,
                lhs,
                rhs,
                ..
            } if matches!(**rhs, Expr::Const(..)) && !rhs.is_address() && !starts_far(value) => {
                self.source(low_word(lhs), holds)
            }
            _ => None,
        }
    }
}
