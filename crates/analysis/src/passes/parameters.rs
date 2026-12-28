//! A function that needs an argument after a call copies it to a callee-saved register
//! or spills it, and copies it back to pass it on. In the pseudo-C the parameter holds
//! its value all along, so those copies go.

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;

use entry_values::{Copy, EntryValues, State};
use vlk_ir::ir::{Call, CallOutput, Expr, FunctionIr, RegRef, Stmt, StmtKind, VARIABLE_BASE};

mod entry_values;

pub fn fold_saved_parameters(ir: &mut FunctionIr) {
    crate::observer::checked(
        "passes::parameters::drop_unused_parameter_outputs",
        ir,
        drop_unused_parameter_outputs,
    );
    let params = ir
        .declaration
        .params
        .iter()
        .map(|param| param.index)
        .collect();
    let mut values = None;
    if fold_parameter_copies(ir, &params, IntegerTypes::Exact, &mut values) {
        values = None;
    }
    let held = parameter_variables(ir).len();
    crate::observer::checked("passes::parameters::keep_entry_values", ir, |ir| {
        keep_entry_values(ir, values);
    });
    // A value computed from a parameter before a call may now be read where
    // it is used after the call.
    if parameter_variables(ir).len() > held {
        super::read_once::fold_values_read_once(ir);
    }
}

fn drop_unused_parameter_outputs(ir: &mut FunctionIr) {
    let params: FxHashSet<RegisterIndex> = ir
        .declaration
        .params
        .iter()
        .filter(|param| {
            param.ty.is_pointer() || param.ty.integer().is_some() || param.ty.precision().is_some()
        })
        .map(|param| param.index)
        .collect();
    if !ir.code.landing_pads.is_empty() || ir.code.blocks.iter().any(vlk_ir::ir::cfg::opaque) {
        return;
    }
    // An unused result in an argument register does not overwrite the C parameter.
    let in_place = |output: &CallOutput| {
        output.dest.width == 64
            && output.dest.index == output.register
            && params.contains(&output.dest.index)
    };
    let mut stmts = ir.code.blocks.iter().flat_map(|block| &block.stmts);
    if !stmts.any(|stmt| stmt.call_outputs().iter().any(in_place)) {
        return;
    }
    let liveness = vlk_ir::ir::cfg::Liveness::of(ir);
    for (index, block) in ir.code.blocks.iter_mut().enumerate() {
        let mut live = liveness.at_end(index);
        for (position, stmt) in block.stmts.iter_mut().enumerate().rev() {
            if let Some(Call { outputs, .. }) = stmt.call_mut() {
                outputs.retain(|output| !in_place(output) || live.contains(output.dest.index));
            }
            live.before(position, stmt);
        }
    }
}

#[derive(Clone, Copy)]
enum IntegerTypes {
    Exact,
    SameWidth,
}

/// Try copies with a different integer sign; the renderer checks conversion costs.
pub fn integer_copy_candidate(ir: &FunctionIr) -> Option<FunctionIr> {
    if ir
        .declaration
        .params
        .iter()
        .any(|param| param.ty.is_volatile())
    {
        return None;
    }
    let params: FxHashSet<RegisterIndex> = ir
        .declaration
        .params
        .iter()
        .filter_map(|param| {
            let (bits, signed) = param.ty.integer()?;
            ir.types
                .value_types
                .values()
                .any(|ty| ty.integer() == Some((bits, !signed)))
                .then_some(param.index)
        })
        .collect();
    if !copied(ir, &params) {
        return None;
    }
    let mut candidate = ir.clone();
    let before: usize = ir.code.blocks.iter().map(|block| block.stmts.len()).sum();
    if !fold_parameter_copies(&mut candidate, &params, IntegerTypes::SameWidth, &mut None) {
        return None;
    }
    let after: usize = candidate
        .code
        .blocks
        .iter()
        .map(|block| block.stmts.len())
        .sum();
    (after < before).then_some(candidate)
}

/// Reuse an integer parameter after its only read initializes a mutable copy.
pub fn mutable_copy_candidate(ir: &FunctionIr) -> Option<FunctionIr> {
    if !ir.code.landing_pads.is_empty()
        || ir.code.blocks.iter().any(vlk_ir::ir::cfg::opaque)
        || ir
            .code
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .any(|stmt| matches!(&stmt.kind, StmtKind::Call(_) | StmtKind::Machine { .. }))
    {
        return None;
    }
    let entry = ir.code.blocks.first()?;
    if vlk_ir::ir::cfg::Cfg::of(ir)
        .successors
        .iter()
        .any(|next| next.contains(&0))
    {
        return None;
    }
    let types = std::cell::OnceCell::new();
    let typed = |variable| {
        let types = types.get_or_init(|| crate::types::variables::types(ir));
        types.get(&variable)
    };
    for (position, stmt) in entry.stmts.iter().enumerate() {
        let StmtKind::Assign {
            dest,
            value: Expr::Reg {
                index: source,
                width,
            },
            ..
        } = &stmt.kind
        else {
            continue;
        };
        let Some(param) = ir
            .declaration
            .params
            .iter()
            .find(|param| param.index == *source)
        else {
            continue;
        };
        let Some((bits, _)) = param.ty.integer() else {
            continue;
        };
        if dest.index < VARIABLE_BASE
            || !matches!(bits, 32 | 64)
            || u32::from(dest.width) != bits
            || u32::from(*width) < bits
            || typed(dest.index)
                .and_then(|ty| ty.integer())
                .map(|(bits, _)| bits)
                != Some(bits)
            || typed(dest.index).is_some_and(vlk_types::types::CType::is_volatile)
            || param.ty.is_volatile()
            || param.ty.is_bool()
        {
            continue;
        }
        let mut valid = true;
        let mut modified = false;
        for (block, body) in ir.code.blocks.iter().enumerate() {
            for (at, stmt) in body.stmts.iter().enumerate() {
                if block == 0 && at == position {
                    continue;
                }
                let (writes, reads) = vlk_ir::ir::visit::statement_registers(stmt);
                modified |= writes.contains(&dest.index);
                if writes.contains(source)
                    || reads.contains(source)
                    || (block == 0
                        && at < position
                        && (writes.contains(&dest.index) || reads.contains(&dest.index)))
                    || (writes.contains(&dest.index)
                        && !matches!(&stmt.kind, StmtKind::Assign { dest: other, .. } if other.width == dest.width))
                {
                    valid = false;
                }
            }
        }
        if !valid || !modified {
            continue;
        }
        let mut candidate = ir.clone();
        let renamed = FxHashMap::from_iter([(dest.index, *source)]);
        crate::observer::checked(
            "passes::parameters::mutable_copy_candidate",
            &mut candidate,
            |candidate| {
                candidate.code.blocks[0].stmts.remove(position);
                for stmt in candidate
                    .code
                    .blocks
                    .iter_mut()
                    .flat_map(|block| &mut block.stmts)
                {
                    super::coalesce::rename(stmt, &renamed);
                }
            },
        );
        return Some(candidate);
    }
    None
}

/// Reads each copy of a parameter in `params` as the parameter, where every read of the
/// copy finds what the parameter was on entry, and drops the copies. Says whether there
/// was any; `values` are those of `ir` as it was given.
fn fold_parameter_copies(
    ir: &mut FunctionIr,
    params: &FxHashSet<RegisterIndex>,
    integer_types: IntegerTypes,
    values: &mut Option<EntryValues>,
) -> bool {
    let folded = crate::observer::checked("passes::parameters::fold_parameter_copies", ir, |ir| {
        fold_copies(ir, params, integer_types, values)
    });
    if folded {
        super::frame::drop_dead_frame_stores(ir);
        super::dce::dce(ir);
    }
    folded
}

fn fold_copies(
    ir: &mut FunctionIr,
    params: &FxHashSet<RegisterIndex>,
    integer_types: IntegerTypes,
    values: &mut Option<EntryValues>,
) -> bool {
    if !copied(ir, params) {
        return false;
    }
    let values = values.insert(EntryValues::of(ir));
    let mut copies = Copies::of(ir, values, params, integer_types);
    // A call may change the parameter's register, while the C parameter keeps its value.
    // A copy read where that may have happened reads a variable set from the register on
    // entry, which nothing else writes.
    let mut holders: FxHashMap<RegisterIndex, RegisterIndex> = parameter_variables(ir)
        .into_iter()
        .map(|(variable, param)| (param, variable))
        .collect();
    let mut added = Vec::new();
    let mut unused = ir.unused_variables();
    for param in copies.read_late() {
        if holders.contains_key(&param) {
            continue;
        }
        match unused.next().filter(|_| has_entry_variable(ir, param)) {
            Some(holder) => {
                holders.insert(param, holder);
                added.push((holder, param));
            }
            None => copies.forget(param),
        }
    }
    if copies.held.is_empty() {
        return false;
    }
    let folded: FxHashSet<RegisterIndex> =
        copies.held.values().map(|copied| copied.param).collect();
    holders.retain(|param, _| folded.contains(param));
    values.edit(&mut ir.code.blocks, |state, stmt| {
        // The entry variable's own assignment keeps reading the register.
        let defines_holder = matches!(&stmt.kind, StmtKind::Assign { dest, .. }
            if holders.values().any(|holder| *holder == dest.index));
        if !defines_holder {
            for expr in stmt.operands_mut() {
                copies.read_through(expr, state, &holders);
            }
        }
    });
    for block in &mut ir.code.blocks {
        block.stmts.retain(|stmt| match &stmt.kind {
            // The parameter's register only gets a copy back.
            StmtKind::Assign { dest, .. } => {
                !folded.contains(&dest.index) || copies.mixed.contains(&dest.index)
            }
            _ => true,
        });
    }
    for (holder, param) in added {
        set_on_entry(ir, holder, param);
    }
    true
}

/// Whether a register or memory is given what the register of a parameter in `params`
/// holds, as every copy of one starts.
fn copied(ir: &FunctionIr, params: &FxHashSet<RegisterIndex>) -> bool {
    let mut stmts = ir.code.blocks.iter().flat_map(|block| &block.stmts);
    stmts.any(|stmt| match &stmt.kind {
        StmtKind::Assign { value, .. } | StmtKind::Store { value, .. } => {
            let mut value = value;
            while let Expr::Bin { lhs, .. } = value {
                value = lhs;
            }
            matches!(value, Expr::Reg { index, .. } if params.contains(index))
        }
        _ => false,
    })
}

/// What a copy holds wherever the function reads it.
#[derive(Clone, Copy)]
struct Copied {
    param: RegisterIndex,
    /// Whether it is read where the parameter's register may hold something else.
    late: bool,
}

/// The registers and slots that each hold one parameter at all their reads.
struct Copies {
    held: FxHashMap<Copy, Copied>,
    /// The bits the type of each parameter has.
    bits: FxHashMap<RegisterIndex, u8>,
    /// The parameters whose register is read where it holds a copy put back on some ways only.
    mixed: FxHashSet<RegisterIndex>,
}

impl Copies {
    fn of(
        ir: &FunctionIr,
        values: &EntryValues,
        params: &FxHashSet<RegisterIndex>,
        integer_types: IntegerTypes,
    ) -> Self {
        let mut copies = Self {
            held: FxHashMap::default(),
            bits: ir
                .declaration
                .params
                .iter()
                .map(|param| {
                    (
                        param.index,
                        param.ty.integer().map_or(64, |(bits, _)| bits as u8),
                    )
                })
                .collect(),
            mixed: FxHashSet::default(),
        };
        let entry_held = parameter_variables(ir);
        let renamable = |index: RegisterIndex, param: RegisterIndex| {
            index >= VARIABLE_BASE
                && !entry_held.contains_key(&index)
                && ir.types.value_types.get(&index).is_none_or(|ty| {
                    let integer = ty.integer();
                    let parameter = ir
                        .declaration
                        .params
                        .iter()
                        .find(|held| held.index == param)
                        .and_then(|held| held.ty.integer());
                    integer.is_none()
                        || integer == parameter
                        || (matches!(integer_types, IntegerTypes::SameWidth)
                            && integer.map(|(bits, _)| bits) == parameter.map(|(bits, _)| bits)
                            && !ty.is_volatile()
                            && !ty.is_bool())
                })
        };
        let mut other: FxHashSet<Copy> = FxHashSet::default();
        let mut reassigned: FxHashSet<RegisterIndex> = FxHashSet::default();
        values.visit(&ir.code.blocks, |state, stmt| {
            for register in given(stmt) {
                let restored = matches!(&stmt.kind, StmtKind::Assign { value, .. }
                    if copies.whole(state, value).is_some_and(|param| param == register));
                if copies.bits.contains_key(&register) && !restored {
                    reassigned.insert(register);
                }
            }
            let mut named: FxHashSet<RegisterIndex> = FxHashSet::default();
            let mut reads: Vec<(Copy, Option<RegisterIndex>)> = Vec::new();
            for operand in stmt.operands() {
                each(operand, &mut |expr| {
                    if let Some((copy, _)) = state.read(expr) {
                        reads.push((copy, copies.whole_place(state, expr)));
                    }
                    if let Expr::Reg { index, .. } = expr {
                        if copies.bits.contains_key(index) && !copies.intact(state, *index) {
                            copies.mixed.insert(*index);
                        }
                        named.insert(*index);
                    }
                });
            }
            for (copy, param) in &reads {
                let param = param.filter(|param| {
                    params.contains(param)
                        && match copy {
                            Copy::Register(index) => renamable(*index, *param),
                            Copy::Slot(_) => true,
                        }
                });
                let Some(param) = param else {
                    other.insert(*copy);
                    continue;
                };
                let late = !copies.intact(state, param);
                let known = copies.held.entry(*copy).or_insert(Copied { param, late });
                known.late |= late;
                if known.param != param {
                    other.insert(*copy);
                }
            }
            // A statement may read a register no operand of it names.
            other.extend(
                vlk_ir::ir::visit::statement_reads(stmt)
                    .into_iter()
                    .filter(|register| !named.contains(register))
                    .map(Copy::Register),
            );
        });
        copies
            .held
            .retain(|copy, copied| !other.contains(copy) && !reassigned.contains(&copied.param));
        copies
    }

    /// The parameters a copy of which is read where their register may hold something
    /// else, in order.
    fn read_late(&self) -> std::collections::BTreeSet<RegisterIndex> {
        self.held
            .values()
            .filter(|copied| copied.late)
            .map(|copied| copied.param)
            .collect()
    }

    fn forget(&mut self, param: RegisterIndex) {
        self.held.retain(|_, copied| copied.param != param);
    }

    /// Whether the register of `param` still holds it.
    fn intact(&self, state: &State, param: RegisterIndex) -> bool {
        self.whole_place(state, &Expr::reg(param, 64)) == Some(param)
    }

    /// The parameter all bits of which the register or slot `expr` reads holds.
    fn whole_place(&self, state: &State, expr: &Expr) -> Option<RegisterIndex> {
        let held = state.read(expr)?.1?;
        (held.bits >= self.bits[&held.param]).then_some(held.param)
    }

    /// The parameter all bits of which `value` has.
    fn whole(&self, state: &State, value: &Expr) -> Option<RegisterIndex> {
        let held = state.value(value)?;
        (held.bits >= self.bits[&held.param]).then_some(held.param)
    }

    /// Reads the parameter in place of its copies in `expr`, and its entry variable in
    /// `holders`, where it has one, in place of the parameter too, so that it has one name.
    fn read_through(
        &self,
        expr: &mut Expr,
        state: &State,
        holders: &FxHashMap<RegisterIndex, RegisterIndex>,
    ) {
        each_mut(expr, &mut |expr| {
            let Some((copy, _)) = state.read(expr) else {
                return;
            };
            let holder = |param: RegisterIndex| holders.get(&param).copied().unwrap_or(param);
            if let Some(copied) = self.held.get(&copy) {
                read_as(expr, state, holder(copied.param));
            } else if let Expr::Reg { index, .. } = expr
                && holders.contains_key(index)
                && self.intact(state, *index)
            {
                *index = holder(*index);
            }
        });
    }
}

/// Reads `register` in `expr`, a read of a copy of what it holds.
fn read_as(expr: &mut Expr, state: &State, register: RegisterIndex) {
    let Some((_, Some(held))) = state.read(expr) else {
        return;
    };
    let (width, extended) = match expr {
        Expr::Reg { width, .. } => (*width, None),
        Expr::Load { width, signed, .. } => (*width * 8, (*signed && *width < 8).then_some(*width)),
        _ => return,
    };
    let read = Expr::reg(register, width.min(held.bits));
    *expr = match extended {
        Some(width) => Expr::SignExtend {
            value: Box::new(read),
            width,
        },
        None => read,
    };
}

/// Gives `see` `expr` and all it consists of.
fn each(expr: &Expr, see: &mut impl FnMut(&Expr)) {
    see(expr);
    for child in vlk_ir::ir::visit::children(expr) {
        each(child, see);
    }
}

fn each_mut(expr: &mut Expr, edit: &mut impl FnMut(&mut Expr)) {
    let before = std::mem::discriminant(expr);
    edit(expr);
    if std::mem::discriminant(expr) == before {
        for child in vlk_ir::ir::visit::children_mut(expr) {
            each_mut(child, edit);
        }
    }
}

/// A call or a write may change a parameter's register, while the C
/// parameter keeps its value. A variable set from the register before any
/// change and read where it may have happened reads it through a variable
/// set from the register on entry, which nothing else writes. `values` are those of `ir`,
/// where they are known.
fn keep_entry_values(ir: &mut FunctionIr, values: Option<EntryValues>) {
    let copied = |stmt: &Stmt, param: RegisterIndex| match &stmt.kind {
        StmtKind::Assign { dest, value } if dest.index >= VARIABLE_BASE => {
            vlk_ir::ir::visit::reads_register(value, param).then_some(dest.index)
        }
        _ => None,
    };
    let held = std::cell::LazyCell::new(|| parameter_variables(ir));
    let stmts = || ir.code.blocks.iter().flat_map(|block| &block.stmts);
    let mut params: Vec<RegisterIndex> = (ir.declaration.params.iter())
        .map(|param| param.index)
        .filter(|param| {
            stmts().any(|stmt| vlk_ir::ir::visit::statement_writes_register(stmt, *param))
                && !assigned(ir, *param)
                && !held.values().any(|held| held == param)
                && stmts().any(|stmt| copied(stmt, *param).is_some())
        })
        .collect();
    if params.is_empty() {
        return;
    }
    let values = values.unwrap_or_else(|| EntryValues::of(ir));
    let changed = |state: &State, param| state.register(param).is_none();
    let mut copies: FxHashMap<RegisterIndex, Vec<RegisterIndex>> = FxHashMap::default();
    values.visit(&ir.code.blocks, |state, stmt| {
        for param in params.iter().filter(|param| !changed(state, **param)) {
            if let Some(copy) = copied(stmt, *param) {
                copies.entry(copy).or_default().push(*param);
            }
        }
    });
    let mut read_late: FxHashSet<RegisterIndex> = FxHashSet::default();
    if !copies.is_empty() {
        values.visit(&ir.code.blocks, |state, stmt| {
            vlk_ir::ir::visit::for_each_read(stmt, |register| {
                let params = copies.get(&register).into_iter().flatten();
                read_late.extend(params.filter(|param| changed(state, **param)));
            });
        });
    }
    params.retain(|param| read_late.contains(param) && has_entry_variable(ir, *param));
    if params.is_empty() {
        return;
    }
    let holders: Vec<_> = (params.into_iter())
        .zip(ir.unused_variables())
        .map(|holder| (holder, FxHashMap::from_iter([holder])))
        .collect();
    values.edit(&mut ir.code.blocks, |state, stmt| {
        for ((param, _), renamed) in &holders {
            if !changed(state, *param) {
                for expr in stmt.operands_mut() {
                    vlk_ir::ir::visit::rename_registers(expr, renamed);
                }
            }
        }
    });
    for ((param, holder), _) in holders {
        set_on_entry(ir, holder, param);
    }
}

fn set_on_entry(ir: &mut FunctionIr, holder: RegisterIndex, param: RegisterIndex) {
    ir.code.variable_registers.insert(holder, param);
    if let Some(ty) = ir
        .declaration
        .params
        .iter()
        .find(|held| held.index == param)
        .map(|held| held.ty.held(ir.isa, ir.float_abi))
    {
        ir.types.value_types.insert(holder, ty);
    }
    ir.code.blocks[0].stmts.insert(
        0,
        Stmt::assign(
            vlk_ir::ir::RegRef {
                index: holder,
                width: 64,
            },
            Expr::reg(param, 64),
        ),
    );
}

/// The variables that hold a parameter's value for its whole life, each with
/// the parameter's register: one of the register, set from it in the entry
/// block before any call, write of a parameter register or other read of
/// that register, and written nowhere else, of a register nothing assigns.
/// The C parameter is that variable.
pub fn parameter_variables(ir: &FunctionIr) -> FxHashMap<RegisterIndex, RegisterIndex> {
    let mut variables = FxHashMap::default();
    let Some(entry) = ir.code.blocks.first() else {
        return variables;
    };
    // A register read before the variable is set is read as itself there.
    let mut read: FxHashSet<RegisterIndex> = FxHashSet::default();
    for stmt in &entry.stmts {
        if let StmtKind::Assign {
            dest,
            value: Expr::Reg { index, width: 64 },
            ..
        } = &stmt.kind
            && dest.width == 64
            && !read.contains(index)
            && ir.code.variable_registers.get(&dest.index) == Some(index)
            && ir
                .declaration
                .params
                .iter()
                .any(|param| param.index == *index)
            && !assigned(ir, *index)
            && ir
                .code
                .blocks
                .iter()
                .flat_map(|block| &block.stmts)
                .filter(|stmt| vlk_ir::ir::visit::statement_writes_register(stmt, dest.index))
                .count()
                == 1
        {
            variables.insert(dest.index, *index);
        } else if matches!(&stmt.kind, StmtKind::Call(_))
            || ir
                .declaration
                .params
                .iter()
                .any(|param| vlk_ir::ir::visit::statement_writes_register(stmt, param.index))
        {
            break;
        }
        read.extend(vlk_ir::ir::visit::statement_reads(stmt));
    }
    variables
}

/// The registers of `parameters` that some read finds without the value the
/// function is entered with: the body sets them, or reads them after a call
/// that may change them.
pub fn replaced(
    ir: &FunctionIr,
    parameters: &FxHashSet<RegisterIndex>,
) -> FxHashSet<RegisterIndex> {
    let mut found = FxHashSet::default();
    if parameters.is_empty() {
        return found;
    }
    let liveness = vlk_ir::ir::cfg::Liveness::of(ir);
    for (index, block) in ir.code.blocks.iter().enumerate() {
        let mut live = liveness.at_end(index);
        for (position, stmt) in block.stmts.iter().enumerate().rev() {
            for register in vlk_ir::ir::visit::statement_writes(stmt) {
                let unnamed = matches!(stmt.call(), Some(Call { outputs, .. })
                    if outputs.iter().all(|output| output.dest.index != register));
                if parameters.contains(&register) && (!unnamed || live.contains(register)) {
                    found.insert(register);
                }
            }
            live.before(position, stmt);
        }
    }
    found
}

/// Whether a statement gives `register` a value, as the C would show it: a
/// call that only may change it does not.
pub(super) fn assigned(ir: &FunctionIr, register: RegisterIndex) -> bool {
    ir.code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| given(stmt).any(|given| given == register))
}

/// The registers `stmt` gives a value, without those a call only may change.
fn given(stmt: &Stmt) -> impl Iterator<Item = RegisterIndex> {
    let (dests, results): (&[RegRef], &[CallOutput]) = match &stmt.kind {
        StmtKind::Assign { dest, .. } => (std::slice::from_ref(dest), &[]),
        StmtKind::Machine { outputs, .. } => (outputs, &[]),
        StmtKind::Call(call) => (&[], &call.outputs),
        _ => (&[], &[]),
    };
    let dests = dests.iter().map(|dest| dest.index);
    dests.chain(results.iter().map(|output| output.dest.index))
}

/// Whether a variable can have the entry value of `param`: an integer or a pointer, in a
/// function whose entry block runs once.
fn has_entry_variable(ir: &FunctionIr, param: RegisterIndex) -> bool {
    let scalar = ir
        .declaration
        .params
        .iter()
        .find(|held| held.index == param)
        .is_some_and(|held| held.ty.is_pointer() || held.ty.integer().is_some());
    scalar
        && ir
            .code
            .blocks
            .first()
            .is_some_and(|entry| vlk_ir::ir::cfg::Cfg::of(ir).entries(entry.start) == 0)
}

#[cfg(test)]
mod tests;
