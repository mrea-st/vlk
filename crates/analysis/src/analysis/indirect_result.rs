use std::sync::Arc;
use vlk_arch::arch::RegisterIndex;

use vlk_ir::ir::frame::Frame;
use vlk_ir::ir::{BinOp, Call, Expr, FunctionIr, Stmt, StmtKind};
use vlk_program::program::Program;

use super::summary;

/// A function returning a structure too large for registers writes it
/// through a pointer its caller passes first and returns that pointer: the
/// first parameter is the result, no parameter of the source. The register
/// of that parameter, where there is one.
pub(super) fn name_indirect_result(ir: &mut FunctionIr) -> Option<RegisterIndex> {
    use vlk_ir::ir::Expr;
    use vlk_types::types::Convention;
    if ir.declaration.signature.is_some()
        || !matches!(
            ir.declaration.convention,
            Convention::SysV | Convention::Win64
        )
    {
        return None;
    }
    let first = ir.declaration.convention.arguments()[0];
    let param = ir
        .declaration
        .params
        .iter()
        .position(|param| param.index == first)?;
    let based = |addr: &Expr| match addr {
        Expr::Reg { index, .. } => *index == first,
        Expr::Bin { lhs, rhs, .. } => {
            matches!(lhs.as_ref(), Expr::Reg { index, .. } if *index == first)
                && matches!(rhs.as_ref(), Expr::Const(..))
        }
        _ => false,
    };
    let stmts = || ir.code.blocks.iter().flat_map(|block| &block.stmts);
    let returns_it = stmts()
        .filter_map(|stmt| match &stmt.kind {
            StmtKind::Ret { value, .. } => Some(value),
            _ => None,
        })
        .all(|value| matches!(value, Expr::Reg { index, width: 64 } if *index == first));
    let writes_through =
        stmts().any(|stmt| matches!(&stmt.kind, StmtKind::Store { addr, .. } if based(addr)));
    let returns = stmts().any(|stmt| matches!(&stmt.kind, StmtKind::Ret { .. }));
    (returns && returns_it && writes_through).then(|| {
        ir.declaration.params[param].name = "result".to_owned();
        first
    })
}

/// Drops values `AArch64` code leaves in x8 that no path reads: a call reads x8 only
/// when its callee may return through memory, which no declared import does.
pub(super) fn drop_unread_indirect_result(ir: &mut FunctionIr, program: &Program) {
    const INDIRECT: RegisterIndex = 8;
    if ir.isa != vlk_base::target::Isa::AArch64 {
        return;
    }
    let declared = |through: &Expr| {
        crate::lift::import_called(program.image(), through)
            .is_some_and(|summary| summary.arguments.is_some())
    };
    let before = |stmt: &Stmt, after: bool| match &stmt.kind {
        _ if stmt
            .operands()
            .into_iter()
            .any(|expr| vlk_ir::ir::visit::count_register(expr, INDIRECT) > 0) =>
        {
            true
        }
        StmtKind::Call(call)
            if let Call {
                target: Some(target),
                args: Some(_),
                ..
            } = &**call
                && !summary::summary(program, *target).indirect_result =>
        {
            after && !stmt.call_clobbers().contains(INDIRECT)
        }
        StmtKind::Call(call)
            if let Call {
                target: None,
                through: Some(through),
                args: Some(_),
                ..
            } = &**call
                && declared(through) =>
        {
            after && !stmt.call_clobbers().contains(INDIRECT)
        }
        _ => {
            vlk_ir::ir::visit::statement_reads_register(stmt, INDIRECT)
                || (after && !vlk_ir::ir::visit::statement_writes_register(stmt, INDIRECT))
        }
    };
    let cfg = vlk_ir::ir::cfg::Cfg::of(ir);
    let out = |index: usize, live: &[bool]| {
        cfg.successors[index].iter().any(|next| live[*next])
            || vlk_ir::ir::cfg::opaque(&ir.code.blocks[index])
    };
    let live = vlk_ir::ir::cfg::backward(&cfg, &false, |index, entries, live| {
        let unwound = cfg.landing_pads(index).iter().any(|pad| entries[*pad]);
        *live = ir.code.blocks[index]
            .stmts
            .iter()
            .rev()
            .fold(out(index, entries), |after, stmt| {
                before(stmt, after) || unwound && matches!(&stmt.kind, StmtKind::Call(_))
            });
    });
    let outs: Vec<bool> = (0..ir.code.blocks.len())
        .map(|index| out(index, &live))
        .collect();
    for (block, mut after) in ir.code.blocks.iter_mut().zip(outs) {
        let mut dead = Vec::new();
        for (position, stmt) in block.stmts.iter().enumerate().rev() {
            if matches!(&stmt.kind, StmtKind::Assign { dest, .. } if dest.index == INDIRECT)
                && !after
            {
                dead.push(position);
            }
            after = before(stmt, after);
        }
        for position in dead {
            block.stmts.remove(position);
        }
    }
}

/// Where a function keeps the address of the result memory its caller
/// passes: offsets into that memory, or `None` past a value no constant
/// offset gives.
type Derived = super::sorted::Sorted<RegisterIndex, Option<i64>>;

/// Where in the result memory `expr` points, when it is derived from its address.
fn origin(expr: &Expr, state: &Derived) -> Option<Option<i64>> {
    let (base, offset) = match expr {
        Expr::Reg { index, width: 64 } => return state.get(*index),
        Expr::Bin { op, lhs, rhs, .. } => match (op, lhs.as_ref(), rhs.as_ref()) {
            (BinOp::Add, base, Expr::Const(by, _)) | (BinOp::Add, Expr::Const(by, _), base) => {
                (base, Some(*by as i64))
            }
            (BinOp::Sub, base, Expr::Const(by, _)) => (base, (*by as i64).checked_neg()),
            _ => return None,
        },
        _ => return None,
    };
    let start = origin(base, state)?;
    Some(
        start
            .zip(offset)
            .and_then(|(start, by)| start.checked_add(by)),
    )
}

/// Whether `expr` may hold the address. What it loads does not: the address
/// is never stored.
fn contains_origin(expr: &Expr, state: &Derived) -> bool {
    match expr {
        Expr::Load { .. } => false,
        Expr::Reg { index, .. } => state.get(*index).is_some(),
        _ => vlk_ir::ir::visit::children(expr)
            .into_iter()
            .any(|child| contains_origin(child, state)),
    }
}

/// What a function returning a structure in memory its caller provides does
/// with that memory: the register the address arrives in, how many bytes
/// past it the function itself or a library function it calls reads or writes,
/// and the other calls it passes the address to, with the argument and the
/// offset it passes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResultMemory {
    pub register: RegisterIndex,
    pub extent: u64,
    pub passed: Vec<(u64, usize, i64)>,
    /// Whether it also passes the address where the callee, the argument or
    /// the offset is not known.
    pub open: bool,
}

/// The result memory of `ir`, an `AArch64` function that takes the address
/// in x8, where the address never outlives the call: nothing derived from
/// it is stored to memory or returned, so the function can build its result
/// in an object of its own. `written` gives how many bytes past an argument
/// a call writes, where a library function's declaration tells.
pub fn result_memory(
    ir: &FunctionIr,
    written: &dyn Fn(&Stmt, usize) -> Option<u64>,
) -> Option<ResultMemory> {
    memory_through(ir, ir.declaration.convention.indirect_result()?, written)
}

/// The same for the memory whose address `ir` is given in `register`.
fn memory_through(
    ir: &FunctionIr,
    register: RegisterIndex,
    written: &dyn Fn(&Stmt, usize) -> Option<u64>,
) -> Option<ResultMemory> {
    use vlk_ir::ir::cfg;
    if ir.isa != vlk_base::target::Isa::AArch64
        || !ir.declaration.stack_params.is_empty()
        || ir.declaration.variadic
        || ir.code.blocks.is_empty()
    {
        return None;
    }
    if !ir
        .declaration
        .params
        .iter()
        .any(|param| param.index == register)
    {
        return None;
    }
    let reloaded = read_from_register(ir, register);
    let ir = reloaded.as_ref().unwrap_or(ir);
    let mut analysis = cfg::analysis(
        |state: &mut Derived, _, stmt| derive(ir, stmt, state),
        |known, other| {
            let mut changed = false;
            for (register, offset) in other.iter() {
                let joined = match known.get(register) {
                    Some(held) if held != offset => None,
                    _ => offset,
                };
                changed |= known.insert(register, joined) != Some(joined);
            }
            changed
        },
    );
    let entries = cfg::forward(
        &mut analysis,
        &ir.code.blocks,
        &cfg::Cfg::of(ir),
        [(0, Derived::from_iter([(register, Some(0))]))],
    );
    let mut extent = 0u64;
    let mut passed = Vec::new();
    let mut open = false;
    let mut reach = |offset: i64, bytes: u64| -> Option<()> {
        let end = u64::try_from(offset).ok()?.checked_add(bytes)?;
        extent = extent.max(end);
        Some(())
    };
    for (block, entry) in ir.code.blocks.iter().zip(&entries) {
        let Some(mut state) = entry.clone() else {
            continue;
        };
        for stmt in &block.stmts {
            if state.is_empty() {
                break;
            }
            match &stmt.kind {
                StmtKind::Unsupported { .. }
                | StmtKind::BrIndirect { .. }
                | StmtKind::Machine { .. } => return None,
                StmtKind::Store { value, .. } | StmtKind::Ret { value, .. }
                    if contains_origin(value, &state) =>
                {
                    return None;
                }
                StmtKind::Store { addr, width, .. } => {
                    if let Some(offset) = origin(addr, &state) {
                        reach(offset?, u64::from(*width))?;
                    }
                }
                StmtKind::Call(call)
                    if let Call {
                        target,
                        args: Some(args),
                        ..
                    } = &**call =>
                {
                    for (position, arg) in args.iter().enumerate() {
                        match (origin(arg, &state), written(stmt, position), target) {
                            (None, ..) => open |= contains_origin(arg, &state),
                            (Some(_), Some(0), _) => {}
                            (Some(Some(offset)), Some(bytes), _) => reach(offset, bytes)?,
                            (Some(Some(offset)), None, Some(target)) => {
                                passed.push((*target, position, offset));
                            }
                            (Some(_), ..) => open = true,
                        }
                    }
                }
                StmtKind::Call(call) if call.args.is_none() => {
                    open |= stmt
                        .unnamed_call_reads()
                        .any(|register| state.get(register).is_some());
                }
                _ => {}
            }
            for operand in stmt.operands() {
                loads(operand, &state, &mut reach)?;
            }
            derive(ir, stmt, &mut state);
        }
    }
    Some(ResultMemory {
        register,
        extent,
        passed,
        open,
    })
}

/// `ir` without the frame slots that only ever hold `register`, read from the
/// register instead; None where it has none.
fn read_from_register(ir: &FunctionIr, register: RegisterIndex) -> Option<FunctionIr> {
    fn reload(
        expr: &mut Expr,
        slots: &crate::types::declared_pointers::FrameSlots,
        register: RegisterIndex,
    ) {
        if slots
            .loaded(expr)
            .is_some_and(|slot| slots.held.get(&slot) == Some(&register))
        {
            *expr = Expr::reg(register, 64);
            return;
        }
        for child in vlk_ir::ir::visit::children_mut(expr) {
            reload(child, slots, register);
        }
    }
    let mut stmts = ir.code.blocks.iter().flat_map(|block| &block.stmts);
    let saved = stmts.clone().any(|stmt| {
        matches!(&stmt.kind, StmtKind::Store { value: Expr::Reg { index, .. }, .. }
            if *index == register)
    });
    if !saved || stmts.any(|stmt| vlk_ir::ir::visit::statement_writes_register(stmt, register)) {
        return None;
    }
    let slots = crate::types::declared_pointers::FrameSlots::of(ir);
    if !slots.held.values().any(|held| *held == register) {
        return None;
    }
    let mut ir = ir.clone();
    for block in &mut ir.code.blocks {
        block.stmts.retain(|stmt| {
            !matches!(&stmt.kind, StmtKind::Store { addr, .. }
                if slots
                    .places
                    .get(addr)
                    .is_some_and(|slot| slots.held.get(slot) == Some(&register)))
        });
        for operand in block.stmts.iter_mut().flat_map(Stmt::operands_mut) {
            reload(operand, &slots, register);
        }
    }
    Some(ir)
}

/// Reaches the bytes each load through the result memory reads.
fn loads(
    expr: &Expr,
    state: &Derived,
    reach: &mut impl FnMut(i64, u64) -> Option<()>,
) -> Option<()> {
    if let Expr::Load { addr, width, .. } = expr
        && let Some(offset) = origin(addr, state)
    {
        reach(offset?, u64::from(*width))?;
    }
    for child in vlk_ir::ir::visit::children(expr) {
        loads(child, state, reach)?;
    }
    Some(())
}

/// Carries what derives from the result address through `stmt`: a value
/// computed from it derives from it, and a call given it, among the argument
/// registers where its arguments are unknown, may return it. A callee given it for
/// its own result returns that result there, and nothing in a register.
fn derive(ir: &FunctionIr, stmt: &Stmt, state: &mut Derived) {
    if state.is_empty() {
        return;
    }
    let returnable = |call: &Call| {
        let result = usize::from(
            call.target
                .and_then(|target| ir.callee(target))
                .is_some_and(|callee| callee.result_address),
        );
        let args = call.args.as_deref().unwrap_or_default();
        call.through
            .iter()
            .chain(&args[..args.len().saturating_sub(result)])
            .any(|arg| contains_origin(arg, state))
    };
    let derived = match &stmt.kind {
        StmtKind::Assign { dest, value, .. } => match origin(value, state) {
            Some(offset) if dest.width == 64 => Some(vec![(dest.index, offset)]),
            _ if contains_origin(value, state) => Some(vec![(dest.index, None)]),
            _ => None,
        },
        StmtKind::Call(call)
            if returnable(call)
                || (call.args.is_none()
                    && stmt
                        .unnamed_call_reads()
                        .any(|register| state.get(register).is_some())) =>
        {
            Some(
                stmt.call_outputs()
                    .iter()
                    .map(|output| (output.dest.index, None))
                    .collect(),
            )
        }
        _ => None,
    };
    vlk_ir::ir::visit::for_each_write(stmt, |register| {
        state.remove(register);
    });
    state.extend(derived.into_iter().flatten());
}

/// The most bytes past the result address a caller reads after its calls
/// that `calls` picks, where it never writes them itself: those are the
/// callee's. The address is the last argument, a place in the caller's
/// frame; reads stop at the first byte the caller writes past `from`.
fn result_reads(ir: &FunctionIr, frame: &Frame, calls: &dyn Fn(&Stmt) -> bool, from: u64) -> u64 {
    let mut buffers = Vec::new();
    let mut stored: Vec<(i64, i64)> = Vec::new();
    let mut read: Vec<(i64, i64)> = Vec::new();
    frame.visit(&ir.code.blocks, |state, _, stmt| {
        if let Some(Call {
            args: Some(args), ..
        }) = stmt.call()
        {
            let result = args.len().checked_sub(1).filter(|_| calls(stmt));
            for (position, arg) in args.iter().enumerate() {
                let Some(start) = state.stack(arg) else {
                    continue;
                };
                if Some(position) == result {
                    buffers.push(start);
                } else {
                    // Memory another call is given may be written up to the frame's top.
                    stored.push((start, 0));
                }
            }
        }
        let bytes = |addr: &Expr, width: u8| {
            let start = state.stack(addr)?;
            Some((start, start.checked_add(i64::from(width))?))
        };
        if let StmtKind::Store { addr, width, .. } = &stmt.kind {
            stored.extend(bytes(addr, *width));
        }
        let loads = vlk_ir::ir::visit::statement_loads(stmt);
        read.extend(
            loads
                .into_iter()
                .filter_map(|(addr, width)| bytes(addr, width)),
        );
    });
    let mut most = 0;
    for start in buffers {
        let Some(base) = start.checked_add(i64::try_from(from).unwrap_or(i64::MAX)) else {
            continue;
        };
        let limit = stored
            .iter()
            .filter(|(_, end)| *end > base)
            .map(|(first, _)| (*first).max(base))
            .min()
            .unwrap_or(0)
            .min(0);
        for &(first, end) in &read {
            if first >= start
                && end <= limit
                && !stored.iter().any(|(low, high)| *low < end && first < *high)
            {
                most = most.max((end - start) as u64);
            }
        }
    }
    most
}

/// The most bytes the result of the calls that `calls` picks can take in the
/// frame of their function: those from its place to the next saved register, or
/// to the end of the frame. None where the function puts anything else there,
/// which could as well be a part of the result it sets itself.
fn result_room(ir: &FunctionIr, frame: &Frame, calls: &dyn Fn(&Stmt) -> bool) -> Option<u64> {
    fn unplaced(expr: &Expr, known: &dyn Fn(&Expr) -> bool) -> bool {
        !known(expr)
            && vlk_ir::ir::visit::children(expr)
                .into_iter()
                .any(|child| match expr {
                    Expr::Load { .. } => unplaced(child, known),
                    _ => known(child) || unplaced(child, known),
                })
    }
    let mut results = Vec::new();
    let mut others = Vec::new();
    let mut unknown = false;
    frame.visit(&ir.code.blocks, |state, _, stmt| {
        let known = |expr: &Expr| state.stack(expr).is_some();
        unknown |= stmt
            .operands()
            .into_iter()
            .any(|operand| unplaced(operand, &known));
        match &stmt.kind {
            StmtKind::Call(call) if let Some(args) = &call.args => {
                let result = args.len().checked_sub(1).filter(|_| calls(stmt));
                for (position, arg) in args.iter().enumerate() {
                    match state.stack(arg) {
                        Some(start) if Some(position) == result => results.push(start),
                        Some(start) => others.push(start),
                        None => unknown |= Some(position) == result,
                    }
                }
            }
            StmtKind::Store { addr, value, .. } => {
                others.extend(state.stack(addr));
                others.extend(state.stack(value));
            }
            StmtKind::Call(_)
            | StmtKind::Unsupported { .. }
            | StmtKind::Machine { .. }
            | StmtKind::BrIndirect { .. } => unknown = true,
            _ => {}
        }
    });
    if unknown {
        return None;
    }
    let rooms = results.iter().map(|start| {
        let saved = ir
            .frame
            .saved_slots
            .iter()
            .filter(|slot| *slot > start)
            .min();
        let end = saved.copied().unwrap_or(0);
        let free = !others.iter().any(|other| (start + 1..end).contains(other));
        free.then(|| u64::try_from(end.checked_sub(*start)?).ok())
            .flatten()
    });
    rooms.collect::<Option<Vec<u64>>>()?.into_iter().min()
}

/// The most callers whose reads size a result; past them only the callee's
/// own accesses do, the same in every request.
pub const READ_CALLERS: usize = 16;

/// How many bytes past the argument at `position` the library function `stmt`
/// calls writes, or reads and writes, where its declaration tells. One that
/// only reads them finds there what is written elsewhere.
fn written(image: &vlk_loader::loader::Image, stmt: &Stmt, position: usize) -> Option<u64> {
    let args = &stmt.call()?.args;
    if let Some((name, _)) = crate::lift::called(image, stmt)
        .and_then(|target| crate::conventions::runtime::callee_name(image, target))
        && let Some(effects) = vlk_prototypes::prototypes::effects::lookup(name)
        && let Some(buffer) = &effects.buffer
        && buffer.arguments.contains(&position)
        && let Some(Expr::Const(size, _)) = args.as_ref()?.get(buffer.size_argument)
    {
        return Some(*size);
    }
    let prototype = vlk_prototypes::prototypes::called(image, stmt)?;
    match prototype.params.get(position)? {
        vlk_types::types::CType::Pointer(pointee) if pointee.is_const() => Some(0),
        _ => None,
    }
}

/// What [`memory_through`] found for functions, by their address and the register.
pub(super) type Given = std::collections::BTreeMap<(u64, RegisterIndex), Option<ResultMemory>>;

/// The calls through which `ir` hands on the address it is given in
/// `register`: each callee, with the position of the argument.
pub(super) fn handed_on(
    program: &Program,
    ir: &FunctionIr,
    register: RegisterIndex,
    given: &mut Given,
) -> Vec<(u64, usize)> {
    let written = |stmt: &Stmt, position: usize| written(program.image(), stmt, position);
    let memory = given
        .entry((ir.addr, register))
        .or_insert_with(|| memory_through(ir, register, &written));
    let passed = memory.iter().flat_map(|memory| &memory.passed);
    passed
        .map(|&(target, position, _)| (target, position))
        .collect()
}

/// The result memory of each function of `asked`, and of those it hands the address on to
/// as their own, that is given one. It spans also what the callees reach that the address
/// is handed on to. That of a function that hands it to a callee whose accesses are not
/// known is open, and spans at least as much. `given` holds what is found of the `bodies`
/// already.
fn result_memories(
    bodies: &std::collections::BTreeMap<u64, &FunctionIr>,
    asked: impl IntoIterator<Item = u64>,
    mut given: Given,
    written: &dyn Fn(&Stmt, usize) -> Option<u64>,
) -> std::collections::BTreeMap<u64, ResultMemory> {
    use std::collections::BTreeMap;
    // The size a declaration gives the result it returns in memory.
    let declared = |ir: &FunctionIr| {
        let signature = ir.declaration.signature.as_ref()?;
        let result = signature.abi.as_ref().ok()?.result.as_ref();
        Some(result.map_or(0, |result| result.size))
    };
    let handed = |&(target, position, _): &(u64, usize, i64)| {
        let param = bodies.get(&target)?.declaration.params.get(position)?;
        Some((target, param.index))
    };
    let own = |addr: u64| {
        let ir = bodies.get(&addr).filter(|ir| declared(ir).is_none())?;
        Some((addr, ir.declaration.convention.indirect_result()?))
    };
    let mut found = Given::new();
    let mut pending: Vec<_> = asked.into_iter().filter_map(own).collect();
    while let Some(key @ (addr, register)) = pending.pop() {
        if found.contains_key(&key) {
            continue;
        }
        let memory = bodies.get(&addr).and_then(|ir| {
            let size = declared(ir)
                .filter(|_| ir.declaration.convention.indirect_result() == Some(register));
            match size {
                Some(extent) => Some(ResultMemory {
                    register,
                    extent,
                    passed: Vec::new(),
                    open: false,
                }),
                None => given
                    .remove(&key)
                    .unwrap_or_else(|| memory_through(ir, register, written)),
            }
        });
        let passed = memory.iter().flat_map(|memory| &memory.passed);
        pending.extend(passed.filter_map(handed));
        found.insert(key, memory);
    }
    let mut memories: BTreeMap<(u64, RegisterIndex), ResultMemory> = found
        .into_iter()
        .filter_map(|(key, memory)| Some((key, memory?)))
        .collect();
    loop {
        let unknown: Vec<(u64, RegisterIndex)> = memories
            .iter()
            .filter(|(_, memory)| {
                !memory.open
                    && memory.passed.iter().any(|passed| {
                        handed(passed)
                            .and_then(|key| memories.get(&key))
                            .is_none_or(|callee| callee.open)
                    })
            })
            .map(|(key, _)| *key)
            .collect();
        if unknown.is_empty() {
            break;
        }
        for key in unknown {
            memories.get_mut(&key).expect("a known memory").open = true;
        }
    }
    for _ in 0..memories.len() {
        let extents: Vec<((u64, RegisterIndex), u64)> = memories
            .iter()
            .map(|(key, memory)| {
                let reached = memory.passed.iter().filter_map(|passed| {
                    let callee = memories.get(&handed(passed)?)?;
                    callee.extent.checked_add(u64::try_from(passed.2).ok()?)
                });
                (*key, reached.fold(memory.extent, u64::max))
            })
            .collect();
        let mut changed = false;
        for (key, extent) in extents {
            let memory = memories.get_mut(&key).expect("a known memory");
            changed |= memory.extent != extent;
            memory.extent = extent;
        }
        if !changed {
            break;
        }
    }
    memories.retain(|key, _| own(key.0) == Some(*key));
    let memories = memories.into_iter();
    memories.map(|((addr, _), memory)| (addr, memory)).collect()
}

/// Gives each function of `memories` that leaves its result to a callee the structure
/// that callee returns.
fn lend_structures(
    functions: &mut [Arc<crate::analysis::Analysis>],
    memories: &std::collections::BTreeMap<u64, ResultMemory>,
) {
    use vlk_types::types::CType;
    let known = |ir: &FunctionIr, register: RegisterIndex| {
        result_structure(ir, register)
            .filter(|structure| !structure.fields.is_empty())
            .map(|structure| structure.name.clone())
    };
    loop {
        let lent: Vec<(usize, u64, RegisterIndex, String)> = functions
            .iter()
            .enumerate()
            .filter_map(|(at, analysis)| {
                let memory = memories.get(&analysis.ir.addr)?;
                if known(&analysis.ir, memory.register).is_some() {
                    return None;
                }
                memory
                    .passed
                    .iter()
                    .find_map(|&(target, position, offset)| {
                        let callee = &functions
                            .iter()
                            .find(|analysis| analysis.ir.addr == target)?
                            .ir;
                        let register = memories.get(&target)?.register;
                        let whole = offset == 0
                            && callee.declaration.params.get(position)?.index == register;
                        let name = known(callee, register).filter(|_| whole)?;
                        Some((at, target, memory.register, name))
                    })
            })
            .collect();
        if lent.is_empty() {
            return;
        }
        for (at, target, register, name) in lent {
            let callee = &functions
                .iter()
                .find(|analysis| analysis.ir.addr == target)
                .expect("a callee with a structure")
                .ir;
            let structures = carried(&callee.types.structures, &name);
            let shared: Vec<String> = structures
                .iter()
                .map(|structure| structure.name.clone())
                .filter(|name| callee.types.shared_structures.contains(name))
                .collect();
            let ir = &mut Arc::make_mut(&mut functions[at]).ir;
            for structure in structures {
                ir.types
                    .structures
                    .retain(|other| other.name != structure.name);
                ir.types.structures.push(vlk_types::types::Structure {
                    elements: Vec::new(),
                    ..structure
                });
            }
            ir.types.shared_structures.extend(shared);
            let result = ir
                .declaration
                .params
                .iter_mut()
                .find(|param| param.index == register);
            result.expect("the result address").ty =
                CType::pointer_to(CType::Named(format!("struct {name}")));
        }
    }
}

/// Gives each function among `functions` that builds its result in memory
/// its caller passes in x8 that result as a structure returned by value,
/// and `root` the declarations of the callees among them it calls. The
/// structure spans what the callee and the callees it passes the memory on
/// to reach, and what every caller reads of it that it never writes itself.
/// Where the memory is passed to a callee of unknown accesses, it spans what
/// every caller has room for, and the address stays an argument if that is not
/// known either. `mentioned` are the functions `root` mentions; those among `functions` that
/// tell it nothing are left as they are. `given` holds what is found of the functions already.
pub(super) fn settle(
    program: &Program,
    functions: &mut [Arc<crate::analysis::Analysis>],
    root: u64,
    mentioned: &std::collections::BTreeSet<u64>,
    given: Given,
) {
    let image = program.image();
    if image.isa != vlk_base::target::Isa::AArch64 {
        return;
    }
    let written = |stmt: &Stmt, position: usize| written(image, stmt, position);
    let bodies: std::collections::BTreeMap<u64, &FunctionIr> = functions
        .iter()
        .map(|analysis| (analysis.ir.addr, &analysis.ir))
        .collect();
    let told = super::declarations::told_by_calls(image, functions, mentioned);
    let telling: std::collections::BTreeSet<u64> = bodies
        .values()
        .filter(|ir| {
            let address = ir.declaration.convention.indirect_result();
            let mut params = ir.declaration.params.iter();
            params.any(|param| Some(param.index) == address)
                && (mentioned.contains(&ir.addr)
                    || super::sharing::direct_callees(ir).any(|target| told.contains(&target)))
        })
        .map(|ir| ir.addr)
        .collect();
    let memories = result_memories(&bodies, telling.iter().copied(), given, &written);
    lend_structures(functions, &memories);
    let parameters: std::collections::BTreeMap<u64, usize> = functions
        .iter()
        .map(|analysis| (analysis.ir.addr, analysis.ir.declaration.params.len()))
        .collect();
    let mut frames = std::collections::BTreeMap::new();
    let mut sizes = std::collections::BTreeMap::new();
    for (&addr, memory) in memories.iter().filter(|(addr, _)| telling.contains(addr)) {
        let analysis = functions
            .iter()
            .find(|analysis| analysis.ir.addr == addr)
            .expect("a function with result memory");
        // A result none of whose fields is known reads no better as a value.
        let Some(layout) = result_structure(&analysis.ir, memory.register)
            .filter(|structure| !structure.fields.is_empty())
        else {
            continue;
        };
        let callers = crate::lift::transfers::callers(program, addr);
        let calls = |stmt: &Stmt| calls_with_result(stmt, addr, parameters[&addr]);
        let read = if callers.len() <= READ_CALLERS {
            functions
                .iter()
                .map(|analysis| &analysis.ir)
                .filter(|ir| callers.contains(&ir.addr))
                .filter(|ir| {
                    let mut stmts = ir.code.blocks.iter().flat_map(|block| &block.stmts);
                    stmts.any(calls)
                })
                .map(|ir| {
                    let frame = frames.entry(ir.addr).or_insert_with(|| Frame::of(ir));
                    result_reads(ir, frame, &calls, memory.extent)
                })
                .max()
                .unwrap_or(0)
        } else {
            0
        };
        let bytes = memory.extent.max(read).max(structure_end(layout));
        let alignment = structure_alignment(layout);
        let mut size = returned_size(bytes, alignment);
        if memory.open {
            if callers.is_empty() || callers.len() > READ_CALLERS {
                continue;
            }
            let rooms = callers.iter().map(|caller| {
                let ir = &functions.iter().find(|other| other.ir.addr == *caller)?.ir;
                let frame = frames.entry(*caller).or_insert_with(|| Frame::of(ir));
                result_room(ir, frame, &calls)
            });
            let Some(room) = rooms
                .collect::<Option<Vec<u64>>>()
                .and_then(|rooms| rooms.into_iter().min())
                .map(|room| room - room % alignment)
                .filter(|room| *room >= size)
            else {
                continue;
            };
            size = room;
        }
        sizes.insert(addr, (bytes, size));
    }
    for analysis in functions.iter_mut() {
        let addr = analysis.ir.addr;
        if !telling.contains(&addr) {
            continue;
        }
        if let (Some(size), Some(memory)) = (sizes.get(&addr), memories.get(&addr)) {
            return_by_value(&mut Arc::make_mut(analysis).ir, memory.register, size.1);
        } else if let Some((register, ty)) = declared_memory_result(&analysis.ir)
            && result_memory(&analysis.ir, &written).is_some()
        {
            let ir = &mut Arc::make_mut(analysis).ir;
            if let Some(param) = ir
                .declaration
                .params
                .iter_mut()
                .find(|param| param.index == register)
            {
                param.ty = vlk_types::types::CType::pointer_to(ty.clone());
            }
            ir.declaration.ret_type = ty;
        }
    }
    let Some(at) = functions
        .iter()
        .position(|analysis| analysis.ir.addr == root)
    else {
        return;
    };
    let mut declarations = Vec::new();
    for stmt in functions[at]
        .ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
    {
        let Some(Call {
            target: Some(target),
            through: None,
            ..
        }) = stmt.call()
        else {
            continue;
        };
        if !sizes.contains_key(target)
            || !calls_with_result(stmt, *target, parameters[target])
            || declarations.iter().any(|(known, _, _)| known == target)
        {
            continue;
        }
        let callee = &functions
            .iter()
            .find(|analysis| analysis.ir.addr == *target)
            .expect("a sized callee")
            .ir;
        let register = memories[target].register;
        let Some(name) = result_structure(callee, register).map(|structure| structure.name.clone())
        else {
            continue;
        };
        declarations.push((
            *target,
            declaration(callee, register, sizes[target]),
            carried(&callee.types.structures, &name),
        ));
    }
    let ir = &mut Arc::make_mut(&mut functions[at]).ir;
    for (target, signature, structures) in declarations {
        for structure in structures {
            if !ir
                .types
                .structures
                .iter()
                .any(|known| known.name == structure.name)
            {
                ir.types.structures.push(structure);
            }
        }
        ir.callee_mut(target).composite = Some(signature);
    }
}

/// The register and type of the structure a declaration returns in memory
/// its caller passes, where the declaration's own plan does not print it.
fn declared_memory_result(ir: &FunctionIr) -> Option<(RegisterIndex, vlk_types::types::CType)> {
    let signature = ir.declaration.signature.as_ref()?;
    let result = signature.abi.as_ref().ok()?.result.as_ref()?;
    let vlk_types::types::Passing::Indirect {
        pointer: vlk_types::types::AbiLocation::Register(register),
        returned_pointer: None,
    } = result.passing
    else {
        return None;
    };
    (result.aggregate
        && ir.declaration.convention.indirect_result() == Some(register)
        && !crate::passes::abi_plan::prints_declaration(ir))
    .then(|| (register, signature.ret.clone()))
}

/// Whether `stmt` calls `target` with the result address as its last
/// argument, which a call passes after the `count - 1` others.
fn calls_with_result(stmt: &Stmt, target: u64, count: usize) -> bool {
    matches!(stmt.call(), Some(Call {
        target: Some(called),
        through: None,
        args: Some(args),
        ..
    }) if *called == target && args.len() == count)
}

/// The structure the result address points at.
fn result_structure(
    ir: &FunctionIr,
    register: RegisterIndex,
) -> Option<&vlk_types::types::Structure> {
    let name = ir
        .declaration
        .params
        .iter()
        .find(|param| param.index == register)?
        .ty
        .pointee_struct()?;
    ir.types
        .structures
        .iter()
        .find(|structure| structure.name == name)
}

/// The structure `name` of `structures` and those its arrays hold.
pub fn carried(
    structures: &[vlk_types::types::Structure],
    name: &str,
) -> Vec<vlk_types::types::Structure> {
    let mut found: Vec<vlk_types::types::Structure> = Vec::new();
    let mut pending = vec![name.to_owned()];
    while let Some(name) = pending.pop() {
        let Some(structure) = structures.iter().find(|structure| structure.name == name) else {
            continue;
        };
        if found.iter().any(|known| known.name == name) {
            continue;
        }
        for (_, ty) in &structure.fields {
            if let vlk_types::types::CType::Array(element) = ty
                && let vlk_types::types::CType::Named(inner) = element.as_ref()
                && let Some(inner) = inner.strip_prefix("struct ")
            {
                pending.push(inner.to_owned());
            }
        }
        found.push(structure.clone());
    }
    found
}

fn field_bytes(ty: &vlk_types::types::CType) -> u64 {
    use vlk_types::types::CType;
    match ty {
        CType::Pointer(_) => 8,
        _ => ty
            .integer()
            .map(|(bits, _)| u64::from(bits / 8))
            .or_else(|| {
                ty.precision()
                    .map(|precision| u64::from(precision.bits() / 8))
            })
            .unwrap_or(1),
    }
}

fn structure_end(structure: &vlk_types::types::Structure) -> u64 {
    structure
        .fields
        .iter()
        .map(|(offset, ty)| offset + field_bytes(ty))
        .max()
        .unwrap_or(0)
}

fn structure_alignment(structure: &vlk_types::types::Structure) -> u64 {
    structure
        .fields
        .iter()
        .map(|(_, ty)| field_bytes(ty).min(8))
        .filter(|bytes| bytes.is_power_of_two())
        .max()
        .unwrap_or(1)
}

/// The size of a structure that spans `bytes`, at `alignment`.
fn returned_size(bytes: u64, alignment: u64) -> u64 {
    // AAPCS64 returns a composite of at most 16 bytes in registers, so one
    // the caller passes memory for spans more, whatever its accesses reach.
    bytes.max(17).next_multiple_of(alignment)
}

/// Gives `ir` the structure its result address points at, spanning `size`
/// bytes, as the type it returns.
fn return_by_value(ir: &mut FunctionIr, register: RegisterIndex, size: u64) {
    use vlk_types::types::CType;
    let mut structure = result_structure(ir, register)
        .expect("a result structure")
        .clone();
    let known = structure.name.clone();
    if size > structure_end(&structure).next_multiple_of(structure_alignment(&structure)) {
        structure.size = Some(size);
        // Other functions share the structure without the padding.
        if ir.types.shared_structures.contains(&known) {
            structure.name = format!("{known}_{size:x}");
            let ty = CType::pointer_to(CType::Named(format!("struct {}", structure.name)));
            super::shared_structures::point_to(ir, |name| name == known, &ty);
        } else {
            ir.types.structures.retain(|other| other.name != known);
        }
        ir.types.structures.push(structure.clone());
    }
    ir.declaration.ret_type = CType::Named(format!("struct {}", structure.name));
}

/// The declaration a caller gives `callee`: its parameters but the result
/// address, each in its register, and the structure it returns there.
fn declaration(
    callee: &FunctionIr,
    register: RegisterIndex,
    (bytes, size): (u64, u64),
) -> vlk_types::types::DeclaredSignature {
    use vlk_types::types::{
        AbiLocation, AbiPiece, CType, Convention, DeclaredSignature, Passing, RegisterClass,
        SignatureAbi, ValueAbi,
    };
    let floats = callee.declaration.convention.float_arguments();
    let params: Vec<_> = callee
        .declaration
        .params
        .iter()
        .filter(|param| param.index != register)
        .collect();
    let alignment = result_structure(callee, register).map_or(1, structure_alignment);
    DeclaredSignature {
        params: params
            .iter()
            // A structure is named apart in each function's output, so its
            // pointer is passed as an untyped one.
            .map(|param| {
                let ty = if param.ty.pointee_struct().is_some() {
                    CType::pointer_to(CType::Void)
                } else {
                    param.ty.clone()
                };
                (param.name.clone(), ty)
            })
            .collect(),
        ret: callee.declaration.ret_type.clone(),
        variadic: false,
        abi: Ok(SignatureAbi {
            convention: Convention::Aapcs64,
            arguments: params
                .iter()
                .map(|param| ValueAbi {
                    aggregate: false,
                    size: 8,
                    alignment: 8,
                    defined_bits: vec![(0, 64)],
                    passing: Passing::Direct(vec![AbiPiece {
                        low: 0,
                        copy: None,
                        location: AbiLocation::Register(param.index),
                        object_offset: 0,
                        bytes: 8,
                        class: Some(if floats.contains(&param.index) {
                            RegisterClass::Simd
                        } else {
                            RegisterClass::Integer
                        }),
                    }]),
                })
                .collect(),
            result: Some(ValueAbi {
                aggregate: true,
                size,
                alignment,
                defined_bits: vec![(0, bytes * 8)],
                passing: Passing::Indirect {
                    pointer: AbiLocation::Register(register),
                    returned_pointer: None,
                },
            }),
        }),
    }
}

#[cfg(test)]
mod tests;
