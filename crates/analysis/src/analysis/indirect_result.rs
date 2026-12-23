use vlk_ir::ir::frame::Frame;
use vlk_ir::ir::{BinOp, Call, Expr, FunctionIr, Stmt, StmtKind};
use vlk_program::program::Program;

use super::summary;

/// A function returning a structure too large for registers writes it
/// through a pointer its caller passes first and returns that pointer: the
/// first parameter is the result, no parameter of the source. The register
/// of that parameter, where there is one.
pub(super) fn name_indirect_result(ir: &mut FunctionIr) -> Option<u16> {
    use vlk_ir::ir::Expr;
    use vlk_types::types::Convention;
    if ir.declared_signature.is_some()
        || !matches!(ir.convention, Convention::SysV | Convention::Win64)
    {
        return None;
    }
    let first = ir.convention.arguments()[0];
    let param = ir.params.iter().position(|param| param.index == first)?;
    let based = |addr: &Expr| match addr {
        Expr::Reg { index, .. } => *index == first,
        Expr::Bin { lhs, rhs, .. } => {
            matches!(lhs.as_ref(), Expr::Reg { index, .. } if *index == first)
                && matches!(rhs.as_ref(), Expr::Const(..))
        }
        _ => false,
    };
    let stmts = || ir.blocks.iter().flat_map(|block| &block.stmts);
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
        ir.params[param].name = "result".to_owned();
        first
    })
}

/// Drops values `AArch64` code leaves in x8 that no path reads: a call reads x8 only
/// when its callee may return through memory.
pub(super) fn drop_unread_indirect_result(ir: &mut FunctionIr, program: &Program) {
    const INDIRECT: u16 = 8;
    if ir.isa != vlk_base::target::Isa::AArch64 {
        return;
    }
    let before = |stmt: &Stmt, after: bool| match &stmt.kind {
        _ if stmt
            .operands()
            .into_iter()
            .any(|expr| vlk_ir::ir::visit::count_register(expr, INDIRECT) > 0) =>
        {
            true
        }
        StmtKind::Call(Call {
            target: Some(target),
            args: Some(_),
            ..
        }) if !summary::summary(program, *target).indirect_result => {
            after && !stmt.call_clobbers().contains(&INDIRECT)
        }
        _ => {
            vlk_ir::ir::visit::statement_reads_register(stmt, INDIRECT)
                || (after && !vlk_ir::ir::visit::statement_writes_register(stmt, INDIRECT))
        }
    };
    let cfg = vlk_ir::ir::cfg::Cfg::of(ir);
    let out = |index: usize, live: &[bool]| {
        cfg.successors[index].iter().any(|next| live[*next])
            || vlk_ir::ir::cfg::opaque(&ir.blocks[index])
    };
    let live = vlk_ir::ir::cfg::backward(&cfg, &false, |index, entries, live| {
        let unwound = cfg.landing_pads(index).iter().any(|pad| entries[*pad]);
        *live = ir.blocks[index]
            .stmts
            .iter()
            .rev()
            .fold(out(index, entries), |after, stmt| {
                before(stmt, after) || unwound && matches!(&stmt.kind, StmtKind::Call(_))
            });
    });
    let outs: Vec<bool> = (0..ir.blocks.len())
        .map(|index| out(index, &live))
        .collect();
    for (block, mut after) in ir.blocks.iter_mut().zip(outs) {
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
type Derived = std::collections::BTreeMap<u16, Option<i64>>;

/// Where in the result memory `expr` points, when it is derived from its address.
fn origin(expr: &Expr, state: &Derived) -> Option<Option<i64>> {
    let (base, offset) = match expr {
        Expr::Reg { index, width: 64 } => return state.get(index).copied(),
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

fn contains_origin(expr: &Expr, state: &Derived) -> bool {
    vlk_ir::ir::visit::reads_any(expr, |register| state.contains_key(&register))
}

/// What a function returning a structure in memory its caller provides does
/// with that memory: the register the address arrives in, how many bytes
/// past it the function itself reads or writes, and the calls it passes the
/// address to, with the argument and the offset it passes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResultMemory {
    pub register: u16,
    pub extent: u64,
    pub passed: Vec<(u64, usize, i64)>,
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
    use vlk_ir::ir::cfg;
    if ir.isa != vlk_base::target::Isa::AArch64
        || !ir.stack_params.is_empty()
        || ir.variadic
        || ir.blocks.is_empty()
    {
        return None;
    }
    let register = ir.convention.indirect_result()?;
    if !ir.params.iter().any(|param| param.index == register) {
        return None;
    }
    let reloaded = read_from_register(ir, register);
    let ir = reloaded.as_ref().unwrap_or(ir);
    let mut analysis = cfg::analysis(
        |state: &mut Derived, _, stmt| derive(stmt, state),
        |known, other| {
            let before = known.clone();
            for (key, value) in other {
                known
                    .entry(*key)
                    .and_modify(|known| {
                        if known != value {
                            *known = None;
                        }
                    })
                    .or_insert(*value);
            }
            *known != before
        },
    );
    let entries = cfg::forward(
        &mut analysis,
        &ir.blocks,
        &cfg::Cfg::of(ir),
        [(0, Derived::from([(register, Some(0))]))],
    );
    let mut extent = 0u64;
    let mut passed = Vec::new();
    let mut reach = |offset: i64, bytes: u64| -> Option<()> {
        let end = u64::try_from(offset).ok()?.checked_add(bytes)?;
        extent = extent.max(end);
        Some(())
    };
    for (block, entry) in ir.blocks.iter().zip(&entries) {
        let Some(mut state) = entry.clone() else {
            continue;
        };
        for stmt in &block.stmts {
            match &stmt.kind {
                StmtKind::Unsupported { .. }
                | StmtKind::BrIndirect { .. }
                | StmtKind::Machine { .. }
                    if !state.is_empty() =>
                {
                    return None;
                }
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
                StmtKind::Call(Call {
                    target,
                    args: Some(args),
                    ..
                }) => {
                    for (position, arg) in args.iter().enumerate() {
                        let Some(offset) = origin(arg, &state) else {
                            continue;
                        };
                        if let Some(offset) = offset {
                            if let Some(bytes) = written(stmt, position) {
                                reach(offset, bytes)?;
                            }
                            if let Some(target) = target {
                                passed.push((*target, position, offset));
                            }
                        }
                    }
                }
                _ => {}
            }
            for operand in stmt.operands() {
                loads(operand, &state, &mut reach)?;
            }
            derive(stmt, &mut state);
        }
    }
    Some(ResultMemory {
        register,
        extent,
        passed,
    })
}

/// `ir` without the frame slots that only ever hold `register`, read from the
/// register instead; None where it has none.
fn read_from_register(ir: &FunctionIr, register: u16) -> Option<FunctionIr> {
    fn reload(expr: &mut Expr, slots: &super::structures::FrameSlots, register: u16) {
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
    let slots = super::structures::FrameSlots::of(ir);
    if !slots.held.values().any(|held| *held == register)
        || ir
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .any(|stmt| vlk_ir::ir::visit::statement_writes_register(stmt, register))
    {
        return None;
    }
    let mut ir = ir.clone();
    for block in &mut ir.blocks {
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
/// registers where its arguments are unknown, may return it.
fn derive(stmt: &Stmt, state: &mut Derived) {
    let derived = match &stmt.kind {
        StmtKind::Assign { dest, value, .. } => match origin(value, state) {
            Some(offset) if dest.width == 64 => Some(vec![(dest.index, offset)]),
            _ if contains_origin(value, state) => Some(vec![(dest.index, None)]),
            _ => None,
        },
        StmtKind::Call(Call { args, through, .. })
            if through
                .iter()
                .chain(args.iter().flatten())
                .any(|arg| contains_origin(arg, state))
                || (args.is_none()
                    && stmt
                        .unnamed_call_reads()
                        .iter()
                        .any(|register| state.contains_key(register))) =>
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
        state.remove(&register);
    });
    state.extend(derived.into_iter().flatten());
}

/// The most bytes past the result address a caller reads after its calls
/// that `calls` picks, where it never writes them itself: those are the
/// callee's. The address is the last argument, a place in the caller's
/// frame; reads stop at the first byte the caller writes past `from`.
pub fn result_reads(ir: &FunctionIr, calls: &dyn Fn(&Stmt) -> bool, from: u64) -> u64 {
    let mut buffers = Vec::new();
    let mut stored: Vec<(i64, i64)> = Vec::new();
    let mut read: Vec<(i64, i64)> = Vec::new();
    Frame::of(ir).visit(&ir.blocks, |state, _, stmt| {
        if let StmtKind::Call(Call {
            args: Some(args), ..
        }) = &stmt.kind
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

/// The most callers whose reads size a result; past them only the callee's
/// own accesses do, the same in every request.
pub const READ_CALLERS: usize = 16;

/// Gives each function among `functions` that builds its result in memory
/// its caller passes in x8 that result as a structure returned by value,
/// and `root` the declarations of the callees among them it calls. The
/// structure spans what the callee and the callees it passes the memory on
/// to reach, and what every caller reads of it that it never writes itself.
pub fn settle(program: &Program, functions: &mut [crate::analysis::Analysis], root: u64) {
    let image = program.image();
    if image.isa != vlk_base::target::Isa::AArch64 {
        return;
    }
    let written = |stmt: &Stmt, position: usize| -> Option<u64> {
        let StmtKind::Call(Call {
            target: Some(target),
            args: Some(args),
            ..
        }) = &stmt.kind
        else {
            return None;
        };
        let (name, _) = crate::lift::pairs32::callee_name(image, *target)?;
        let buffer = vlk_prototypes::prototypes::effects::lookup(name)?
            .buffer
            .as_ref()?;
        if !buffer.arguments.contains(&position) {
            return None;
        }
        match args.get(buffer.size_argument) {
            Some(Expr::Const(size, _)) => Some(*size),
            _ => None,
        }
    };
    let mut memories: std::collections::BTreeMap<u64, ResultMemory> = functions
        .iter()
        // A declaration whose values cannot be placed tells nothing here.
        .filter(|analysis| {
            let declared = analysis.ir.declared_signature.as_ref();
            declared.is_none_or(|signature| signature.abi.is_err())
        })
        .filter_map(|analysis| Some((analysis.ir.addr, result_memory(&analysis.ir, &written)?)))
        .collect();
    let parameters: std::collections::BTreeMap<u64, usize> = functions
        .iter()
        .map(|analysis| (analysis.ir.addr, analysis.ir.params.len()))
        .collect();
    // The memory passed on as a callee's own result spans what the callee's does.
    for _ in 0..memories.len() {
        let extents: Vec<(u64, u64)> = memories
            .iter()
            .map(|(addr, memory)| {
                let reached = memory
                    .passed
                    .iter()
                    .filter_map(|&(target, position, offset)| {
                        let callee = memories.get(&target)?;
                        (position + 1 == parameters[&target])
                            .then(|| callee.extent.checked_add(u64::try_from(offset).ok()?))
                            .flatten()
                    })
                    .max()
                    .unwrap_or(0);
                (*addr, memory.extent.max(reached))
            })
            .collect();
        let mut changed = false;
        for (addr, extent) in extents {
            let memory = memories
                .get_mut(&addr)
                .expect("a function with result memory");
            changed |= memory.extent != extent;
            memory.extent = extent;
        }
        if !changed {
            break;
        }
    }
    let mut sizes = std::collections::BTreeMap::new();
    for (&addr, memory) in &memories {
        let callers = crate::analysis::results::callers(program, addr);
        let read = if callers.len() <= READ_CALLERS {
            functions
                .iter()
                .filter(|analysis| callers.contains(&analysis.ir.addr))
                .map(|analysis| {
                    result_reads(
                        &analysis.ir,
                        &|stmt| calls_with_result(stmt, addr, parameters[&addr]),
                        memory.extent,
                    )
                })
                .max()
                .unwrap_or(0)
        } else {
            0
        };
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
        let bytes = memory.extent.max(read).max(structure_end(layout));
        sizes.insert(
            addr,
            (bytes, returned_size(bytes, structure_alignment(layout))),
        );
    }
    for analysis in functions.iter_mut() {
        let ir = &mut analysis.ir;
        if let (Some(size), Some(memory)) = (sizes.get(&ir.addr), memories.get(&ir.addr)) {
            return_by_value(ir, memory.register, size.1);
        } else if let Some((register, ty)) = declared_memory_result(ir)
            && result_memory(ir, &written).is_some()
        {
            if let Some(param) = ir.params.iter_mut().find(|param| param.index == register) {
                param.ty = vlk_types::types::CType::pointer_to(ty.clone());
            }
            ir.ret_type = ty;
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
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
    {
        let StmtKind::Call(Call {
            target: Some(target),
            through: None,
            ..
        }) = &stmt.kind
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
            carried(&callee.structures, &name),
        ));
    }
    let ir = &mut functions[at].ir;
    for (target, signature, structures) in declarations {
        for structure in structures {
            if !ir
                .structures
                .iter()
                .any(|known| known.name == structure.name)
            {
                ir.structures.push(structure);
            }
        }
        ir.callee_mut(target).composite = Some(signature);
    }
}

/// The register and type of the structure a declaration returns in memory
/// its caller passes, where the declaration's own plan does not print it.
fn declared_memory_result(ir: &FunctionIr) -> Option<(u16, vlk_types::types::CType)> {
    let signature = ir.declared_signature.as_ref()?;
    let result = signature.abi.as_ref().ok()?.result.as_ref()?;
    let vlk_types::types::Passing::Indirect {
        pointer: vlk_types::types::AbiLocation::Register(register),
        returned_pointer: None,
    } = result.passing
    else {
        return None;
    };
    (result.aggregate
        && ir.convention.indirect_result() == Some(register)
        && !crate::passes::abi_plan::prints_declaration(ir))
    .then(|| (register, signature.ret.clone()))
}

/// Whether `stmt` calls `target` with the result address as its last
/// argument, which a call passes after the `count - 1` others.
fn calls_with_result(stmt: &Stmt, target: u64, count: usize) -> bool {
    matches!(&stmt.kind, StmtKind::Call(Call {
        target: Some(called),
        through: None,
        args: Some(args),
        ..
    }) if *called == target && args.len() == count)
}

/// The structure the result address points at.
fn result_structure(ir: &FunctionIr, register: u16) -> Option<&vlk_types::types::Structure> {
    let name = ir
        .params
        .iter()
        .find(|param| param.index == register)?
        .ty
        .pointee_struct()?;
    ir.structures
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
fn return_by_value(ir: &mut FunctionIr, register: u16, size: u64) {
    let name = result_structure(ir, register)
        .expect("a result structure")
        .name
        .clone();
    let structure = ir
        .structures
        .iter_mut()
        .find(|structure| structure.name == name)
        .expect("the result structure");
    if size > structure_end(structure).next_multiple_of(structure_alignment(structure)) {
        structure.size = Some(size);
    }
    ir.ret_type = vlk_types::types::CType::Named(format!("struct {name}"));
}

/// The declaration a caller gives `callee`: its parameters but the result
/// address, each in its register, and the structure it returns there.
fn declaration(
    callee: &FunctionIr,
    register: u16,
    (bytes, size): (u64, u64),
) -> vlk_types::types::DeclaredSignature {
    use vlk_types::types::{
        AbiLocation, AbiPiece, CType, Convention, DeclaredSignature, Passing, RegisterClass,
        SignatureAbi, ValueAbi,
    };
    let floats = callee.convention.float_arguments();
    let params: Vec<_> = callee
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
        ret: callee.ret_type.clone(),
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
