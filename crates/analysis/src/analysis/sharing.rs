//! What the analyses of functions that call one another learn from each other: the types
//! of parameters and results, and the declarations of what none of them defines.

use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::BTreeSet;
use std::sync::Arc;

use vlk_ir::ir::{Call, Expr, Passed, StmtKind};
use vlk_program::program::Program;

use super::Analysis;

/// The most neighbors analysed for one function.
pub const NEIGHBORS: usize = 8;

/// The functions `analysis` calls or is called by that can tell it types, those with the
/// lowest addresses where there are more than [`NEIGHBORS`].
pub fn neighbors(program: &Program, analysis: &Analysis) -> Vec<u64> {
    let image = program.image();
    let addr = analysis.ir.addr;
    let ir = &analysis.ir;
    let pointer = |register| {
        ir.types.pointer_values.contains(&register)
            || ir
                .types
                .value_types
                .get(&register)
                .is_some_and(vlk_types::types::CType::is_pointer)
            || ir
                .declaration
                .params
                .iter()
                .any(|param| param.index == register && param.ty.is_pointer())
    };
    let mut neighbors = BTreeSet::new();
    let statements = ir.code.blocks.iter().flat_map(|block| &block.stmts);
    for stmt in statements {
        let Some(vlk_ir::ir::Call {
            target: Some(target),
            through: None,
            args: Some(args),
            outputs,
            ..
        }) = stmt.call()
        else {
            continue;
        };
        let Some(function) = image.functions.get(target) else {
            continue;
        };
        let mut pointer_arguments = false;
        let mut stack_arguments = false;
        for arg in args {
            let mut reads = rustc_hash::FxHashSet::default();
            vlk_ir::ir::visit::collect_reads(arg, &mut reads);
            stack_arguments |=
                !image.go_code(addr) && reads.contains(&vlk_arch::arch::stack_pointer(ir.isa));
            pointer_arguments |= reads.into_iter().any(pointer);
        }
        let pointer_dependency = pointer_arguments
            || outputs.iter().any(|output| pointer(output.dest.index))
            || (!image.go_code(*target)
                && super::summary::parameter_kinds(program, *target).pointers != 0);
        let defined = !image.go_code(*target) && !function.is_import_stub();
        if pointer_dependency
            || (stack_arguments || defined)
                && (!image.go_code(addr) && !ir.types.structures.is_empty()
                    || !image.go_code(*target)
                        && super::summary::needs_parameter_analysis(program, *target))
        {
            neighbors.insert(*target);
        }
    }
    if ir
        .declaration
        .params
        .iter()
        .any(|param| param.ty.is_pointer())
    {
        let callers = crate::lift::transfers::callers(program, addr);
        neighbors.extend(callers.iter());
    }
    neighbors.remove(&addr);
    neighbors.into_iter().take(NEIGHBORS).collect()
}

/// The types of the arguments a call of a definition passes, in the order it
/// passes them, and which of them each parameter takes.
#[derive(Clone, Debug, PartialEq)]
pub struct Placed {
    convention: vlk_types::types::Convention,
    types: Vec<vlk_types::types::CType>,
    order: Vec<Passed>,
    /// The structures the parameters are, and those within them.
    structures: Vec<vlk_types::types::Structure>,
    returns: vlk_types::types::CType,
    /// The positions of the pointers where the code alone declares the definition, whose
    /// calls have the rest of its declaration and nothing of the above.
    pointers: Vec<usize>,
}

/// The parameters of `ir` as its definition declares them, or None for a
/// definition whose calls take what it declares some other way. Its calls
/// list the arguments in that order already when `as_declared`.
fn placed_parameters(ir: &vlk_ir::ir::FunctionIr, as_declared: bool) -> Option<Placed> {
    if ir.declaration.variadic
        || matches!(
            ir.declaration.convention,
            vlk_types::types::Convention::GoAmd64
                | vlk_types::types::Convention::GoArm64
                | vlk_types::types::Convention::GoAbi0
                | vlk_types::types::Convention::GoAbi0Arm64
        )
        || ir.declaration.params.iter().any(|param| {
            !param.ty.is_pointer() && param.ty.integer().is_none() && !param.ty.is_sse_float()
        })
    {
        return None;
    }
    // A definition that prints its declaration's aggregate parameters
    // takes them as the declaration says, not as recovered.
    if crate::passes::abi_plan::prints_declaration(ir) {
        return shown_pointers(ir);
    }
    // The parameters, each with where a call passes it: a call lists
    // the integer registers, then the stack, then the float registers,
    // then the registers outside the convention, then the address of a
    // result returned in memory.
    let integers = ir.declaration.convention.arguments();
    let floats = ir.declaration.convention.float_arguments();
    let word = vlk_arch::arch::pointer_bytes(ir.isa);
    let mut declared = Vec::new();
    let mut structures: Vec<vlk_types::types::Structure> = Vec::new();
    let mut registers = ir.declaration.params.iter();
    for position in 0..ir
        .declaration
        .params
        .len()
        .saturating_add(ir.declaration.stack_params.len())
    {
        if let Some(param) = ir
            .declaration
            .stack_params
            .iter()
            .find(|param| param.position == position)
        {
            let carried = match &param.ty {
                vlk_types::types::CType::Named(name) => name
                    .strip_prefix("struct ")
                    .map(|name| super::indirect_result::carried(&ir.types.structures, name))
                    .unwrap_or_default(),
                _ => Vec::new(),
            };
            let words = if carried.is_empty() {
                1
            } else {
                param.size.div_ceil(u64::from(word)) as usize
            };
            for structure in carried {
                if !structures.iter().any(|known| known.name == structure.name) {
                    structures.push(structure);
                }
            }
            declared.push(((1, position), param.ty.clone(), words));
        } else if let Some(param) = registers.next() {
            let place = integers
                .iter()
                .position(|register| *register == param.index)
                .map(|at| (0, at))
                .or_else(|| {
                    floats
                        .iter()
                        .position(|register| *register == param.index)
                        .map(|at| (2, at))
                })
                .unwrap_or_else(|| {
                    if ir.declaration.convention.indirect_result() == Some(param.index) {
                        (4, 0)
                    } else {
                        (3, param.index as usize)
                    }
                });
            declared.push((place, param.ty.clone(), 1));
        }
    }
    let mut passed: Vec<usize> = (0..declared.len()).collect();
    if !as_declared {
        passed.sort_by_key(|index| declared[*index].0);
    }
    let mut types = Vec::new();
    let mut order = vec![Passed::Argument(0); declared.len()];
    for index in passed {
        let (_, ty, words) = &declared[index];
        let first = types.len();
        if structures.iter().any(|structure| {
            matches!(ty, vlk_types::types::CType::Named(name)
                if name.strip_prefix("struct ") == Some(&structure.name))
        }) {
            types.extend(std::iter::repeat_n(
                vlk_types::types::CType::int(word, true),
                *words,
            ));
            order[index] = Passed::Structure(ty.clone(), first..types.len());
        } else {
            types.push(ty.clone());
            order[index] = Passed::Argument(first);
        }
    }
    Some(Placed {
        convention: ir.declaration.convention,
        types,
        order,
        structures,
        returns: ir.declaration.ret_type.clone(),
        pointers: Vec::new(),
    })
}

fn shown_pointers(ir: &vlk_ir::ir::FunctionIr) -> Option<Placed> {
    let abi = ir.declaration.signature.as_ref()?.abi.as_ref().ok()?;
    let arguments = abi.arguments.iter().enumerate();
    let pointers: Vec<usize> = arguments
        .filter(|(_, value)| {
            crate::passes::abi_plan::recovered_type(ir, value)
                .is_some_and(vlk_types::types::CType::is_pointer)
        })
        .map(|(position, _)| position)
        .collect();
    (!pointers.is_empty()).then(|| Placed {
        convention: ir.declaration.convention,
        types: Vec::new(),
        order: Vec::new(),
        structures: Vec::new(),
        returns: vlk_types::types::CType::Void,
        pointers,
    })
}

/// The functions that `ir` calls directly with known arguments.
pub fn calls(ir: &vlk_ir::ir::FunctionIr) -> impl Iterator<Item = u64> + '_ {
    ir.code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter_map(|stmt| match &stmt.kind {
            vlk_ir::ir::StmtKind::Call(call)
                if let vlk_ir::ir::Call {
                    target: Some(target),
                    through: None,
                    args: Some(_),
                    ..
                } = &**call =>
            {
                Some(*target)
            }
            _ => None,
        })
}

/// The functions `ir` calls whose definitions may declare how the calls pass arguments:
/// the imports of linkage stubs are declared elsewhere, and the metadata of Go types its own.
pub fn defined_callees(
    image: &vlk_loader::loader::Image,
    ir: &vlk_ir::ir::FunctionIr,
) -> BTreeSet<u64> {
    calls(ir)
        .filter(|target| {
            !image.go_code(*target)
                && image
                    .functions
                    .get(target)
                    .is_some_and(|function| !function.is_import_stub())
        })
        .collect()
}

/// The parameters of `ir`, a function of `program`, as [`placed_parameters`] gives them.
pub fn definition(program: &Program, ir: &vlk_ir::ir::FunctionIr) -> Option<Placed> {
    placed_parameters(
        ir,
        crate::analysis::word_calls::listed_as_declared(program, ir.addr),
    )
}

/// Whether [`definition`] gives the same for `ir` as made and after [`shared`], which
/// changes how a function is declared only where it takes the address of its result.
#[must_use]
pub fn declared_alone(ir: &vlk_ir::ir::FunctionIr) -> bool {
    let address = ir.declaration.convention.indirect_result();
    let mut params = ir.declaration.params.iter();
    ir.isa != vlk_base::target::Isa::AArch64 || !params.any(|param| Some(param.index) == address)
}

/// Types the calls `analysis` makes to the definitions of `placed`, and what they return.
pub fn apply(analysis: &mut Analysis, placed: &FxHashMap<u64, Placed>) {
    apply_parameters(analysis, placed);
    apply_returns(analysis, placed);
    apply_pointers(analysis, placed);
}

/// Gives the declarations that `analysis` calls definitions of `placed` with the pointers
/// those take. To what each points only the definition tells.
fn apply_pointers(analysis: &mut Analysis, placed: &FxHashMap<u64, Placed>) {
    use vlk_types::types::CType;
    let targets: BTreeSet<u64> = calls(&analysis.ir).collect();
    for target in targets {
        let Some(placed) = placed.get(&target) else {
            continue;
        };
        if placed.pointers.is_empty() {
            continue;
        }
        let callee = analysis.ir.callee_mut(target);
        if let Some(signature) = &mut callee.composite {
            callee.shown_pointers = true;
            for position in &placed.pointers {
                if let Some((_, ty)) = signature.params.get_mut(*position) {
                    *ty = CType::pointer_to(CType::Void);
                }
            }
        }
    }
}

fn apply_parameters(analysis: &mut Analysis, parameters: &FxHashMap<u64, Placed>) {
    let ir = &mut analysis.ir;
    for (target, placed) in passing(ir, parameters) {
        let plain = placed
            .order
            .iter()
            .enumerate()
            .all(|(index, passed)| *passed == Passed::Argument(index));
        let callee = ir.callee_mut(target);
        callee.arguments = Some(placed.types.clone());
        callee.order = (!plain).then(|| placed.order.clone());
        if plain {
            continue;
        }
        for structure in &placed.structures {
            if !ir
                .types
                .structures
                .iter()
                .any(|known| known.name == structure.name)
            {
                ir.types.structures.push(structure.clone());
            }
        }
    }
}

/// Gives the calls `analysis` makes to the definitions of `placed` the type
/// those return, but for floats and structures, which the call has registers for.
fn apply_returns(analysis: &mut Analysis, placed: &FxHashMap<u64, Placed>) {
    for (target, placed) in passing(&analysis.ir, placed) {
        if placed.returns == vlk_types::types::CType::Void
            || placed.returns.is_pointer()
            || placed.returns.integer().is_some()
        {
            analysis.ir.callee_mut(target).returns = Some(placed.returns.clone());
        }
    }
}

/// The definitions among `placed` that some call of `ir` passes what they declare, in the
/// order of the calls.
fn passing<'a>(
    ir: &vlk_ir::ir::FunctionIr,
    placed: &'a FxHashMap<u64, Placed>,
) -> Vec<(u64, &'a Placed)> {
    let mut seen = FxHashSet::default();
    ir.code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter_map(|stmt| match &stmt.kind {
            StmtKind::Call(call)
                if let Call {
                    target: Some(target),
                    through: None,
                    args: Some(args),
                    convention,
                    ..
                } = &**call =>
            {
                placed
                    .get(target)
                    .filter(|placed| {
                        *convention == placed.convention
                            && args.len() == placed.types.len()
                            && placed.pointers.is_empty()
                    })
                    .filter(|_| seen.insert(*target))
                    .map(|placed| (*target, placed))
            }
            _ => None,
        })
        .collect()
}

/// Shares with the calls that `root` makes to others of `functions` the parameter types a
/// call cannot pass without knowing them: promoted integers, floats, and the pointers the
/// debug information types, which a caller's buffer converts to only when the call knows its
/// type, and to every call the type its definition returns where that is no float or
/// structure, as a batch does.
/// A function `left_out` names shares nothing: a linkage stub, whose
/// import's own declaration types the calls, or a Go function, whose
/// parameters Go's own metadata types.
/// `as_declared` tells the functions whose calls list the arguments in the
/// order of the declaration.
pub fn share_parameters(
    functions: &mut [Arc<Analysis>],
    root: u64,
    left_out: &dyn Fn(u64) -> bool,
    as_declared: &dyn Fn(u64) -> bool,
) {
    let placed: FxHashMap<u64, Placed> = functions
        .iter()
        .filter(|analysis| !left_out(analysis.ir.addr))
        .filter_map(|analysis| {
            placed_parameters(&analysis.ir, as_declared(analysis.ir.addr))
                .map(|placed| (analysis.ir.addr, placed))
        })
        .collect();
    let parameters: FxHashMap<u64, Placed> = functions
        .iter()
        .filter_map(|analysis| {
            let declared_types = analysis.ir.declaration.signature.is_some();
            placed
                .get(&analysis.ir.addr)
                .filter(|placed| {
                    !placed.structures.is_empty()
                        || placed.types.iter().any(|ty| {
                            vlk_types::types::promoted_parameter(ty)
                                || ty.is_sse_float()
                                || (declared_types && ty.is_pointer())
                        })
                })
                .map(|placed| (analysis.ir.addr, placed.clone()))
        })
        .collect();
    let root = functions
        .iter_mut()
        .find(|analysis| analysis.ir.addr == root);
    if let Some(root) = root.map(Arc::make_mut) {
        apply_parameters(root, &parameters);
        apply_returns(root, &placed);
        apply_pointers(root, &placed);
    }
}

/// The functions that size the results `root` and its callees return in
/// memory the caller passes: the callees that take such memory, those they
/// pass it on to, and the callers of each. `given` gathers what is found of `functions`.
fn result_dependencies(
    program: &Program,
    functions: &[Arc<Analysis>],
    root: u64,
    given: &mut super::indirect_result::Given,
) -> Vec<u64> {
    let image = program.image();
    if image.isa != vlk_base::target::Isa::AArch64 || image.go_code(root) {
        return Vec::new();
    }
    let takes = |target: u64| {
        image.functions.contains_key(&target)
            && !image.go_code(target)
            && super::summary::summary(program, target).indirect_result
    };
    let body = |addr: u64| {
        functions
            .iter()
            .find(|analysis| analysis.ir.addr == addr)
            .map(|analysis| &analysis.ir)
    };
    let direct: Vec<u64> = body(root)
        .into_iter()
        .flat_map(calls)
        .filter(|target| takes(*target))
        .collect();
    let mut wanted = direct.clone();
    for addr in std::iter::once(root).chain(direct) {
        if takes(addr) {
            let callers = crate::lift::transfers::callers(program, addr);
            if callers.len() <= super::indirect_result::READ_CALLERS {
                wanted.extend(callers.iter());
            }
        }
    }
    // A callee passes the memory on to callees of its own, as their result or
    // as the argument at a position.
    let mut chain: Vec<(u64, Option<usize>)> = vec![(root, None)];
    let mut seen = FxHashSet::default();
    while let Some((addr, position)) = chain.pop() {
        if !seen.insert((addr, position)) {
            continue;
        }
        let Some(ir) = body(addr) else {
            continue;
        };
        let register = match position {
            Some(position) => ir.declaration.params.get(position).map(|param| param.index),
            None => {
                chain.extend(
                    calls(ir)
                        .filter(|target| takes(*target))
                        .map(|target| (target, None)),
                );
                ir.declaration.convention.indirect_result()
            }
        };
        let handed = register
            .map(|register| super::indirect_result::handed_on(program, ir, register, given));
        chain.extend(
            handed
                .into_iter()
                .flatten()
                .filter_map(|(target, position)| {
                    let function = image.functions.get(&target)?;
                    (!function.is_import_stub() && !image.go_code(target))
                        .then_some((target, Some(position)))
                }),
        );
        wanted.extend(chain.iter().map(|(target, _)| *target));
    }
    wanted.sort_unstable();
    wanted.dedup();
    wanted
}

/// The analysis of `root` after it shared parameter types and declarations
/// with the functions around it. `other` gives the analysis of one of those,
/// or None for one to leave out. The analyses already hold the structures the
/// binary shares.
pub fn shared<E>(
    program: &Program,
    root: Arc<Analysis>,
    mut other: impl FnMut(u64) -> Result<Option<Arc<Analysis>>, E>,
) -> Result<Analysis, E> {
    let image = program.image();
    let addr = root.ir.addr;
    let mentioned = mentioned(image, &root.ir);
    let neighbors = neighbors(program, &root);
    let dependencies = dependencies(program, &root, &mentioned);
    let mut functions = vec![root];
    for neighbor in neighbors {
        functions.extend(other(neighbor)?);
    }
    functions.sort_by_key(|analysis| analysis.ir.addr);
    for address in dependencies {
        if functions.iter().any(|analysis| analysis.ir.addr == address) {
            continue;
        }
        functions.extend(other(address)?);
    }
    let mut asked = FxHashSet::default();
    let mut given = super::indirect_result::Given::new();
    loop {
        let wanted: Vec<u64> = result_dependencies(program, &functions, addr, &mut given)
            .into_iter()
            .filter(|address| asked.insert(*address))
            .collect();
        if wanted.is_empty() {
            break;
        }
        for address in wanted {
            if functions.iter().any(|analysis| analysis.ir.addr == address) {
                continue;
            }
            functions.extend(other(address)?);
        }
    }
    super::indirect_result::settle(program, &mut functions, addr, &mentioned, given);
    if let Some(root) = (functions.iter_mut()).find(|analysis| analysis.ir.addr == addr) {
        super::messages::return_structures(root);
        super::messages::end_lists(root, program.image());
    }
    share_parameters(
        &mut functions,
        addr,
        &|address| {
            image.go_code(address)
                || image
                    .functions
                    .get(&address)
                    .is_some_and(|function| function.is_import_stub())
        },
        &|address| crate::analysis::word_calls::listed_as_declared(program, address),
    );
    super::declarations::recover(program, &mut functions, addr, &mentioned);
    let root = functions
        .into_iter()
        .find(|analysis| analysis.ir.addr == addr);
    Ok(Arc::unwrap_or_clone(
        root.expect("root belongs to its neighborhood"),
    ))
}

pub(super) fn direct_callees(ir: &vlk_ir::ir::FunctionIr) -> impl Iterator<Item = u64> + '_ {
    ir.code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter_map(|stmt| match &stmt.kind {
            StmtKind::Call(call)
                if let Call {
                    target: Some(target),
                    through: None,
                    ..
                } = &**call =>
            {
                Some(*target)
            }
            _ => None,
        })
}

fn for_each_number(value: &Expr, see: &mut impl FnMut(u64)) {
    match value {
        Expr::Const(number, _) => see(*number),
        _ => vlk_ir::ir::visit::for_each_child(value, |child| for_each_number(child, see)),
    }
}

/// The functions `ir` is, calls directly or takes the address of.
pub fn mentioned(image: &vlk_loader::loader::Image, ir: &vlk_ir::ir::FunctionIr) -> BTreeSet<u64> {
    let mut found = BTreeSet::from([ir.addr]);
    found.extend(direct_callees(ir));
    let mut see = |address| {
        if image.functions.contains_key(&address) {
            found.insert(address);
        }
    };
    let stmts = ir.code.blocks.iter().flat_map(|block| &block.stmts);
    for operand in stmts.flat_map(vlk_ir::ir::Stmt::operands) {
        for_each_number(operand, &mut see);
    }
    found
}

/// The functions whose bodies tell the parameters of those `root` calls or names, which are
/// `mentioned`.
pub fn dependencies(
    program: &Program,
    root: &Analysis,
    mentioned: &BTreeSet<u64>,
) -> BTreeSet<u64> {
    let image = program.image();
    if image.go_code(root.ir.addr) {
        return BTreeSet::new();
    }
    let callees: BTreeSet<u64> = direct_callees(&root.ir).collect();
    let mut addresses = BTreeSet::new();
    for &target in mentioned {
        if image.go_code(target) {
            continue;
        }
        if super::declarations::unknown_import(image, target) {
            addresses.extend(few_callers(program, target));
            continue;
        }
        if target != root.ir.addr
            && callees.contains(&target)
            && super::summary::needs_parameter_analysis(program, target)
        {
            addresses.insert(target);
        }
        let summary = super::summary::summary(program, target);
        if summary.arguments.is_some_and(|arguments| !arguments.none())
            || !image.functions.contains_key(&target)
            || image.functions[&target].is_import_stub()
        {
            continue;
        }
        addresses.insert(target);
        addresses.extend(few_callers(program, target));
    }
    addresses
}

/// None when there are too many callers to analyse for one request: a declaration needs
/// all of them, and a function much of a large binary calls has thousands.
fn few_callers(program: &Program, target: u64) -> Vec<u64> {
    const MOST: usize = 16;
    let callers = crate::lift::transfers::callers(program, target);
    if callers.len() > MOST {
        return Vec::new();
    }
    callers.to_vec()
}
