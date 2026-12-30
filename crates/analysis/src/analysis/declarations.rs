use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
use vlk_arch::arch::RegisterIndex;

use rustc_hash::FxHashMap;

use crate::analysis::Analysis;
use vlk_ir::ir::{Call, Expr, Select, Stmt, Unread};
use vlk_loader::loader::Image;
use vlk_program::program::Program;
use vlk_types::types::CType;

/// Gives the function at `root` among `functions` the conventions named for it and for the
/// functions it mentions, which are `mentioned`, and what the calls of `functions` tell of
/// their parameters.
pub fn recover(
    program: &Program,
    functions: &mut [Arc<Analysis>],
    root: u64,
    mentioned: &BTreeSet<u64>,
) {
    let image = program.image();
    let Some(at) = functions
        .iter()
        .position(|analysis| analysis.ir.addr == root)
    else {
        return;
    };
    let named: Vec<_> = std::iter::once(&root)
        .chain(mentioned)
        .filter_map(|target| Some((*target, crate::lift::named_convention(program, *target)?)))
        .collect();
    if !named.is_empty() {
        let ir = &mut Arc::make_mut(&mut functions[at]).ir;
        for (target, convention) in named {
            ir.callee_mut(target).convention = Some(convention);
        }
    }
    let mut targets = told_by_calls(image, functions, mentioned);
    if targets.is_empty() {
        return;
    }
    let available: BTreeSet<_> = functions.iter().map(|analysis| analysis.ir.addr).collect();
    let imports = import_arguments(program, functions, &available, mentioned);
    targets.retain(|target| {
        available.contains(target)
            && !image.go_code(*target)
            && crate::lift::transfers::callers(program, *target)
                .iter()
                .all(|address| available.contains(address))
            && !image
                .functions
                .get(target)
                .is_some_and(|function| function.is_import_stub())
    });
    let mut parameters: BTreeMap<u64, Vec<CType>> = BTreeMap::new();
    for analysis in functions.iter() {
        for stmt in analysis
            .ir
            .code
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
        {
            let Some(Call {
                target: Some(target),
                through: None,
                args: Some(args),
                ..
            }) = stmt.call()
            else {
                continue;
            };
            if !targets.contains(target) {
                continue;
            }
            let types = parameters.entry(*target).or_default();
            for (position, arg) in args.iter().enumerate() {
                let ty = unused_argument_type(image, analysis, arg);
                if let Some(previous) = types.get_mut(position) {
                    *previous = merge(previous, &ty);
                } else {
                    types.push(ty);
                }
            }
        }
    }
    let returns: BTreeMap<_, _> = functions
        .iter()
        .map(|analysis| (analysis.ir.addr, analysis.ir.declaration.ret_type.clone()))
        .collect();
    let unread: BTreeMap<u64, Unread> = parameters
        .into_iter()
        .filter_map(|(target, params)| {
            let ret = returns.get(&target)?.clone();
            Some((target, Unread { params, ret }))
        })
        .collect();
    let ir = &mut Arc::make_mut(&mut functions[at]).ir;
    for (target, types) in imports {
        ir.callee_mut(target).import_arguments = Some(types);
    }
    for (target, unread) in unread {
        ir.callee_mut(target).unread = Some(unread);
    }
}

/// The functions that `mentioned` names and nothing but their calls tells the parameters of.
pub(super) fn told_by_calls(
    image: &Image,
    functions: &[Arc<Analysis>],
    mentioned: &BTreeSet<u64>,
) -> BTreeSet<u64> {
    let mut found: BTreeSet<u64> = mentioned
        .iter()
        .copied()
        .filter(|target| unknown_import(image, *target))
        .collect();
    let bare = functions.iter().filter(|analysis| {
        let declaration = &analysis.ir.declaration;
        mentioned.contains(&analysis.ir.addr)
            && declaration.params.is_empty()
            && declaration.stack_params.is_empty()
            && !declaration.variadic
            && declaration.signature.is_none()
    });
    found.extend(bare.map(|analysis| analysis.ir.addr));
    found
}

pub fn unknown_import(image: &Image, target: u64) -> bool {
    if image.isa == vlk_base::target::Isa::I386 && image.format == vlk_base::target::Format::Pe {
        return false;
    }
    let Some(function) = image.functions.get(&target) else {
        return false;
    };
    function.is_import_stub()
        && function
            .name
            .as_ref()
            .is_some_and(|name| vlk_prototypes::prototypes::for_image(name, image).is_none())
}

fn import_arguments(
    program: &Program,
    functions: &[Arc<Analysis>],
    available: &BTreeSet<u64>,
    mentioned: &BTreeSet<u64>,
) -> BTreeMap<u64, Vec<CType>> {
    let image = program.image();
    let mut found: BTreeMap<u64, Option<Vec<CType>>> = BTreeMap::new();
    let mut seen: BTreeMap<u64, BTreeSet<u64>> = BTreeMap::new();
    for analysis in functions {
        // How many statements write each parameter, counted where a call of an import asks.
        let writes = std::cell::OnceCell::new();
        for stmt in analysis
            .ir
            .code
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
        {
            let Some(Call {
                target: Some(target),
                through: None,
                args,
                undecided,
                ..
            }) = stmt.call()
            else {
                continue;
            };
            if !mentioned.contains(target)
                || !unknown_import(image, *target)
                || analysis
                    .ir
                    .callee(*target)
                    .is_some_and(|callee| callee.float_bits.is_some())
                || !crate::lift::transfers::callers(program, *target)
                    .iter()
                    .all(|caller| available.contains(caller))
            {
                continue;
            }
            seen.entry(*target).or_default().insert(analysis.ir.addr);
            let writes = writes.get_or_init(|| parameter_writes(&analysis.ir));
            let types = args.as_ref().filter(|_| !undecided).and_then(|args| {
                args.iter()
                    .map(|arg| import_argument_type(image, analysis, arg, writes, Some(stmt)))
                    .collect()
            });
            found
                .entry(*target)
                .and_modify(|previous| {
                    if *previous != types {
                        *previous = None;
                    }
                })
                .or_insert(types);
        }
    }
    found
        .into_iter()
        .filter_map(|(target, types)| {
            let callers = crate::lift::transfers::callers(program, target);
            if !callers.iter().all(|caller| {
                seen.get(&target)
                    .is_some_and(|addresses| addresses.contains(caller))
            }) {
                return None;
            }
            types.map(|types| (target, types))
        })
        .collect()
}

/// How many statements of the function write the register of each parameter.
pub fn parameter_writes(ir: &vlk_ir::ir::FunctionIr) -> FxHashMap<RegisterIndex, usize> {
    let writes = |register| {
        let stmts = ir.code.blocks.iter().flat_map(|block| &block.stmts);
        stmts
            .filter(|stmt| vlk_ir::ir::visit::statement_writes_register(stmt, register))
            .count()
    };
    ir.declaration
        .params
        .iter()
        .map(|param| (param.index, writes(param.index)))
        .collect()
}

pub fn import_argument_type(
    image: &Image,
    analysis: &Analysis,
    arg: &Expr,
    writes: &FxHashMap<RegisterIndex, usize>,
    call: Option<&Stmt>,
) -> Option<CType> {
    let set = |register: RegisterIndex| {
        let own =
            call.is_some_and(|call| vlk_ir::ir::visit::statement_writes_register(call, register));
        writes.get(&register).copied().unwrap_or(0) > usize::from(own)
    };
    match arg {
        Expr::Const(..)
            if analysis.references.iter().any(|reference| {
                arg.place() == Some(reference.addr)
                    && reference.pointer.is_none()
                    && reference.text.is_some()
            }) =>
        {
            Some(CType::pointer_to(CType::Named("char".into())))
        }
        Expr::Const(value, _)
            if arg.place().is_none_or(|place| {
                image.section_at(place).is_none()
                    && !image.functions.contains_key(&place)
                    && !image.data_symbols.contains_key(&place)
                    && !image.imports.contains_key(&place)
            }) =>
        {
            let negative = *value >= 1 << 63 && value.wrapping_neg() <= 1 << 31;
            if *value <= i32::MAX as u64 {
                Some(CType::I32)
            } else if negative {
                // An `int` would leave the upper half unset.
                Some(if vlk_arch::arch::leaves_upper_half(image.isa) {
                    CType::I64
                } else {
                    CType::I32
                })
            } else if *value <= u32::MAX as u64 {
                Some(CType::U32)
            } else if *value <= i64::MAX as u64 {
                Some(CType::I64)
            } else {
                Some(CType::U64)
            }
        }
        Expr::Reg { index, width: 64 } if !set(*index) => analysis
            .ir
            .declaration
            .params
            .iter()
            .find(|param| param.index == *index)
            .and_then(|param| match &param.ty {
                CType::Int { bytes: 1 | 2, .. } => Some(CType::I32),
                CType::Int { bytes: 4 | 8, .. } => Some(param.ty.clone()),
                ty if ty.is_bool() => Some(CType::I32),
                CType::Pointer(inner)
                    if match inner.as_ref() {
                        CType::Void | CType::Int { .. } => true,
                        CType::Named(name) => {
                            matches!(name.as_str(), "char" | "const char" | "void" | "const void")
                        }
                        _ => false,
                    } =>
                {
                    Some(param.ty.clone())
                }
                _ => None,
            }),
        _ => None,
    }
}

fn unused_argument_type(image: &Image, analysis: &Analysis, value: &Expr) -> CType {
    let ir = &analysis.ir;
    if let Some(address) = value.place()
        && analysis.references.iter().any(|reference| {
            reference.addr == address && reference.pointer.is_none() && reference.text.is_some()
        })
    {
        return CType::pointer_to(CType::Named("const void".into()));
    }
    if let Some(address) = value.place() {
        if address != 0
            && image
                .functions
                .get(&address)
                .is_some_and(|function| function.name.is_some())
            || image.data_symbols.contains_key(&address)
            || image.imports.contains_key(&address)
        {
            return CType::pointer_to(CType::Named("const void".into()));
        }
        if image.section_at(address).is_some() {
            return CType::Named("_Bool".into());
        }
    }
    if let Expr::Reg { index, .. } = value {
        if *index == vlk_arch::arch::stack_pointer(ir.isa) {
            return CType::Named("_Bool".into());
        }
        if let Some(ty) = ir.types.value_types.get(index) {
            return ty.clone();
        }
        if let Some(param) = ir
            .declaration
            .params
            .iter()
            .find(|param| param.index == *index)
        {
            return param.ty.clone();
        }
        if ir.types.pointer_values.contains(index) {
            return CType::pointer_to(CType::Named("const void".into()));
        }
    }
    if let Expr::Bin {
        op: vlk_ir::ir::BinOp::Add | vlk_ir::ir::BinOp::Sub,
        lhs,
        ..
    } = value
    {
        let ty = unused_argument_type(image, analysis, lhs);
        if ty.is_pointer() {
            return CType::pointer_to(CType::Named("const void".into()));
        }
        if ty.is_bool() {
            return ty;
        }
    }
    if let Some(Select { then, els, .. }) = value.as_select() {
        return merge(
            &unused_argument_type(image, analysis, then),
            &unused_argument_type(image, analysis, els),
        );
    }
    CType::U64
}

pub fn merge(left: &CType, right: &CType) -> CType {
    if left.is_bool() || right.is_bool() {
        return CType::Named("_Bool".into());
    }
    if left == right {
        return left.clone();
    }
    if left.is_pointer() && right.is_pointer() {
        return CType::pointer_to(CType::Named("const void".into()));
    }
    if left.integer().is_some() && right.integer().is_some() {
        return CType::U64;
    }
    if !left.is_pointer() && !right.is_pointer() && (left.is_sse_float() || right.is_sse_float()) {
        return CType::Named("double".into());
    }
    // Boolean conversion accepts both pointers and arithmetic values. These
    // parameters are never read, so the conversion cannot change the body.
    CType::Named("_Bool".into())
}
