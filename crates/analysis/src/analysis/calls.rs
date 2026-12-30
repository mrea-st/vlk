//! The declarations debug information gives the callees of calls.

use rustc_hash::FxHashSet;
use std::collections::BTreeSet;
use std::sync::Arc;

use vlk_loader::loader::Image;
use vlk_loader::loader::dwarf::calls::{self as dwarf, Answer, CallUnit};
use vlk_program::program::{Program, Summary};
use vlk_types::types::calls::{
    CallDeclaration, CallMember, CallSource, FunctionSource, TypeSource,
};
use vlk_types::types::{AbiIssue, CType, Convention, DeclaredSignature, Definition, Param};

pub fn declaration(image: &Image, address: u64) -> Answer {
    let cell = {
        let mut addresses = image
            .call_declarations
            .addresses
            .lock()
            .expect("call declarations lock");
        addresses.entry(address).or_default().clone()
    };
    cell.get_or_init(|| resolve(image, address)).clone()
}

/// Declarations usable for direct calls and function addresses: nonvariadic,
/// with whole scalar parameters in the named arguments' order and a scalar
/// result in the first result register under the call's convention.
pub(crate) fn printable_signatures(
    program: &Program,
    ir: &vlk_ir::ir::FunctionIr,
) -> std::collections::BTreeMap<u64, DeclaredSignature> {
    let image = program.image();
    let mut found = std::collections::BTreeMap::new();
    let mut refused = FxHashSet::default();
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        let Some(vlk_ir::ir::Call {
            target: Some(target),
            through: None,
            convention,
            args,
            ..
        }) = stmt.call()
        else {
            continue;
        };
        if refused.contains(target) {
            continue;
        }
        let Ok(Some(declaration)) = declaration(image, *target) else {
            continue;
        };
        let signature = &declaration.signature;
        // A call of the function itself is printed with the types its
        // definition is printed with, when those are the declared ones.
        let compatible = *target != ir.addr
            || (ir.declaration.ret_type == signature.ret
                && ir.declaration.params.len() == signature.params.len()
                && ir
                    .declaration
                    .params
                    .iter()
                    .zip(&signature.params)
                    .all(|(param, (_, ty))| param.ty == *ty));
        if compatible
            && args
                .as_ref()
                .is_some_and(|args| args.len() == signature.params.len())
            && printable(signature, *convention)
            // A 32-bit declaration alone says nothing about the upper
            // return-register bits that the caller may still read.
            && (!signature.ret.integer().is_some_and(|(bits, _)| bits == 32)
                || super::summary::summary(program, *target).narrow_return)
        {
            found.insert(*target, signature.clone());
        } else {
            found.remove(target);
            refused.insert(*target);
        }
    }
    // An address of the same function needs the same prototype when
    // standalone outputs are combined.
    let mut pending: Vec<_> = ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .flat_map(vlk_ir::ir::Stmt::operands)
        .collect();
    while let Some(value) = pending.pop() {
        pending.extend(vlk_ir::ir::visit::children(value));
        let vlk_ir::ir::Expr::Const(target, _) = value else {
            continue;
        };
        if *target == 0
            || *target == ir.addr
            || found.contains_key(target)
            || refused.contains(target)
            || !image.functions.contains_key(target)
        {
            continue;
        }
        let Ok(Some(declaration)) = declaration(image, *target) else {
            continue;
        };
        if printable(
            &declaration.signature,
            crate::lift::convention_of(program, *target),
        ) {
            found.insert(*target, declaration.signature.clone());
        }
    }
    found
}

/// The parameters the function at `target` declares as pointers to void.
pub(crate) fn untyped_parameters(image: &Image, target: u64) -> BTreeSet<usize> {
    let Some(types) = vlk_loader::loader::dwarf::function_types(image, target)
        .filter(|types| !crate::conventions::declared::has_aggregate(types))
    else {
        return BTreeSet::new();
    };
    let untyped = |ty: &CType| matches!(ty.to_string().as_str(), "void *" | "const void *");
    types
        .params
        .iter()
        .enumerate()
        .filter(|(_, (_, ty))| ty.as_ref().is_some_and(untyped))
        .map(|(position, _)| position)
        .collect()
}

/// The parameters the function at `target` takes as 64-bit integers.
pub(crate) fn wide_parameters(
    program: &Program,
    target: u64,
    summary: &Summary,
) -> BTreeSet<usize> {
    if vlk_arch::arch::pointer_bytes(program.image().isa) != 8 {
        return BTreeSet::new();
    }
    let wide = super::summary::parameter_kinds(program, target).wide;
    // A variadic function saves the registers of its further
    // arguments whole, whatever they hold.
    let convention = crate::lift::convention_of(program, target);
    let named = match summary.arguments.as_ref() {
        Some(arguments) if arguments.counted(convention) != 0 => arguments.counted(convention),
        _ => 32,
    };
    (0..named)
        .filter(|position| wide >> position & 1 != 0)
        .collect()
}

/// The types of the parameters that the function of the program at `target` names
/// before the further arguments it takes, from the registers or words it takes them
/// in. None for another function.
pub(super) fn named_parameters(program: &Program, target: u64) -> Option<Vec<CType>> {
    program
        .facts()
        .named_parameters
        .get_or(target, || recover_named_parameters(program, target))
}

fn recover_named_parameters(program: &Program, target: u64) -> Option<Vec<CType>> {
    if !super::variadic::of_program(program, target) {
        return None;
    }
    // A value of two words is one argument of the call.
    if crate::lift::convention_of(program, target).splits_wide_arguments()
        && let Some(types) = vlk_loader::loader::dwarf::function_types(program.image(), target)
        && types.variadic
        && !crate::conventions::declared::has_aggregate(&types)
    {
        return types.params.iter().map(|(_, ty)| ty.clone()).collect();
    }
    let kinds = super::summary::parameter_kinds(program, target);
    let named = super::summary::counted(program, target);
    let has = |kind: u32, position: usize| position < 32 && kind >> position & 1 != 0;
    let mut types: Vec<CType> = (0..named)
        .map(|position| {
            if has(kinds.strings, position) {
                CType::pointer_to(CType::Named("char".to_owned()))
            } else if has(kinds.pointers, position) {
                CType::pointer_to(CType::Void)
            } else if has(kinds.wide, position) {
                CType::I64
            } else {
                CType::I32
            }
        })
        .collect();
    // What it hands on to a function that takes a pointer is one.
    let isa = program.image().isa;
    let lookup = |callee| super::summary::summary(program, callee);
    if let Some(blocks) = super::summary::body(program, target, &lookup) {
        let registers = crate::lift::convention_of(program, target).arguments();
        let mut params: Vec<Param> = registers
            .iter()
            .zip(&types)
            .map(|(register, ty)| {
                let whole = CType::int(vlk_arch::arch::pointer_bytes(isa), true);
                let ty = if ty.is_pointer() { ty.clone() } else { whole };
                Param::new(*register, "", ty)
            })
            .collect();
        super::signature::hand_on_pointers(&blocks, isa, &mut params, &|callee| {
            super::summary::parameter_kinds(program, callee).pointers
        });
        super::signature::hand_on_strings(&blocks, isa, &mut params, &|callee| {
            super::summary::parameter_kinds(program, callee).strings
        });
        for (ty, param) in types.iter_mut().zip(params) {
            if param.ty.is_pointer() {
                *ty = param.ty;
            }
        }
    }
    let integers = crate::lift::convention_of(program, target).arguments();
    let at = named.min(integers.len());
    let floats = super::summary::named_floats(program, target);
    types.splice(at..at, vec![CType::Named("double".into()); floats]);
    Some(types)
}

pub fn virtual_signature(program: &Program, address: u64) -> Option<DeclaredSignature> {
    let image = program.image();
    let types = vlk_loader::loader::dwarf::virtual_calls::function_types(image, address)?;
    let mut signature = crate::conventions::declared::callee_declaration(&types);
    for (_, ty) in &mut signature.params {
        if ty.is_pointer() {
            *ty = CType::Pointer(Box::new(CType::Void));
        }
    }
    if !printable(&signature, crate::lift::convention_of(program, address))
        || (signature.ret.integer().is_some_and(|(bits, _)| bits == 32)
            && !super::summary::summary(program, address).narrow_return)
    {
        return None;
    }
    Some(signature)
}

fn scalars_as_declared(convention: vlk_types::types::Convention) -> bool {
    use vlk_types::types::Convention;
    matches!(
        convention,
        Convention::SysV
            | Convention::Win64
            | Convention::Aapcs64
            | Convention::AppleArm64
            | Convention::WindowsArm64
            | Convention::Aapcs32
            | Convention::AppleArm32
    )
}

fn printable(signature: &DeclaredSignature, convention: vlk_types::types::Convention) -> bool {
    use vlk_types::types::{AbiLocation, Passing, RegisterClass};
    let Ok(abi) = &signature.abi else {
        return false;
    };
    // A void prototype cannot represent a live return-register value.
    if signature.ret == CType::Void {
        return false;
    }
    if signature.variadic || abi.convention != convention || !scalars_as_declared(abi.convention) {
        return false;
    }
    let scalar = |ty: &CType| {
        let mut target = ty;
        while let CType::Pointer(inner) = target {
            target = inner;
        }
        (*target == CType::Void && ty.is_pointer())
            || target
                .integer()
                .is_some_and(|(bits, _)| matches!(bits, 8 | 16 | 32 | 64))
    };
    let size_matches = |ty: &CType, value: &vlk_types::types::ValueAbi| {
        let bytes = if ty.is_pointer() {
            Some(8)
        } else {
            ty.integer().map(|(bits, _)| u64::from(bits / 8))
        };
        bytes == Some(value.size) && !ty.is_bool()
    };
    let location = |value: &vlk_types::types::ValueAbi| match &value.passing {
        Passing::Direct(pieces) if !value.aggregate => match pieces.as_slice() {
            [piece]
                if value.validate().is_ok()
                    && piece.object_offset == 0
                    && piece.bytes == value.size
                    && match piece.location {
                        AbiLocation::Register(_) => piece.class == Some(RegisterClass::Integer),
                        AbiLocation::Stack(_) => piece.class.is_none(),
                    } =>
            {
                Some(piece.location)
            }
            _ => None,
        },
        _ => None,
    };
    let arguments = convention.arguments();
    let params = signature.params.len() == abi.arguments.len()
        && signature.params.iter().zip(&abi.arguments).enumerate().all(
            |(position, ((_, ty), value))| {
                scalar(ty)
                    && size_matches(ty, value)
                    && location(value).is_some_and(|at| {
                        if let Some(register) = arguments.get(position) {
                            return at == AbiLocation::Register(*register);
                        }
                        let offset = i64::try_from(position - arguments.len())
                            .ok()
                            .and_then(|slot| slot.checked_mul(8))
                            .and_then(|offset| {
                                convention
                                    .stack_arguments()
                                    .and_then(|start| start.checked_add(offset))
                            });
                        offset.is_some_and(|offset| at == AbiLocation::Stack(offset))
                    })
            },
        );
    let result = match (&abi.result, &signature.ret) {
        (Some(value), ty) => {
            scalar(ty)
                && size_matches(ty, value)
                && (ty.is_pointer() || ty.integer().is_some_and(|(bits, _)| bits >= 32))
                && location(value).is_some_and(|at| {
                    convention
                        .results()
                        .first()
                        .is_some_and(|register| at == AbiLocation::Register(*register))
                })
        }
        _ => false,
    };
    params && result
}

fn unit(image: &Image, source: u64) -> Result<Arc<CallUnit>, AbiIssue> {
    let cell = {
        let mut units = image
            .call_declarations
            .units
            .lock()
            .expect("call type units lock");
        units.entry(source).or_default().clone()
    };
    cell.get_or_init(|| dwarf::call_unit(image, source).map(Arc::new))
        .clone()
}

fn resolve(image: &Image, address: u64) -> Answer {
    // The platform's profile describes no Go function's passing.
    if image.go_code(address) {
        return Err(AbiIssue::UnsupportedProfile);
    }
    // The results of the other ABIs' calls are read as their registers hold
    // them, extended by their types' signs, and not as declared.
    if !scalars_as_declared(image.platform_abi()?.convention) {
        return Err(AbiIssue::UnsupportedProfile);
    }
    let index = image
        .call_declarations
        .index
        .get_or_init(|| dwarf::call_index(image))
        .as_ref()
        .map_err(|issue| *issue)?;
    let Some(candidates) = index.addresses.get(&address) else {
        return if index
            .unresolved_ranges
            .iter()
            .any(|range| range.contains(&address))
        {
            Err(AbiIssue::UnknownLayout)
        } else {
            Ok(None)
        };
    };
    let mut found: Option<CallDeclaration> = None;
    for candidate in candidates {
        let unit = unit(image, candidate.unit)?;
        let types = unit
            .functions
            .get(candidate)
            .ok_or(AbiIssue::UnknownLayout)?
            .as_ref()
            .map_err(|issue| *issue)?;
        let signature = crate::conventions::declared::callee_declaration(types);
        let convention = signature.abi.as_ref().map_err(|issue| *issue)?.convention;
        if types.source.parameters.len() != signature.params.len()
            || types.source.parameters.iter().any(Option::is_none)
            || (signature.ret != CType::Void && types.source.result.is_none())
        {
            return Err(AbiIssue::UnknownLayout);
        }
        let (required_types, required_definitions) = required(&unit, &types.source, convention)?;
        let source = CallSource {
            source: types.source.clone(),
            graph: unit.graph.clone(),
            required_types,
            required_definitions,
        };
        match &mut found {
            None => {
                found = Some(CallDeclaration {
                    signature,
                    sources: vec![source],
                })
            }
            Some(before) => {
                if !same_signature(&before.signature, &signature)
                    || !same_types(&before.sources[0], &source)
                {
                    return Err(AbiIssue::IncompatibleDefinition);
                }
                before.sources.push(source);
            }
        }
    }
    Ok(found.map(Arc::new))
}

fn required(
    unit: &CallUnit,
    source: &FunctionSource,
    convention: Convention,
) -> Result<(Vec<TypeSource>, Vec<TypeSource>), AbiIssue> {
    let mut pending: Vec<_> = source
        .parameters
        .iter()
        .copied()
        .flatten()
        .chain(source.result)
        .map(|id| (id, true))
        .collect();
    let mut seen = BTreeSet::new();
    let mut types = BTreeSet::new();
    let mut definitions = BTreeSet::new();
    while let Some((id, by_value)) = pending.pop() {
        if !seen.insert((id, by_value)) {
            continue;
        }
        if seen.len() > 65536 {
            return Err(AbiIssue::UnknownLayout);
        }
        let node = unit.graph.types.get(&id).ok_or(AbiIssue::UnknownLayout)?;
        if !node.complete || node.spelling.is_none() {
            return Err(AbiIssue::UnknownLayout);
        }
        if node.pointer {
            let target = match node.references.as_slice() {
                [] => &CType::Void,
                [target] => unit
                    .graph
                    .types
                    .get(target)
                    .and_then(|node| node.spelling.as_ref())
                    .ok_or(AbiIssue::UnknownLayout)?,
                _ => return Err(AbiIssue::UnknownLayout),
            };
            if node.spelling.as_ref() != Some(&CType::pointer_to(target.clone())) {
                return Err(AbiIssue::UnknownLayout);
            }
        }
        types.insert(id);
        if by_value && node.aggregate {
            let definition = unit
                .graph
                .definitions
                .get(&id)
                .ok_or(AbiIssue::IncompatibleDefinition)?;
            if !definition.compatible_with.contains(&convention) {
                return Err(AbiIssue::IncompatibleDefinition);
            }
            definitions.insert(id);
        }
        pending.extend(
            node.references
                .iter()
                .map(|next| (*next, by_value && !node.pointer)),
        );
    }
    Ok((
        types.into_iter().collect(),
        definitions.into_iter().collect(),
    ))
}

fn same_signature(left: &DeclaredSignature, right: &DeclaredSignature) -> bool {
    left.ret == right.ret
        && left.variadic == right.variadic
        && left.abi == right.abi
        && left.params.len() == right.params.len()
        && left
            .params
            .iter()
            .zip(&right.params)
            .all(|((_, left), (_, right))| left == right)
}

fn same_definition(left: Option<&Definition>, right: Option<&Definition>) -> bool {
    match (left, right) {
        (None, None) => true,
        (Some(left), Some(right)) => {
            left.name == right.name
                && left.members == right.members
                && left.fields == right.fields
                && left.contains == right.contains
                && left.size == right.size
                && left.alignment == right.alignment
                && left.compatible_with == right.compatible_with
        }
        _ => false,
    }
}

fn same_types(left: &CallSource, right: &CallSource) -> bool {
    if left.source.parameters.len() != right.source.parameters.len()
        || left.source.result.is_some() != right.source.result.is_some()
    {
        return false;
    }
    let mut pending: Vec<_> = left
        .source
        .parameters
        .iter()
        .copied()
        .flatten()
        .zip(right.source.parameters.iter().copied().flatten())
        .collect();
    if let (Some(left), Some(right)) = (left.source.result, right.source.result) {
        pending.push((left, right));
    }
    let mut seen = FxHashSet::default();
    while let Some((left_id, right_id)) = pending.pop() {
        if !seen.insert((left_id, right_id)) {
            continue;
        }
        if seen.len() > 65536 {
            return false;
        }
        let (Some(a), Some(b)) = (
            left.graph.types.get(&left_id),
            right.graph.types.get(&right_id),
        ) else {
            return false;
        };
        if a.tag != b.tag
            || a.name != b.name
            || a.spelling != b.spelling
            || a.size != b.size
            || a.encoding != b.encoding
            || a.layout != b.layout
            || a.dimensions != b.dimensions
            || a.enumerators != b.enumerators
            || a.complete != b.complete
            || a.pointer != b.pointer
            || a.aggregate != b.aggregate
            || a.references.len() != b.references.len()
            || a.members
                .iter()
                .map(|(name, _)| name)
                .ne(b.members.iter().map(|(name, _)| name))
            || !same_definition(
                left.graph.definitions.get(&left_id),
                right.graph.definitions.get(&right_id),
            )
        {
            return false;
        }
        match (
            left.graph.generated_members.get(&left_id),
            right.graph.generated_members.get(&right_id),
        ) {
            (None, None) => {}
            (Some(a), Some(b)) if a.len() == b.len() => {
                for (a, b) in a.iter().zip(b) {
                    match (a, b) {
                        (
                            CallMember::Field {
                                name: a,
                                ty: left,
                                offset: x,
                                bytes: n,
                            },
                            CallMember::Field {
                                name: b,
                                ty: right,
                                offset: y,
                                bytes: m,
                            },
                        ) if a == b && x == y && n == m => pending.push((*left, *right)),
                        (
                            CallMember::Bytes {
                                offset: a,
                                bytes: x,
                            },
                            CallMember::Bytes {
                                offset: b,
                                bytes: y,
                            },
                        ) if a == b && x == y => {}
                        _ => return false,
                    }
                }
            }
            _ => return false,
        }
        pending.extend(
            a.references
                .iter()
                .copied()
                .zip(b.references.iter().copied()),
        );
    }
    true
}

#[cfg(test)]
mod tests;
