use rustc_hash::FxHashMap;
use std::collections::BTreeSet;

use super::{CType, FunctionIr, declaration, unused_signature, variables};
use crate::render::symbols::FunctionSymbols;
use vlk_types::types::sanitize;

pub(super) struct Input<'a> {
    pub(super) ir: &'a FunctionIr,
    pub(super) symbols: &'a FunctionSymbols<'a>,
    /// The printed name of the function itself, which needs no declaration.
    pub(super) own: &'a str,
    pub(super) mentions: &'a variables::Mentions<'a>,
    pub(super) code_names: &'a rustc_hash::FxHashSet<&'a str>,
    pub(super) taken: &'a BTreeSet<String>,
    /// The functions called by name, and whether a call's value is read.
    pub(super) call_returns_used: &'a FxHashMap<String, bool>,
}

pub(super) fn callees(input: &Input<'_>) -> String {
    let Input {
        ir,
        symbols,
        mentions,
        code_names,
        taken,
        call_returns_used,
        ..
    } = *input;
    let mut call_returns: rustc_hash::FxHashMap<String, &CType> = rustc_hash::FxHashMap::default();
    for (address, ty) in &symbols.import_returns {
        if let Some(name) = symbols.import_name(address) {
            call_returns.insert(sanitize(name), ty);
        }
    }
    for (address, ty) in symbols.function_returns.iter() {
        let name = symbols.function_name(*address);
        call_returns.insert(name, ty);
    }
    for (address, ty) in &ir.callee_float_returns {
        let name = match symbols.import_name(address) {
            Some(name) => sanitize(name),
            None => symbols.function_name(*address),
        };
        call_returns.entry(name).or_insert(ty);
    }
    let results: Vec<(String, CType)> = ir
        .callee_results
        .iter()
        .map(|(address, count)| {
            let name = symbols.function_name(*address);
            (
                name,
                CType::Named(crate::render::results::type_name(*count)),
            )
        })
        .collect();
    for (name, ty) in &results {
        call_returns.insert(name.clone(), ty);
    }
    // The callees whose calls are printed with their declarations are
    // declared as their debug information declares them.
    let mut declared_callees: FxHashMap<String, String> = ir
        .callee_signatures
        .iter()
        .chain(&ir.callee_composites)
        .filter_map(|(target, signature)| {
            let callee = symbols.function_name(*target);
            if callee == input.own || !mentions.contains(&callee) {
                return None;
            }
            let format = symbols.target_format;
            if let Some(header) = super::super::support::declaration_header(&callee, format)
                && super::super::support::declared_alike(signature, format, &callee)
            {
                return Some((callee, format!("#include <{header}>\n")));
            }
            let named = crate::render::calls::composites::recovered(signature, ir);
            let params = if signature.params.is_empty() {
                "void".to_owned()
            } else {
                signature
                    .params
                    .iter()
                    .map(|(name, ty)| {
                        if named {
                            declaration(ty, name)
                        } else {
                            ty.to_string()
                        }
                    })
                    .collect::<Vec<_>>()
                    .join(", ")
            };
            let prototype = declaration(&signature.ret, &format!("{callee}({params})"));
            Some((callee, format!("{prototype};\n")))
        })
        .collect();
    for (callee, prototype) in &symbols.library_prototypes {
        if callee == input.own
            || declared_callees.contains_key(callee)
            || !mentions.contains(callee)
        {
            continue;
        }
        declared_callees.insert(
            callee.clone(),
            super::super::support::prototype(callee, prototype, symbols.target_format),
        );
    }
    for callee in taken.iter() {
        if callee == input.own
            || declared_callees.contains_key(callee)
            || !code_names.contains(callee.as_str())
        {
            continue;
        }
        if let Some(header) =
            super::super::support::declaration_header(callee, symbols.target_format)
        {
            declared_callees.insert(callee.clone(), format!("#include <{header}>\n"));
            continue;
        }
        let Some(prototype) = vlk_prototypes::prototypes::of(
            callee,
            symbols.target_format == Some(vlk_base::target::Format::MachO),
        ) else {
            continue;
        };
        declared_callees.insert(
            callee.clone(),
            super::super::support::prototype(callee, prototype, symbols.target_format),
        );
    }
    if !call_returns_used.contains_key("main")
        && let Some(prototype) = declared_callees.get_mut("main")
    {
        *prototype = "int main(int, char **, char **);\n".to_owned();
    }
    let mut prototypes: String = taken
        .iter()
        .filter(|taken| {
            *taken != input.own
                && !declared_callees.contains_key(*taken)
                && code_names.contains(taken.as_str())
        })
        .map(|taken| {
            if taken == "main" && !call_returns_used.contains_key("main") {
                return "int main(int, char **, char **);\n".to_owned();
            }
            if let Some(types) = symbols
                .import_parameters
                .iter()
                .find_map(|(address, types)| {
                    let Some(name) = symbols.functions.get(address) else {
                        return None;
                    };
                    (sanitize(name) == *taken).then_some(types)
                })
            {
                let ty = call_returns.get(taken).copied().unwrap_or(&CType::U64);
                let params = if types.is_empty() {
                    "void".to_owned()
                } else {
                    types
                        .iter()
                        .map(ToString::to_string)
                        .collect::<Vec<_>>()
                        .join(", ")
                };
                let specified = declaration(ty, &format!("{taken}({params})"));
                let unspecified = declaration(ty, &format!("{taken}()"));
                return format!("#if defined(__x86_64__) && !defined(_WIN32)\n{unspecified};\n#else\n{specified};\n#endif\n");
            }
            if let Some(types) = symbols
                .unused_parameters
                .iter()
                .find_map(|(address, types)| {
                    let name = symbols.function_name(*address);
                    (name == *taken).then_some(types)
                })
            {
                let ret = if let Some((_, ty)) = results.iter().find(|(name, _)| name == taken) {
                    ty
                } else if types.params.is_empty()
                    && types.ret == CType::Void
                    && call_returns_used.get(taken) == Some(&true)
                {
                    call_returns.get(taken).copied().unwrap_or(&CType::U64)
                } else {
                    &types.ret
                };
                let parameters = if types.params.iter().any(vlk_types::types::promoted_parameter) {
                    unused_signature(&types.params, &mut rustc_hash::FxHashSet::<String>::default())
                } else {
                    String::new()
                };
                let prototype = declaration(ret, &format!("{taken}({parameters})"));
                return format!("{prototype};\n");
            }
            if let Some((address, types)) = symbols.function_parameters.iter().find(|(address, _)| {
                let name = symbols.function_name(**address);
                name == *taken
            }) {
                let ret = call_returns.get(taken).copied().unwrap_or(&CType::U64);
                let ordered: Vec<CType> = match symbols.function_orders.get(address) {
                    Some(order)
                        if vlk_analysis::analysis::Passed::cover(order, types.len()) =>
                    {
                        order
                            .iter()
                            .map(|passed| match passed {
                                vlk_analysis::analysis::Passed::Argument(at) => types[*at].clone(),
                                vlk_analysis::analysis::Passed::Structure(ty, _) => ty.clone(),
                            })
                            .collect()
                    }
                    _ => types.clone(),
                };
                // A structure is named apart in each function's output, so its
                // pointer is passed as an untyped one.
                let ordered: Vec<CType> = ordered
                    .into_iter()
                    .map(|ty| {
                        if ty.pointee_struct().is_some() {
                            CType::pointer_to(CType::Void)
                        } else {
                            ty
                        }
                    })
                    .collect();
                let params = unused_signature(&ordered, &mut rustc_hash::FxHashSet::<String>::default());
                return format!("{};\n", declaration(ret, &format!("{taken}({params})")));
            }
            if call_returns_used.contains_key(taken)
                || super::super::support::header_declares_import(taken, symbols)
            {
                let ty = call_returns.get(taken).copied().unwrap_or(&CType::U64);
                format!("{ty} {taken}();\n")
            } else {
                let ty = call_returns.get(taken).copied().unwrap_or(&CType::Void);
                format!("{ty} {taken}();\n")
            }
        })
        .collect();
    let mut declared_callees: Vec<(String, String)> = declared_callees.into_iter().collect();
    declared_callees.sort();
    for (_, prototype) in declared_callees {
        prototypes.push_str(&prototype);
    }
    prototypes
}
