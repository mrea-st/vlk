use rustc_hash::FxHashMap;
use std::collections::BTreeSet;

use super::signature::attribute;
use super::{CType, FunctionIr, declaration, variables};
use crate::render::symbols::FunctionSymbols;
use crate::render::unit::Definition;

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

/// The parameters of a declaration that has no names for them.
fn unnamed(types: &[CType]) -> String {
    if types.is_empty() {
        return "void".to_owned();
    }
    let types: Vec<String> = types.iter().map(ToString::to_string).collect();
    types.join(", ")
}

/// `main` as the C runtime calls it.
fn entry() -> Definition {
    Definition::function("main", "int main(int, char **, char **);", None, [])
}

pub(super) fn callees(input: &Input<'_>) -> Vec<Definition> {
    let Input {
        ir,
        symbols,
        mentions,
        code_names,
        taken,
        call_returns_used,
        ..
    } = *input;
    // What a function of that name returns, as far as it is known.
    let returned = |name: &str| -> Option<CType> {
        let addresses = symbols.addresses(name);
        let results = addresses
            .iter()
            .find_map(|at| ir.callee(*at)?.results.as_ref());
        if let Some(results) = results {
            return Some(CType::Named(crate::render::results::type_name(results)));
        }
        // Its calls are printed as this float, whichever register holds the bits.
        let float = addresses
            .iter()
            .find_map(|at| ir.callee(*at)?.float_bits.as_ref()?.result);
        if let Some(precision) = float {
            return Some(CType::Named(precision.name().to_owned()));
        }
        let known = |types: &dyn Fn(&u64) -> Option<CType>| addresses.iter().find_map(types);
        known(&|at| ir.callee(*at)?.returns.clone())
            .or_else(|| known(&|at| symbols.function_returns.get(at).cloned()))
            .or_else(|| known(&|at| symbols.import_returns.get(at).cloned()))
            .or_else(|| known(&|at| ir.callee(*at)?.float_return.clone()))
    };
    // The callees whose calls are printed with their declarations are
    // declared as their debug information declares them.
    let mut declared_callees: FxHashMap<String, Definition> = ir
        .calls
        .callees
        .iter()
        .filter_map(|(target, callee)| {
            Some((
                target,
                callee.composite.as_ref().or(callee.signature.as_ref())?,
            ))
        })
        .filter_map(|(target, signature)| {
            let callee = symbols.function_name(*target);
            if callee == input.own || !mentions.contains(&callee) {
                return None;
            }
            let format = symbols.target_format;
            if let Some(header) = super::super::support::declaration_header(&callee, format)
                && super::super::support::declared_alike(signature, format, &callee)
            {
                return Some((callee, Definition::include(header)));
            }
            let named = crate::render::calls::composites::recovered(signature, ir);
            let mut params: Vec<_> = signature
                .params
                .iter()
                .map(|(name, ty)| {
                    if named {
                        declaration(ty, name)
                    } else {
                        ty.to_string()
                    }
                })
                .collect();
            if signature.variadic {
                params.push("...".to_owned());
            }
            let params = if params.is_empty() {
                "void".to_owned()
            } else {
                params.join(", ")
            };
            let prototype = declaration(&signature.ret, &format!("{callee}({params})"));
            let attribute = attribute(ir, &[*target]);
            let types = signature.params.iter().map(|(_, ty)| ty);
            let declared = Definition::function(
                &callee,
                format!("{attribute}{prototype};"),
                Some(&signature.ret),
                types,
            )
            .noreturn(ir.callee(*target).is_some_and(|callee| callee.noreturn));
            Some((callee, declared))
        })
        .collect();
    let mentioned = mentions
        .words()
        .filter_map(|word| symbols.library_prototypes.get_key_value(word));
    for (callee, prototype) in mentioned {
        if callee == input.own || declared_callees.contains_key(callee) {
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
        let format = symbols.target_format;
        // One that returns more than its declaration says is declared by its calls.
        let several = symbols
            .addresses(callee)
            .iter()
            .filter_map(|address| ir.callee(*address))
            .any(|callee| callee.results.is_some());
        let runtime = || vlk_prototypes::prototypes::runtime(callee).filter(|_| !several);
        let declaration = match vlk_prototypes::prototypes::of(
            callee,
            format == Some(vlk_base::target::Format::MachO),
        )
        .or_else(runtime)
        {
            Some(prototype) => super::super::support::prototype(callee, prototype, format),
            None => match super::super::support::declaration_header(callee, format) {
                Some(header) => Definition::include(header),
                None => continue,
            },
        };
        declared_callees.insert(callee.clone(), declaration);
    }
    if !call_returns_used.contains_key("main")
        && let Some(prototype) = declared_callees.get_mut("main")
    {
        *prototype = entry();
    }
    let undefined = |taken: &String| {
        if taken == "main" && !call_returns_used.contains_key("main") {
            return entry();
        }
        let addresses = symbols.addresses(taken);
        let attribute = attribute(ir, &addresses);
        let called = || addresses.iter().filter_map(|address| ir.callee(*address));
        let undeclared = || crate::render::calls::undeclared_result(ir, &addresses);
        if let Some(types) = called().find_map(|callee| callee.import_arguments.as_ref()) {
            let ty = returned(taken).unwrap_or_else(undeclared);
            let params = unnamed(types);
            let specified = declaration(&ty, &format!("{taken}({params})"));
            let unspecified = declaration(&ty, &format!("{taken}()"));
            return Definition::function(
                taken,
                format!("{attribute}{specified};"),
                Some(&ty),
                types,
            )
            .unspecified(format!("{attribute}{unspecified};"));
        }
        if let Some(types) = called().find_map(|callee| callee.unread.as_ref()) {
            let several = called().any(|callee| callee.results.is_some());
            let unknown = types.params.is_empty()
                && types.ret == CType::Void
                && call_returns_used.get(taken) == Some(&true);
            let ret = if several || unknown {
                returned(taken).unwrap_or_else(undeclared)
            } else {
                types.ret.clone()
            };
            let parameters = if types
                .params
                .iter()
                .any(vlk_types::types::promoted_parameter)
            {
                unnamed(&types.params)
            } else {
                String::new()
            };
            let prototype = declaration(&ret, &format!("{taken}({parameters})"));
            let named = if parameters.is_empty() {
                &[][..]
            } else {
                &types.params
            };
            return Definition::function(
                taken,
                format!("{attribute}{prototype};"),
                Some(&ret),
                named,
            );
        }
        if let Some((callee, types)) =
            called().find_map(|callee| Some((callee, callee.arguments.as_ref()?)))
        {
            let ret = returned(taken).unwrap_or_else(undeclared);
            let ordered: Vec<CType> = match &callee.order {
                Some(order) if vlk_ir::ir::Passed::cover(order, types.len()) => order
                    .iter()
                    .map(|passed| match passed {
                        vlk_ir::ir::Passed::Argument(at) => types[*at].clone(),
                        vlk_ir::ir::Passed::Structure(ty, _) => ty.clone(),
                    })
                    .collect(),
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
            let params = unnamed(&ordered);
            return Definition::function(
                taken,
                format!(
                    "{attribute}{};",
                    declaration(&ret, &format!("{taken}({params})"))
                ),
                Some(&ret),
                &ordered,
            );
        }
        let named = called().find_map(vlk_ir::ir::Callee::declared_before_further);
        let further = named.as_ref().map_or(String::new(), |params| {
            let named = params.iter().map(ToString::to_string);
            named
                .chain(["...".to_owned()])
                .collect::<Vec<_>>()
                .join(", ")
        });
        let unknown = if call_returns_used.contains_key(taken)
            || super::super::support::header_declares_import(taken, symbols)
        {
            undeclared()
        } else {
            CType::Void
        };
        let ty = returned(taken).unwrap_or(unknown);
        let text = format!(
            "{attribute}{};",
            declaration(&ty, &format!("{taken}({further})"))
        );
        Definition::function(taken, text, Some(&ty), named.iter().flatten())
    };
    let mut prototypes: Vec<Definition> = taken
        .iter()
        .filter(|taken| {
            *taken != input.own
                && !declared_callees.contains_key(*taken)
                && code_names.contains(taken.as_str())
        })
        .map(|taken| {
            let noreturn = symbols
                .addresses(taken)
                .iter()
                .any(|at| ir.callee(*at).is_some_and(|callee| callee.noreturn));
            undefined(taken).noreturn(noreturn)
        })
        .collect();
    prototypes.extend(declared_callees.into_values());
    prototypes
}
