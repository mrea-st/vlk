use super::unit::Definition;
use rustc_hash::FxHashSet;
use std::collections::BTreeMap;

use vlk_ir::ir::{BinOp, Call, Expr, FunctionIr, Stmt, StmtKind, Table};

use super::expr::Ctx;
use super::{FunctionSymbols, Symbols};

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Method {
    slot: u64,
    name: String,
    class: Option<usize>,
}

fn method(call: &Stmt, symbols: &Symbols, ir: &FunctionIr) -> Option<Method> {
    let StmtKind::Call(Call {
        target: None,
        through: Some(_),
        via: Some(via),
        ..
    }) = &call.kind
    else {
        return None;
    };
    if via.table != Table::Vtable {
        return None;
    }
    let mut owner = None;
    let mut ambiguous = via.candidates.is_empty();
    for candidate in &via.candidates {
        let Some(index) = symbols.method_owner(via.slot, *candidate) else {
            ambiguous = true;
            break;
        };
        if owner.is_some_and(|owner| owner != index) {
            ambiguous = true;
            break;
        }
        owner = Some(index);
    }
    let mut owner = (!ambiguous).then_some(owner).flatten();
    if owner.is_none()
        && let StmtKind::Call(Call {
            args: Some(args), ..
        }) = &call.kind
        && let Some(Expr::Reg { index, .. }) = args.first()
        && let Some(param) = ir.params.iter().find(|param| param.index == *index)
        && let Some(name) = param.ty.pointee_struct()
        && let Some(index) = symbols.cpp_classes.index(name)
    {
        let targets = symbols.cpp_classes.virtual_targets(name, via.slot);
        if !via.candidates.is_empty()
            && via.candidates.iter().all(|target| targets.contains(target))
        {
            owner = Some(index);
        }
    }
    let inherited = owner.and_then(|index| {
        symbols.cpp_classes[index]
            .vtables
            .iter()
            .filter(|table| table.offset == 0)
            .flat_map(|table| &table.methods)
            .find(|method| method.slot == via.slot)
            .and_then(|method| symbols.cpp_methods.get(&method.address))
    });
    let mut signature = None;
    for candidate in &via.candidates {
        let Some(source) = symbols.cpp_methods.get(candidate).or(inherited) else {
            return owner.map(|class| Method {
                slot: via.slot,
                name: format!("method_{}", via.slot),
                class: Some(class),
            });
        };
        if signature.is_some_and(|known| known != source) {
            return None;
        }
        signature = Some(source);
    }
    let Some(signature) = signature else {
        return None;
    };
    let Some((name, _)) = signature.split_once('(') else {
        return None;
    };
    if name.is_empty()
        || vlk_types::types::sanitize(name) != name
        || vlk_types::types::reserved_identifier(name)
    {
        return None;
    }
    Some(Method {
        slot: via.slot,
        name: name.to_owned(),
        class: owner,
    })
}

/// Whether a call keeps the load of its target: one with a comment of its
/// own, or printed as a method view, which needs the arguments.
pub(super) fn keeps_target(ir: &FunctionIr, call: &Stmt, symbols: &FunctionSymbols<'_>) -> bool {
    let StmtKind::Call(Call { through, args, .. }) = &call.kind else {
        return false;
    };
    (args.is_none() && method(call, symbols, ir).is_some())
        || through.is_some()
            && call
                .origin()
                .is_some_and(|at| symbols.call_comments.contains_key(&at))
}

#[derive(Default)]
pub(super) struct Tables {
    views: BTreeMap<Method, (String, String)>,
    bases: BTreeMap<String, Vec<(String, String, i64)>>,
    signatures: BTreeMap<Method, vlk_types::types::DeclaredSignature>,
    /// The bytes of a table entry.
    word: u8,
}

impl Tables {
    pub(super) fn new(
        ir: &FunctionIr,
        symbols: &Symbols,
        reserved: &mut super::names::Names<'_>,
    ) -> Self {
        reserved.extend(
            ir.structures
                .iter()
                .map(|structure| vlk_types::types::sanitize(&structure.name)),
        );
        reserved.extend(
            ir.definitions
                .iter()
                .map(|definition| vlk_types::types::sanitize(&definition.name)),
        );
        reserved.extend(symbols.user_definitions.iter().cloned());
        let word = vlk_arch::arch::pointer_bytes(ir.isa);
        let mut tables = Self {
            word,
            ..Self::default()
        };
        for call in ir.blocks.iter().flat_map(|block| &block.stmts) {
            let Some(key) = method(call, symbols, ir) else {
                continue;
            };
            let slot = key.slot;
            if slot > 4096 || tables.views.contains_key(&key) {
                continue;
            }
            let class = key.class.map(|index| &symbols.cpp_classes[index]);
            let base = class.map_or_else(
                || format!("vlk_{}_slot_{slot}", key.name),
                |class| super::globals::identifier(&class.name),
            );
            let table = super::vacant_name(&format!("{base}_vtable"), reserved);
            let object_base = if class.is_some() {
                base.clone()
            } else {
                format!("{base}_object")
            };
            let object = super::vacant_name(&object_base, reserved);
            if let Some(class) = class {
                let mut bases = Vec::new();
                let mut fields = FxHashSet::from_iter(["vtable".to_owned()]);
                for base in &class.bases {
                    let Some(offset) = base.offset else {
                        continue;
                    };
                    // A pointer-sized prefix can represent only disjoint, aligned bases.
                    if offset < 0 || offset % i64::from(word) != 0 || offset > 0x100_0000 {
                        continue;
                    }
                    let name = vlk_types::types::sanitize(&base.name);
                    let field = super::vacant_name(&format!("base_{name}"), &mut fields);
                    let tag = super::vacant_name(&format!("{name}_base"), reserved);
                    bases.push((field, tag, offset));
                }
                bases.sort_by_key(|(_, _, offset)| *offset);
                tables.bases.insert(object.clone(), bases);
            }
            if let Some(signature) = signature(call, ir) {
                tables.signatures.insert(key.clone(), signature.clone());
            }
            tables.views.insert(key, (table, object));
        }
        tables
    }

    pub(super) fn declarations(&self, body: &str) -> Vec<Definition> {
        let mut out = Vec::new();
        let word = self.word;
        let entry = super::type_of(word, false);
        for (key, (table, object)) in &self.views {
            let slot = key.slot;
            let method = &key.name;
            if !body.contains(&format!("struct {table} *"))
                && !body.contains(&format!("struct {object} *"))
            {
                continue;
            }
            let padding = if slot == 0 {
                String::new()
            } else {
                let padding = if method == "slots" {
                    "padding"
                } else {
                    "slots"
                };
                format!("{entry} {padding}[{slot}]; ")
            };
            let member = if let Some(signature) = self.signatures.get(key) {
                let params: Vec<_> = signature
                    .params
                    .iter()
                    .map(|(_, ty)| ty.to_string())
                    .collect();
                signature
                    .ret
                    .declaration(&format!("(*{method})({})", params.join(", ")))
            } else {
                format!("uint64_t (*{method})()")
            };
            let result = self.signatures.get(key).map(|signature| &signature.ret);
            out.push(
                Definition::record(
                    &format!("struct {table}"),
                    format!("struct {table} {{ {padding}{member}; }};"),
                    [],
                )
                .taking(
                    self.signatures
                        .get(key)
                        .into_iter()
                        .flat_map(|signature| signature.params.iter().map(|(_, ty)| ty))
                        .chain(result),
                ),
            );
            if body.contains(&format!("struct {object} *")) {
                let mut fields = format!("struct {table} *vtable;");
                let mut end = i64::from(word);
                let mut held = Vec::new();
                if let Some(bases) = self.bases.get(object) {
                    for (index, (field, tag, offset)) in bases.iter().enumerate() {
                        out.push(Definition::record(
                            &format!("struct {tag}"),
                            format!("struct {tag} {{ unsigned char bytes[{word}]; }};"),
                            [],
                        ));
                        held.push(format!("struct {tag}"));
                        if *offset == 0 && index == 0 {
                            fields = format!(
                                "union {{ struct {table} *vtable; struct {tag} {field}; }};"
                            );
                        } else if *offset >= end {
                            if *offset > end {
                                fields.push_str(&format!(
                                    " unsigned char padding_{index}[{}];",
                                    offset - end
                                ));
                            }
                            fields.push_str(&format!(" struct {tag} {field};"));
                            end = offset + i64::from(word);
                        }
                    }
                }
                out.push(Definition::record(
                    &format!("struct {object}"),
                    format!("struct {object} {{ {fields} }};"),
                    held,
                ));
            }
        }
        out
    }

    pub(super) fn signature<'a>(
        &'a self,
        call: &Stmt,
        ctx: &Ctx<'_>,
    ) -> Option<&'a vlk_types::types::DeclaredSignature> {
        if self.callee(call, ctx).is_none() {
            return None;
        }
        let Some(key) = method(call, ctx.symbols, ctx.ir) else {
            return None;
        };
        self.signatures.get(&key)
    }

    pub(super) fn callee(&self, call: &Stmt, ctx: &Ctx<'_>) -> Option<String> {
        let Some(key) = method(call, ctx.symbols, ctx.ir) else {
            return None;
        };
        let Some((table, object)) = self.views.get(&key) else {
            return None;
        };
        if let Some(known) = self.signatures.get(&key)
            && signature(call, ctx.ir) != Some(known)
        {
            return None;
        }
        let StmtKind::Call(Call {
            through: Some(Expr::Load { addr, width, .. }),
            ..
        }) = &call.kind
        else {
            return None;
        };
        if *width != self.word {
            return None;
        }
        let offset = key.slot.checked_mul(u64::from(self.word))?;
        let base = match addr.as_ref() {
            Expr::Bin {
                op: BinOp::Add,
                lhs,
                rhs,
                ..
            } if **rhs == Expr::number(offset) => lhs.as_ref(),
            base if offset == 0 => base,
            _ => return None,
        };
        let name = &key.name;
        if let Expr::Load { addr, width, .. } = base
            && *width == self.word
        {
            let text = super::render_value(addr, ctx);
            return Some(format!("((struct {object} *)({text}))->vtable->{name}"));
        }
        let text = super::render_value(base, ctx);
        Some(format!("((struct {table} *)({text}))->{name}"))
    }
}

fn signature<'a>(
    call: &Stmt,
    ir: &'a FunctionIr,
) -> Option<&'a vlk_types::types::DeclaredSignature> {
    let StmtKind::Call(Call {
        via: Some(via),
        args: Some(args),
        ..
    }) = &call.kind
    else {
        return None;
    };
    let mut known: Option<&vlk_types::types::DeclaredSignature> = None;
    for candidate in &via.candidates {
        let signature = ir.callee(*candidate)?.method.as_ref()?;
        if signature.params.len() != args.len()
            || known.is_some_and(|known| {
                known.ret != signature.ret
                    || known
                        .params
                        .iter()
                        .map(|(_, ty)| ty)
                        .ne(signature.params.iter().map(|(_, ty)| ty))
            })
        {
            return None;
        }
        known = Some(signature);
    }
    known
}

#[cfg(test)]
mod tests;
