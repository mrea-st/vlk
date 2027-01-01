use super::{
    CType, Ctx, abi, declaration, expr, stack_bytes, type_of, union_declaration, variables,
};
use crate::render::written::Declared;
use rustc_hash::FxHashSet;
use vlk_arch::arch::RegisterIndex;

#[derive(Clone, Copy)]
pub(super) struct Input<'a> {
    pub(super) ctx: &'a Ctx<'a>,
    pub(super) mentions: &'a variables::Mentions<'a>,
    pub(super) variadic: Option<&'a super::super::variadic::Plan>,
    pub(super) logical: Option<&'a abi::Plan>,
    pub(super) incoming: Option<&'a stack_bytes::Plan>,
    pub(super) stack_provider: Option<&'a str>,
    pub(super) stack_name: &'a str,
    pub(super) argument_slots: &'a [super::super::locals::ArgumentSlot],
    pub(super) caller_argument: Option<&'a super::super::locals::CallerArgument>,
    pub(super) segment_bases: &'a [&'a super::register_names::SegmentValue],
    pub(super) machine: &'a [(RegisterIndex, String)],
    /// Those of `machine` whose value on entry the body may read.
    pub(super) entered: &'a FxHashSet<RegisterIndex>,
    pub(super) float_entries: &'a rustc_hash::FxHashSet<RegisterIndex>,
    pub(super) go_groups: &'a [super::super::go_values::Group],
    pub(super) vector_groups: &'a [super::super::vector_values::Group],
    pub(super) variable_types: &'a std::collections::BTreeMap<RegisterIndex, CType>,
    pub(super) decls: &'a [super::super::locals::Local],
}

/// A line that declares what the body uses.
pub(in crate::render) enum Declaration {
    Fixed(String),
    /// A variable, which may be declared where it is first assigned instead.
    Variable {
        name: String,
        text: String,
    },
}

impl Declaration {
    pub(in crate::render) fn text(&self) -> &str {
        match self {
            Declaration::Fixed(text) | Declaration::Variable { text, .. } => text,
        }
    }

    pub(in crate::render) fn line(&self) -> String {
        match self {
            Declaration::Fixed(text) => format!("    {text}\n"),
            Declaration::Variable { text, .. } => format!("    {text};\n"),
        }
    }
}

/// The declarations, and the registers they are of.
pub(super) fn emit(input: Input<'_>) -> (Vec<Declaration>, Declared) {
    let Input {
        go_groups,
        vector_groups,
        ..
    } = input;
    let (mut out, mut declared) = (Vec::new(), Declared::new());
    declare_entry_values(input, &mut out);
    declare_machine_registers(input, &mut out, &mut declared);
    declare_call_values(input, &mut out);
    for group in go_groups {
        declared.extend(group.fields.iter().map(|(field, ..)| (*field, None)));
        out.push(Declaration::Fixed(if group.initial.is_empty() {
            format!("{} {};", group.ty, group.name)
        } else {
            format!(
                "{} {} = {{ {} }};",
                group.ty,
                group.name,
                group.initial.join(", ")
            )
        }));
    }
    declare_variables(input, &mut out, &mut declared);
    for group in vector_groups {
        if input.mentions.contains(&group.name) {
            declared.extend(group.fields.iter().map(|(field, _)| (*field, None)));
            out.push(Declaration::Variable {
                name: group.name.clone(),
                text: format!("struct vlk_vector {}", group.name),
            });
        }
    }
    declare_locals(input, &mut out);
    (out, declared)
}

/// Declares what the body holds from entry: the variable argument list,
/// the entry stack pointer, the caller's argument area, the parameters'
/// storage and the segment bases.
fn declare_entry_values(input: Input<'_>, out: &mut Vec<Declaration>) {
    let Input {
        ctx,
        mentions,
        variadic,
        logical,
        incoming,
        stack_provider,
        stack_name,
        argument_slots,
        caller_argument,
        segment_bases,
        ..
    } = input;
    if let Some(plan) = variadic {
        out.extend(
            plan.declarations()
                .chain(plan.first(ctx))
                .map(Declaration::Fixed),
        );
    }
    if let Some(provider) = stack_provider {
        out.push(Declaration::Fixed(format!(
            "uint64_t {stack_name} = {provider}();"
        )));
    }
    for slot in argument_slots {
        if mentions.contains(&slot.name) {
            out.push(Declaration::Fixed(slot.declaration.clone()));
        }
    }
    if let Some(argument) = caller_argument
        && mentions.contains(&argument.name)
    {
        out.push(Declaration::Fixed(format!(
            "uint8_t *{} = {};",
            argument.name, argument.provider
        )));
    }
    if let Some(logical) = logical {
        for declaration in logical.declarations() {
            if logical.pointers.iter().any(|binding| {
                declaration.starts_with(&format!(
                    "{} =",
                    super::super::declaration(&binding.ty, &binding.name)
                )) && !mentions.contains(&binding.name)
            }) {
                continue;
            }
            out.push(Declaration::Fixed(declaration));
        }
    }
    if let Some(incoming) = incoming {
        for declaration in incoming.declarations(&ctx.interface.stack_params) {
            out.push(Declaration::Fixed(declaration));
        }
    }
    for value in segment_bases {
        out.push(Declaration::Fixed(format!(
            "uint64_t {} = {}();",
            value.name, value.base.provider
        )));
    }
}

fn declare_machine_registers(
    input: Input<'_>,
    out: &mut Vec<Declaration>,
    declared: &mut Declared,
) {
    let Input {
        ctx,
        mentions,
        machine,
        entered,
        float_entries,
        variable_types,
        ..
    } = input;
    for (index, name) in machine {
        let ty = variable_types.get(index);
        if mentions.contains(name) && (ty.is_none() || entered.contains(index)) {
            let ty = ty.map(|ty| held_type(*index, ty, ctx));
            declared.insert(*index, ty.clone());
            if float_entries.contains(index) {
                let param = ctx
                    .interface
                    .params
                    .iter()
                    .find(|param| param.index == *index)
                    .expect("a floating formal");
                let precision = param
                    .ty
                    .held(ctx.isa, ctx.ir.float_abi)
                    .precision()
                    .expect("a floating entry representation");
                let bits = expr::float_bits(
                    crate::render::int::Printed::float(param.name.clone(), precision, 13),
                    precision,
                )
                .text;
                out.push(Declaration::Fixed(format!("uint64_t {name} = {bits};")));
            } else {
                let note = if entered.contains(index) {
                    let register = vlk_ir::ir::reg_name(ctx.isa, *index, 64);
                    format!(" /* {register} on entry */")
                } else {
                    String::new()
                };
                let text = declaration(&ty.unwrap_or(CType::U64), name);
                out.push(Declaration::Fixed(format!("{text};{note}")));
            }
        }
    }
}

/// What `index`, of type `ty`, is declared as: an integer that holds an address of the host
/// is as wide as one.
fn held_type(index: RegisterIndex, ty: &CType, ctx: &Ctx<'_>) -> CType {
    if ctx.known(index).address && ty.integer().is_some_and(|(bits, _)| bits <= 32) {
        CType::Named("uintptr_t".to_owned())
    } else {
        ty.clone()
    }
}

fn declare_call_values(input: Input<'_>, out: &mut Vec<Declaration>) {
    let Input { ctx, mentions, .. } = input;
    if let Some(declaration) = ctx.call_outputs.held_values()
        && mentions.contains(&ctx.call_outputs.temporary)
    {
        out.push(Declaration::Fixed(declaration));
    }
    for name in &ctx.call_outputs.declarations {
        if mentions.contains(name) {
            out.push(Declaration::Fixed(format!("uint64_t {name};")));
        }
    }
    for ((_, structure), name) in &ctx.call_outputs.results {
        if mentions.contains(name) {
            out.push(Declaration::Fixed(format!("{structure} {name};")));
        }
    }
}

fn declare_variables(input: Input<'_>, out: &mut Vec<Declaration>, declared: &mut Declared) {
    let Input {
        ctx,
        mentions,
        go_groups,
        vector_groups,
        variable_types,
        entered,
        ..
    } = input;
    for (index, ty) in variable_types {
        if ctx
            .interface
            .params
            .iter()
            .any(|param| param.index == *index)
            || ctx.known(*index).parameter.is_some()
            || ctx.known(*index).bound
            || entered.contains(index)
        {
            continue;
        }
        if vector_groups
            .iter()
            .any(|group| group.fields.iter().any(|(field, _)| field == index))
        {
            continue;
        }
        if go_groups
            .iter()
            .any(|group| group.fields.iter().any(|(field, _, _)| field == index))
        {
            continue;
        }
        let name = ctx.register(*index, 64);
        // What a landing pad receives is no variable of the function.
        if matches!(*index, vlk_ir::ir::EXCEPTION | vlk_ir::ir::SELECTOR)
            || !mentions.contains(&name)
        {
            continue;
        }
        let ty = &held_type(*index, ty, ctx);
        declared.insert(*index, Some(ty.clone()));
        let text = declaration(ty, &name);
        out.push(if matches!(ty, CType::Array(_)) {
            Declaration::Fixed(format!("{text};"))
        } else {
            Declaration::Variable { name, text }
        });
    }
}

fn declare_locals(input: Input<'_>, out: &mut Vec<Declaration>) {
    let Input {
        mentions,
        decls,
        ctx,
        ..
    } = input;
    for local in decls {
        if local.width == 0 || !mentions.contains(&local.name) {
            continue;
        }
        let alignment = ctx
            .ir
            .frame
            .entry_alignment
            .filter(|entry| (local.slot as u64).wrapping_add(entry.residue) % entry.modulus == 0)
            .map_or(16, |entry| entry.modulus.max(16));
        out.push(Declaration::Fixed(format!(
            "{}; /* [sp{}{:x}] */",
            match &local.ty {
                _ if !local.fields.is_empty() && local.ty.is_none() => {
                    field_layout(local, alignment)
                }
                Some(CType::Array(element)) if local.size > 0 => {
                    let size =
                        super::super::locals::scalar_storage_size(element, ctx.isa).unwrap_or(1);
                    format!(
                        "_Alignas({alignment}) {}[0x{:x}]",
                        declaration(element, &local.name),
                        local.size / i64::from(size)
                    )
                }
                Some(ty) if local.size > 0 =>
                    format!("_Alignas({alignment}) {}", declaration(ty, &local.name)),
                _ if local.size > 0 => format!(
                    "_Alignas({alignment}) uint8_t {}[0x{:x}]",
                    local.name, local.size
                ),
                Some(ty) => declaration(ty, &local.name),
                None => format!("{} {}", type_of(local.width, local.signed), local.name),
            },
            if local.slot < 0 { "-" } else { "+" },
            local.slot.unsigned_abs()
        )));
    }
}

fn field_layout(local: &super::super::locals::Local, alignment: u64) -> String {
    let mut fields = Vec::new();
    let mut end = 0;
    for field in &local.fields {
        let offset = field.slot.saturating_sub(local.slot);
        if offset > end {
            fields.push(format!("uint8_t gap_{end:x}[0x{:x}];", offset - end));
        }
        let name = field
            .name
            .rsplit('.')
            .next()
            .expect("splitting a string always yields at least one component");
        fields.push(format!(
            "{};",
            match &field.ty {
                _ if !field.views.is_empty() => union_declaration(field, name),
                Some(ty) => declaration(ty, name),
                None => format!("{} {name}", type_of(field.width, field.signed)),
            }
        ));
        end = offset.saturating_add(i64::from(field.width));
    }
    if local.size > end {
        fields.push(format!("uint8_t gap_{end:x}[0x{:x}];", local.size - end));
    }
    format!(
        "_Alignas({alignment}) struct __attribute__((packed)) {{ {} }} {}",
        fields.join(" "),
        local.name
    )
}
