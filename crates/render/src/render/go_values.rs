use rustc_hash::FxHashSet;
use std::collections::BTreeMap;

use super::Symbols;
use super::names::vacant_name;
use super::places::Variable;
use vlk_ir::ir::{Call, Expr, FunctionIr, StmtKind};
use vlk_types::types::{CType, Convention};

/// The longest name taken from the types of an interface table as it is: a longer one is
/// cut and ends in the address, which tells it from others.
const NAME: usize = 48;

pub(super) struct Group {
    pub(super) name: String,
    pub(super) ty: &'static str,
    pub(super) fields: Vec<(u16, String, CType)>,
    pub(super) initial: Vec<String>,
    pub(super) stack_fields: Vec<(String, String, CType)>,
}

/// `type_main_Rect` for `main.Rect`, `type_ptr_main_Rect`, `type_slice_string`; a name
/// another descriptor has, or a long one, ends with the address. Interface tables read
/// as `itab_ptr_os_File_io_Writer`.
pub(super) fn type_names(image: &vlk_loader::loader::Image) -> Vec<(u64, String)> {
    if !image.go {
        return Vec::new();
    }
    let types = image.go_types();
    let mut taken = rustc_hash::FxHashSet::default();
    let described = types
        .names
        .iter()
        .map(|(address, name)| (*address, type_identifier(name)));
    // An interface table reads as its type, then the interface.
    let tables = types.tables.iter().map(|(address, (interface, ty))| {
        let part = |descriptor: &u64| {
            let identifier = type_identifier(&types.names[descriptor]);
            identifier
                .strip_prefix("type")
                .unwrap_or(&identifier)
                .to_owned()
        };
        (*address, format!("itab{}{}", part(ty), part(interface)))
    });
    described
        .chain(tables)
        .map(|(address, mut identifier)| {
            if identifier.len() > NAME {
                identifier.truncate(NAME);
                identifier = format!("{}_{address:x}", identifier.trim_end_matches('_'));
            } else if taken.contains(&identifier) {
                identifier = format!("{identifier}_{address:x}");
            }
            taken.insert(identifier.clone());
            (address, identifier)
        })
        .collect()
}

fn type_identifier(name: &str) -> String {
    let mut identifier = String::from("type");
    let word = |identifier: &mut String, text: &str| {
        if !identifier.ends_with('_') {
            identifier.push('_');
        }
        identifier.push_str(text);
    };
    let mut rest = name;
    while let Some(c) = rest.chars().next() {
        let mut taken = c.len_utf8();
        if c == '*' {
            word(&mut identifier, "ptr_");
        } else if let Some(after) = rest.strip_prefix("[]") {
            word(&mut identifier, "slice_");
            taken = rest.len() - after.len();
        } else if c == '['
            && let Some(end) = rest.find(']')
            && rest[1..end].bytes().all(|byte| byte.is_ascii_digit())
            && end > 1
        {
            word(&mut identifier, &format!("array{}_", &rest[1..end]));
            taken = end + 1;
        } else if c.is_ascii_alphanumeric() {
            if identifier == "type" {
                identifier.push('_');
            }
            identifier.push(c);
        } else if !identifier.ends_with('_') {
            identifier.push('_');
        }
        rest = &rest[taken..];
    }
    identifier.trim_end_matches('_').to_owned()
}

pub(crate) fn shape(name: &str) -> Option<&'static str> {
    match name {
        "runtime.printstring" => Some("struct go_string"),
        "runtime.printslice" => Some("struct go_slice"),
        "runtime.printiface" | "runtime.printeface" => Some("struct go_iface"),
        _ => None,
    }
}

pub(super) fn groups(
    ir: &FunctionIr,
    symbols: &Symbols,
    types: &mut BTreeMap<u16, CType>,
    reserved: &mut super::names::Names<'_>,
) -> Vec<Group> {
    if !matches!(
        ir.declaration.convention,
        Convention::GoAmd64 | Convention::GoArm64 | Convention::GoAbi0 | Convention::GoAbi0Arm64
    ) {
        return Vec::new();
    }
    let mut candidates = Vec::new();
    if let Some(ty) = ir.name.as_deref().and_then(shape) {
        candidates.push((
            ty,
            ir.declaration
                .params
                .iter()
                .map(|param| Expr::reg(param.index, 64))
                .collect::<Vec<_>>(),
        ));
    }
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        if let StmtKind::Call(Call {
            target: Some(target),
            args: Some(args),
            ..
        }) = &stmt.kind
            && let Some(ty) = symbols.go_value_shapes.get(target)
            && let Some(ty) = shape(ty)
        {
            candidates.push((ty, args.clone()));
        }
    }
    let mut stack_group = None;
    if ir.declaration.params.is_empty()
        && let Some(ty) = ir.name.as_deref().and_then(shape)
    {
        let fields = vlk_loader::loader::go::types::shape_fields(ty);
        if ir.declaration.stack_params.len() == fields.len()
            && ir.declaration.stack_params.iter().all(|param| {
                param.size == 8 && param.ty.integer().is_some_and(|(bits, _)| bits == 64)
            })
            && ir
                .declaration
                .stack_params
                .windows(2)
                .all(|pair| pair[0].offset.checked_add(8) == Some(pair[1].offset))
        {
            let name = vacant_name(ty.trim_start_matches("struct go_"), reserved);
            let mut group = Group {
                name,
                ty,
                fields: Vec::new(),
                initial: Vec::new(),
                stack_fields: Vec::new(),
            };
            for (param, (field, field_ty, _)) in ir.declaration.stack_params.iter().zip(fields) {
                group
                    .initial
                    .push(initializer(field, &field_ty, &param.name, &param.ty));
                group.stack_fields.push((
                    param.name.clone(),
                    format!("{}.{field}", group.name),
                    field_ty,
                ));
            }
            stack_group = Some(group);
        }
    }
    let parameter_variables = vlk_analysis::passes::parameters::parameter_variables(ir);
    let mut used = FxHashSet::default();
    let mut groups = Vec::new();
    for (ty, args) in candidates {
        let fields = vlk_loader::loader::go::types::shape_fields(ty);
        if args.len() != fields.len() {
            continue;
        }
        let mut indices = Vec::new();
        for arg in &args {
            let Expr::Reg { index, width: 64 } = arg else {
                break;
            };
            let known = types.get(index).or_else(|| {
                ir.declaration
                    .params
                    .iter()
                    .find(|param| param.index == *index)
                    .map(|param| &param.ty)
            });
            if used.contains(index)
                || indices.contains(index)
                || !known.is_some_and(|ty| {
                    ty.is_pointer() || ty.integer().is_some_and(|(bits, _)| bits == 64)
                })
            {
                break;
            }
            indices.push(*index);
        }
        if indices.len() != fields.len() {
            continue;
        }
        let name = vacant_name(ty.trim_start_matches("struct go_"), reserved);
        let mut group = Group {
            name,
            ty,
            fields: Vec::new(),
            initial: Vec::new(),
            stack_fields: Vec::new(),
        };
        for (index, (field, field_ty, _)) in indices.into_iter().zip(fields) {
            let parameter = parameter_variables.get(&index).copied().unwrap_or(index);
            if let Some(param) = ir
                .declaration
                .params
                .iter()
                .find(|param| param.index == parameter)
            {
                group
                    .initial
                    .push(initializer(field, &field_ty, &param.name, &param.ty));
            }
            types.insert(index, field_ty.clone());
            used.insert(index);
            group
                .fields
                .push((index, format!("{}.{field}", group.name), field_ty));
        }
        groups.push(group);
    }
    groups.extend(stack_group);
    groups
}

pub(super) fn definitions(groups: &[Group]) -> Vec<super::unit::Definition> {
    vlk_loader::loader::go::types::shapes()
        .iter()
        .filter(|definition| groups.iter().any(|group| group.ty == definition.name))
        .map(|definition| {
            super::unit::Definition::record(
                &definition.name,
                format!(
                    "{} {{ {} }};",
                    definition.name,
                    definition.members.join(" ")
                ),
                [],
            )
        })
        .collect()
}

pub(super) fn bind_stack(groups: &[Group], ctx: &mut super::Ctx<'_>) {
    for group in groups {
        for (source, name, ty) in &group.stack_fields {
            for variable in ctx
                .places
                .values_mut()
                .filter_map(|place| place.variable.as_mut())
                .filter(|variable| variable.name == *source)
            {
                *variable = Variable::new(name.clone(), 8, ty.clone());
            }
            let addresses = ctx.places.values_mut().flat_map(|place| {
                let parts = place.parts.iter_mut().map(|part| &mut part.address);
                place.address.iter_mut().chain(parts)
            });
            for part in addresses {
                let pattern = format!("&{source}");
                let mut replaced = String::new();
                let mut rest = part.as_str();
                while let Some((before, after)) = rest.split_once(&pattern) {
                    replaced.push_str(before);
                    if after.starts_with(|c: char| c.is_ascii_alphanumeric() || c == '_') {
                        replaced.push_str(&pattern);
                    } else {
                        replaced.push('&');
                        replaced.push_str(name);
                    }
                    rest = after;
                }
                replaced.push_str(rest);
                *part = replaced;
            }
            for read in ctx
                .places
                .values_mut()
                .flat_map(|place| &mut place.parts)
                .filter_map(|part| part.read.as_mut())
            {
                if read.name == *source {
                    read.name = if ty.is_pointer() {
                        format!("(uint64_t)(uintptr_t){name}")
                    } else {
                        name.clone()
                    };
                    read.signed = !ty.is_pointer();
                }
            }
        }
    }
}

/// Whether `ty` points to code, which C converts to a pointer to data only through
/// an integer.
fn code(ty: &CType) -> bool {
    matches!(ty, CType::Pointer(target) if matches!(**target, CType::Function { .. }))
}

fn initializer(field: &str, ty: &CType, source: &str, source_ty: &CType) -> String {
    let value = if source_ty == ty {
        source.to_owned()
    } else if ty.is_pointer() && (!source_ty.is_pointer() || code(source_ty) != code(ty)) {
        format!("({ty})(uintptr_t){source}")
    } else {
        format!("({ty}){source}")
    };
    format!(".{field} = {value}")
}

#[cfg(test)]
mod tests {
    use super::*;
    use vlk_base::target::Isa;
    use vlk_ir::ir::Stmt;
    use vlk_types::types::{CallKind, Param};

    #[test]
    fn go_structures_have_their_layout_in_c() {
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../tests/fixtures/go_probe");
        let image = vlk_analysis::lift::load(std::path::Path::new(path)).unwrap();
        let types = vlk_loader::loader::go::types::read(&image);
        let (mut units, mut checks) = (Vec::new(), String::new());
        for layout in types.layouts.values() {
            let name = &layout.definition.name;
            let read = |member: &&vlk_types::types::Member| {
                member.width == 8 && member.ty.integer().is_some()
            };
            let Some(member) = layout.members.iter().find(read) else {
                continue;
            };
            let value = Expr::Load {
                addr: Box::new(Expr::bin(
                    vlk_ir::ir::BinOp::Add,
                    Expr::reg(7, 64),
                    Expr::number(member.offset as u64),
                )),
                width: 8,
                signed: false,
            };
            let mut ir = FunctionIr::single_block(Isa::X86_64, vec![Stmt::ret(value)]);
            ir.name = Some("field".into());
            ir.declaration.ret_type = CType::U64;
            ir.declaration.params.push(Param {
                index: 7,
                name: "record".into(),
                ty: CType::pointer_to(CType::Named(name.clone())),
            });
            ir.types.members.clone_from(&layout.members);
            ir.types.definitions = vlk_loader::loader::go::types::shapes();
            ir.types.definitions.extend(layout.held.iter().cloned());
            ir.types.definitions.push(layout.definition.clone());
            let symbols = Symbols::default();
            let symbols = crate::render::FunctionSymbols::new(&symbols);
            let unit = crate::render::render_with_symbols(&ir, &[], &symbols, &[], None).unwrap();
            let code = unit.code();
            assert!(code.contains(&format!("record->{}", member.name)), "{code}");
            units.push(unit);
            let size = layout.definition.size;
            checks += &format!("_Static_assert(sizeof({name}) == {size}, \"\");\n");
            for member in &layout.members {
                let (field, offset) = (&member.name, member.offset);
                checks += &format!(
                    "_Static_assert(offsetof({name}, {field}) == {offset}, \"{field}\");\n"
                );
            }
        }
        assert!(types.layouts.values().any(|layout| !layout.held.is_empty()));
        let definitions = crate::render::joined(&units).declarations;
        assert_eq!(definitions.matches("struct go_string {").count(), 1);
        let source = format!("#include <stdint.h>\n#include <stddef.h>\n{definitions}\n{checks}");
        let mut compiler = std::process::Command::new("clang")
            .args(["-std=c11", "-fsyntax-only", "-x", "c", "-"])
            .stdin(std::process::Stdio::piped())
            .stderr(std::process::Stdio::piped())
            .spawn()
            .unwrap();
        let mut input = compiler.stdin.take().unwrap();
        std::io::Write::write_all(&mut input, source.as_bytes()).unwrap();
        drop(input);
        let output = compiler.wait_with_output().unwrap();
        let errors = String::from_utf8_lossy(&output.stderr);
        assert!(output.status.success(), "{errors}");
    }

    #[test]
    fn an_initializer_casts_only_a_value_of_another_type() {
        let int = CType::int(8, true);
        let bytes = CType::pointer_to(CType::int(1, false));
        let opaque = CType::pointer_to(CType::Void);
        assert_eq!(initializer("len", &int, "a1", &int), ".len = a1");
        assert_eq!(
            initializer("ptr", &bytes, "a0", &int),
            ".ptr = (uint8_t *)(uintptr_t)a0"
        );
        assert_eq!(
            initializer("ptr", &bytes, "a0", &opaque),
            ".ptr = (uint8_t *)a0"
        );
        let function = CType::pointer_to(CType::Function {
            params: Vec::new(),
            ret: Box::new(CType::Void),
            variadic: false,
            convention: Convention::SysV,
        });
        assert_eq!(
            initializer("ptr", &bytes, "f", &function),
            ".ptr = (uint8_t *)(uintptr_t)f"
        );
        assert_eq!(
            initializer("len", &int, "a1", &CType::int(8, false)),
            ".len = (int64_t)a1"
        );
    }

    #[test]
    fn unrelated_repeated_or_narrow_words_keep_scalar_storage() {
        for (known, args) in [
            (false, vec![Expr::reg(0, 64), Expr::reg(3, 64)]),
            (true, vec![Expr::reg(0, 64), Expr::reg(0, 64)]),
            (true, vec![Expr::reg(0, 32), Expr::reg(3, 64)]),
        ] {
            let mut ir = FunctionIr::single_block(
                Isa::X86_64,
                vec![
                    Stmt {
                        at: None,
                        kind: StmtKind::Call(Call {
                            target: Some(10),
                            args: Some(args),
                            floats_named: true,
                            clobbers: Some(Default::default()),
                            ..Call::new(CallKind::Invoke, Convention::GoAmd64)
                        }),
                    },
                    Stmt::ret(Expr::number(0)),
                ],
            );
            ir.declaration.convention = Convention::GoAmd64;
            ir.declaration.ret_type = CType::U64;
            ir.declaration.params = [0, 3]
                .into_iter()
                .enumerate()
                .map(|(i, index)| Param {
                    index,
                    name: format!("a{i}"),
                    ty: CType::U64,
                })
                .collect();
            let symbols = Symbols {
                functions: [(10, "print_words".into())].into_iter().collect(),
                go_value_shapes: if known {
                    [(10, "runtime.printstring".into())].into_iter().collect()
                } else {
                    Default::default()
                },
                ..Default::default()
            };
            let code = crate::render::render(&ir, &[], &symbols, &[]);
            assert!(!code.contains("struct go_string"), "{code}");
            assert!(code.contains("print_words("), "{code}");
        }
    }
}

#[cfg(test)]
mod type_name_tests {
    #[test]
    fn go_type_names_read_as_identifiers() {
        for (name, identifier) in [
            ("main.Rect", "type_main_Rect"),
            ("*main.Rect", "type_ptr_main_Rect"),
            ("[]string", "type_slice_string"),
            ("[4]uint8", "type_array4_uint8"),
            ("**[]*int", "type_ptr_ptr_slice_ptr_int"),
            ("map[string]int", "type_map_string_int"),
            ("func(int, string) error", "type_func_int_string_error"),
            (
                "struct { F uintptr; X0 *int }",
                "type_struct_F_uintptr_X0_ptr_int",
            ),
            ("interface {}", "type_interface"),
            ("internal/abi.Type", "type_internal_abi_Type"),
            ("型", "type"),
        ] {
            assert_eq!(super::type_identifier(name), identifier, "{name}");
        }
    }

    #[test]
    fn fixture_type_descriptors_have_distinct_names() {
        for file in ["go_probe", "go_probe_arm64", "go_probe_arm64_1_27"] {
            let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
                .join("tests/fixtures")
                .join(file);
            let image = vlk_analysis::lift::load(&path).unwrap();
            let names = super::type_names(&image);
            assert!(names.len() >= 400, "{file}: {}", names.len());
            let distinct: rustc_hash::FxHashSet<&String> =
                names.iter().map(|(_, name)| name).collect();
            assert_eq!(distinct.len(), names.len(), "{file}");
            for wanted in [
                "type_string",
                "type_int",
                "type_ptr_runtime_g",
                "type_error",
            ] {
                assert!(
                    distinct.iter().any(|name| *name == wanted),
                    "{file}: {wanted}"
                );
            }
            for (_, name) in &names {
                assert!(
                    name.len() <= 66
                        && name
                            .bytes()
                            .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_'),
                    "{file}: {name}"
                );
            }
        }
    }
}
