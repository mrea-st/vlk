use rustc_hash::FxHashSet;

use vlk_ir::ir::{FunctionIr, StmtKind};
use vlk_types::types::{AbiPiece, CType, Param};

use super::{Symbols, abi_objects, declaration, expr, vacant_name};
use vlk_analysis::passes::abi_plan;
use vlk_types::types::sanitize;

#[derive(Clone)]
pub(super) struct Capture {
    pub register: u16,
    pub name: String,
    pub object: String,
    pub piece: AbiPiece,
    /// How the capture is declared: as the register's whole 64 bits, or,
    /// on a 32-bit target, as the word or member the register holds.
    pub ty: CType,
    parameter: usize,
    field: Option<vlk_types::types::Member>,
    parts: Vec<vlk_types::types::Member>,
    pub direct: Option<String>,
    extension: Option<vlk_types::types::Extension>,
    float: Option<(String, vlk_types::types::Precision)>,
}

#[derive(Clone)]
pub(super) struct ResultObject {
    pub name: String,
    pub ty: CType,
    pub pieces: Vec<(AbiPiece, String)>,
    pub indirect: bool,
    pub parts: Vec<Vec<vlk_types::types::Member>>,
}

#[derive(Clone)]
pub(super) struct Plan {
    pub params: Vec<(String, CType)>,
    pub captures: Vec<Capture>,
    pub pointers: Vec<abi_objects::Binding>,
    pub result: Option<ResultObject>,
    pointer_parameters: Vec<Option<usize>>,
    pub big_endian: bool,
    words: bool,
    /// The parameters the body reads under their own names, which keep them.
    fixed: Vec<usize>,
    /// The parameters that arrive in a register of their own.
    kept: Vec<Param>,
    ret: CType,
    result_address: Option<ResultAddress>,
    /// The variables the declarations of the plan set.
    pub declared: Vec<u16>,
}

/// How the body reads the address of the result object.
#[derive(Clone)]
enum ResultAddress {
    /// As the object's address, since it never replaces the parameter.
    Object(Param),
    /// Through a variable that starts as the address.
    Variable(Param),
}

pub use vlk_analysis::passes::abi_plan::prints_declaration;

impl Plan {
    /// The plan the analysis recorded for `ir`, with names for the
    /// variables the body reads the entry values through.
    pub fn named(facts: abi_plan::Plan, ir: &FunctionIr, symbols: &Symbols) -> Self {
        let declared = facts.declared().collect();
        let abi_plan::Plan {
            params,
            captures,
            pointers,
            result,
            big_endian,
            words,
            fixed,
            kept,
            ret,
            result_address,
        } = facts;
        let mut reserved = super::names::Names::over(
            [
                &symbols.reserved_names,
                &symbols.written().functions,
                &symbols.written().data,
            ],
            ir.params
                .iter()
                .map(|param| param.name.clone())
                .chain(ir.stack_params.iter().map(|param| param.name.clone()))
                .chain(
                    ir.declared_signature
                        .iter()
                        .flat_map(|signature| &signature.params)
                        .map(|(name, _)| sanitize(name)),
                )
                .chain(
                    ir.definitions
                        .iter()
                        .flat_map(|definition| definition.fields.iter().cloned()),
                ),
        );
        for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
            if let StmtKind::Assign { dest, .. } = &stmt.kind {
                reserved.insert(vlk_ir::ir::reg_name(ir.isa, dest.index, 64));
            }
        }
        let physical = |register: u16| {
            ir.params
                .iter()
                .find(|param| param.index == register)
                .expect("a physical parameter the plan keeps")
                .clone()
        };
        let mut params = params;
        for &abi_plan::Fixed { position, register } in &fixed {
            params[position].0 = match register {
                Some(register) => physical(register).name,
                None => ir
                    .stack_params
                    .iter()
                    .find(|param| param.position == position)
                    .expect("a stack parameter the plan keeps")
                    .name
                    .clone(),
            };
        }
        let kept = kept.iter().map(|param| physical(param.index)).collect();
        let fixed = fixed.into_iter().map(|fixed| fixed.position).collect();
        let object = |parameter: usize| params[parameter].0.clone();
        let mut names: Vec<Option<String>> = captures
            .iter()
            .map(|capture| match &capture.field {
                None if words => Some(physical(capture.register).name),
                None => Some(vacant_name(
                    &format!("{}_bits", object(capture.parameter)),
                    &mut reserved,
                )),
                Some(_) => None,
            })
            .collect();
        let result = result.map(|result| {
            let name = vacant_name("result", &mut reserved);
            let pieces = result
                .pieces
                .into_iter()
                .map(|piece| (piece, vacant_name("result_bits", &mut reserved)))
                .collect();
            ResultObject {
                name,
                ty: result.ty,
                pieces,
                indirect: result.indirect,
                parts: result.parts,
            }
        });
        let result_address = result_address.map(|register| {
            let address = physical(register);
            let written = ir
                .blocks
                .iter()
                .flat_map(|block| &block.stmts)
                .any(|stmt| vlk_ir::ir::visit::statement_writes(stmt).contains(&register));
            if written || result.is_none() {
                ResultAddress::Variable(address)
            } else {
                ResultAddress::Object(address)
            }
        });
        reserved.extend(
            params
                .iter()
                .map(|(name, _)| name.clone())
                .chain(result.iter().map(|result| result.name.clone()))
                .chain(
                    result
                        .iter()
                        .flat_map(|result| result.pieces.iter().map(|(_, name)| name.clone())),
                ),
        );
        for (name, capture) in names.iter_mut().zip(&captures) {
            if let (None, Some(field)) = (&*name, &capture.field) {
                let base = format!("{}_{}", object(capture.parameter), field.name);
                if vlk_types::types::reserved_identifier(&base) {
                    reserved.insert(base.clone());
                }
                *name = Some(vacant_name(&base, &mut reserved));
            }
        }
        let captures = captures
            .into_iter()
            .zip(names)
            .map(|(capture, name)| {
                let object = object(capture.parameter);
                Capture {
                    register: capture.register,
                    name: name.expect("every capture is named"),
                    direct: capture.direct.then(|| match capture.parts.as_slice() {
                        [member] => format!("{object}.{}", member.name),
                        _ => object.clone(),
                    }),
                    object,
                    piece: capture.piece,
                    ty: capture.ty,
                    parameter: capture.parameter,
                    field: capture.field,
                    parts: capture.parts,
                    extension: capture.extension,
                    float: capture.float,
                }
            })
            .collect();
        let objects: Vec<String> = pointers
            .iter()
            .map(|pointer| match pointer.parameter {
                Some(parameter) => object(parameter),
                None => result
                    .as_ref()
                    .expect("an indirect result object")
                    .name
                    .clone(),
            })
            .collect();
        let pointer_parameters = pointers.iter().map(|pointer| pointer.parameter).collect();
        let pointers = abi_objects::bindings(ir, &pointers, &objects, symbols);
        Self {
            params,
            captures,
            pointers,
            result,
            pointer_parameters,
            big_endian,
            words,
            fixed,
            kept,
            ret,
            result_address,
            declared,
        }
    }

    /// The registers the body reads the parameters through: those that
    /// carry a parameter whole, the words captured from the others and
    /// the addresses of the objects passed in memory.
    pub fn entry_params(&self) -> Vec<Param> {
        self.kept
            .iter()
            .cloned()
            .chain(
                self.result_address
                    .iter()
                    .map(|address| match (address, &self.result) {
                        (ResultAddress::Object(param), Some(result)) => Param {
                            name: format!("(&{})", result.name),
                            ..param.clone()
                        },
                        (ResultAddress::Object(param) | ResultAddress::Variable(param), _) => {
                            param.clone()
                        }
                    }),
            )
            .chain(self.captures.iter().map(|capture| Param {
                index: capture.register,
                name: capture.name.clone(),
                ty: capture.ty.clone(),
            }))
            .chain(self.pointers.iter().map(|binding| Param {
                index: binding.register,
                name: binding.name.clone(),
                ty: CType::pointer_to(CType::int(1, false)),
            }))
            .collect()
    }

    /// Whether the stack arguments keep their own names: on a 32-bit
    /// target a scalar there is its parameter.
    pub fn keeps_stack_params(&self) -> bool {
        self.words
    }

    pub fn ret_type(&self) -> &CType {
        &self.ret
    }

    pub fn resolve_names(
        &mut self,
        mut reserved: FxHashSet<String>,
        types: impl IntoIterator<Item = String>,
    ) {
        reserved.extend(self.captures.iter().map(|capture| capture.name.clone()));
        reserved.extend(self.pointers.iter().map(|binding| binding.name.clone()));
        reserved.extend(
            self.result
                .iter()
                .flat_map(|result| result.pieces.iter().map(|(_, name)| name.clone())),
        );
        for ty in types
            .into_iter()
            .chain(self.params.iter().map(|(_, ty)| ty.to_string()))
            .chain(self.result.iter().map(|result| result.ty.to_string()))
        {
            let mut tag = false;
            for word in ty
                .split(|character: char| !character.is_ascii_alphanumeric() && character != '_')
                .filter(|word| !word.is_empty())
            {
                if tag {
                    tag = false;
                } else if matches!(word, "struct" | "union" | "enum") {
                    tag = true;
                } else {
                    reserved.insert(word.to_owned());
                }
            }
        }
        reserved.extend(
            self.fixed
                .iter()
                .map(|&position| self.params[position].0.clone()),
        );
        let mut rename = Vec::new();
        for (position, (name, _)) in self.params.iter_mut().enumerate() {
            if self.fixed.contains(&position) {
                reserved.insert(name.clone());
                continue;
            }
            if name.is_empty() || name.starts_with(|character: char| character.is_ascii_digit()) {
                *name = format!("arg_{position}");
                rename.push(position);
                continue;
            }
            if !reserved.insert(name.clone()) || vlk_types::types::reserved_identifier(name) {
                rename.push(position);
            }
        }
        for position in rename {
            let name = &mut self.params[position].0;
            *name = vacant_name(name, &mut reserved);
        }
        if let Some(result) = &mut self.result {
            result.name = vacant_name(&result.name, &mut reserved);
        }
        for capture in &mut self.captures {
            capture.object = self.params[capture.parameter].0.clone();
            if capture.direct.is_some() {
                capture.direct = Some(match capture.parts.as_slice() {
                    [member] => format!("{}.{}", capture.object, member.name),
                    _ => capture.object.clone(),
                });
            }
        }
        for (binding, parameter) in self.pointers.iter_mut().zip(&self.pointer_parameters) {
            binding.object = match parameter {
                Some(parameter) => self.params[*parameter].0.clone(),
                None => self
                    .result
                    .as_ref()
                    .expect("an indirect result object")
                    .name
                    .clone(),
            };
        }
    }

    /// Whether `register` captures an entry word declared as an integer.
    pub fn integer_capture(&self, register: u16) -> bool {
        self.captures
            .iter()
            .any(|capture| capture.register == register && capture.ty.integer().is_some())
    }

    fn word(&self) -> u64 {
        if self.words { 4 } else { 8 }
    }

    /// The type the result's register words are declared with: those of
    /// a 32-bit target hold four bytes.
    pub fn result_word(&self, piece: &AbiPiece) -> u8 {
        if self.words && piece.bytes <= 4 { 4 } else { 8 }
    }

    pub fn reserved_names(&self) -> Vec<String> {
        self.params
            .iter()
            .map(|(name, _)| name.clone())
            .chain(self.result.iter().map(|result| result.name.clone()))
            .chain(
                self.result
                    .iter()
                    .flat_map(|result| result.pieces.iter().map(|(_, name)| name.clone())),
            )
            .collect()
    }
    pub fn param_types(&self) -> impl Iterator<Item = &CType> {
        self.params.iter().map(|(_, ty)| ty)
    }

    pub fn signature(&self) -> String {
        let params: Vec<_> = self
            .params
            .iter()
            .map(|(name, ty)| declaration(ty, name))
            .collect();
        if params.is_empty() {
            "void".to_owned()
        } else {
            params.join(", ")
        }
    }

    pub fn declarations(&self) -> Vec<String> {
        let mut declarations = Vec::new();
        if let Some(result) = &self.result {
            declarations.push(format!(
                "{} = {{0}};",
                declaration(&result.ty, &result.name)
            ));
            if let Some(ResultAddress::Variable(address)) = &self.result_address {
                declarations.push(format!(
                    "{} = &{};",
                    declaration(&address.ty, &address.name),
                    result.name
                ));
            }
        }
        for capture in &self.captures {
            if capture.direct.is_some() {
                continue;
            }
            if let Some(field) = &capture.field {
                declarations.push(format!(
                    "{} = {}.{};",
                    declaration(&capture.ty, &capture.name),
                    capture.object,
                    field.name
                ));
                continue;
            }
            let ty = &self.params[capture.parameter].1;
            if let Some((path, precision)) = &capture.float {
                declarations.push(format!(
                    "uint64_t {} = {};",
                    capture.name,
                    expr::float_bits(format!("{}{path}", capture.object), *precision).text
                ));
                continue;
            }
            if let Some(extension) = capture.extension {
                declarations.push(format!(
                    "uint64_t {} = ({}){};",
                    capture.name,
                    vlk_types::types::type_of(extension.bits / 8, extension.signed),
                    capture.object
                ));
                continue;
            }
            if let Some((bits, signed)) = ty.integer()
                && matches!(bits, 8 | 16 | 32 | 64)
                && !ty.is_bool()
                && capture.piece.object_offset == 0
                && capture.piece.bytes == u64::from(bits / 8)
            {
                let value = if signed && bits < 64 {
                    format!(
                        "({}){}",
                        vlk_types::types::type_of((bits / 8) as u8, false),
                        capture.object
                    )
                } else {
                    capture.object.clone()
                };
                declarations.push(format!("uint64_t {} = {value};", capture.name));
                continue;
            }
            let word = declaration(&capture.ty, &capture.name);
            if let [member] = capture.parts.as_slice()
                && member.ty == capture.ty
            {
                declarations.push(format!("{word} = {}.{};", capture.object, member.name));
                continue;
            }
            let word_bytes = match capture.ty.integer() {
                Some((bits, false)) => u64::from(bits / 8),
                _ => 0,
            };
            if !capture.parts.is_empty() && word_bytes > 0 {
                let unsigned = vlk_types::types::type_of(word_bytes as u8, false);
                let parts: Vec<_> = capture
                    .parts
                    .iter()
                    .map(|member| {
                        let access = format!("{}.{}", capture.object, member.name);
                        let value = match member.ty.precision() {
                            Some(precision) => expr::float_bits(access, precision).text,
                            None if member.width != word_bytes
                                && member.ty.integer().is_some_and(|(_, signed)| signed) =>
                            {
                                format!(
                                    "({}){access}",
                                    vlk_types::types::type_of(member.width as u8, false)
                                )
                            }
                            None => access,
                        };
                        let offset = capture.piece.start(word_bytes, self.big_endian)
                            + member.offset as u64
                            - capture.piece.object_offset;
                        let shift = if self.big_endian {
                            (word_bytes - offset - member.width) * 8
                        } else {
                            offset * 8
                        };
                        if shift == 0 {
                            value
                        } else {
                            format!("({unsigned}){value} << {shift}")
                        }
                    })
                    .collect();
                declarations.push(format!("{word} = {};", parts.join(" | ")));
                continue;
            }
            declarations.push(format!("{word} = 0;"));
            let address = if capture.piece.object_offset == 0 {
                format!("&{}", capture.object)
            } else {
                format!(
                    "(unsigned char *)&{} + 0x{:x}",
                    capture.object, capture.piece.object_offset
                )
            };
            let start = capture.piece.start(self.word(), self.big_endian);
            let word = if start == 0 {
                format!("&{}", capture.name)
            } else {
                format!("(unsigned char *)&{} + 0x{start:x}", capture.name)
            };
            declarations.push(format!(
                "__builtin_memcpy({word}, {address}, {});",
                capture.piece.bytes
            ));
        }
        for binding in &self.pointers {
            if binding.offset == 0 {
                declarations.push(format!(
                    "uint8_t *{} = (uint8_t *)&{};",
                    binding.name, binding.object
                ));
            } else {
                declarations.push(format!(
                    "uint8_t *{} = (uint8_t *)&{} + 0x{:x};",
                    binding.name, binding.object, binding.offset
                ));
            }
        }
        declarations
    }
}

#[cfg(test)]
mod tests;
