use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::FunctionIr;
use vlk_types::types::{AbiPiece, CType, Param};

use super::names::Names;
use super::{abi_objects, declaration, expr, vacant_name};
use vlk_analysis::passes::abi_plan;

#[derive(Clone)]
pub(super) struct Capture {
    pub register: RegisterIndex,
    /// Its variable, or the parameter or member itself where it reads as that.
    pub name: String,
    pub object: String,
    pub piece: AbiPiece,
    /// How the capture is declared: as the register's whole 64 bits, or,
    /// on a 32-bit target, as the word or member the register holds.
    pub ty: CType,
    parameter: usize,
    field: Option<vlk_types::types::Member>,
    parts: Vec<vlk_types::types::Member>,
    pub direct: bool,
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
    pub big_endian: bool,
    words: bool,
    /// The parameters that arrive in a register of their own.
    kept: Vec<Param>,
    ret: CType,
    result_address: Option<ResultAddress>,
    /// The variables the declarations of the plan set.
    pub declared: Vec<RegisterIndex>,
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

/// The bits of the float `access` names.
fn bits_of(access: String, precision: vlk_types::types::Precision) -> String {
    let value = super::int::Printed::float(access, precision, 13);
    expr::float_bits(value, precision).text
}

fn physical(ir: &FunctionIr, register: RegisterIndex) -> Param {
    ir.declaration
        .params
        .iter()
        .find(|param| param.index == register)
        .expect("a physical parameter the plan keeps")
        .clone()
}

/// Names the logical parameters of `plan` as the source does where C and the names in
/// `taken` allow it.
pub(super) fn name_parameters(plan: &mut abi_plan::Plan, ir: &FunctionIr, taken: &mut Names<'_>) {
    for &abi_plan::Fixed { position, register } in &plan.fixed {
        plan.params[position].0 = match register {
            Some(register) => physical(ir, register).name,
            None => ir
                .declaration
                .stack_params
                .iter()
                .find(|param| param.position == position)
                .expect("a stack parameter the plan keeps")
                .name
                .clone(),
        };
        taken.insert(plan.params[position].0.clone());
    }
    if plan.words {
        taken.extend(
            plan.captures
                .iter()
                .filter(|capture| capture.field.is_none())
                .map(|capture| physical(ir, capture.register).name),
        );
    }
    let mut rename = Vec::new();
    for (position, (name, _)) in plan.params.iter_mut().enumerate() {
        if plan.fixed.iter().any(|fixed| fixed.position == position) {
            continue;
        }
        if name.is_empty() || name.starts_with(|character: char| character.is_ascii_digit()) {
            *name = format!("arg_{position}");
            rename.push(position);
        } else if !taken.insert(name.clone()) || vlk_types::types::reserved_identifier(name) {
            rename.push(position);
        }
    }
    for position in rename {
        let name = &mut plan.params[position].0;
        *name = vacant_name(name, taken);
    }
}

impl Capture {
    /// Whether the register holds the parameter extended to all its bits, as a parameter
    /// is said to arrive.
    pub fn extended(&self) -> bool {
        self.direct && self.extension.is_some()
    }
}

impl Plan {
    /// The plan the analysis recorded for `ir`, its parameters named by
    /// [`name_parameters`], with names for the variables the body reads the entry
    /// values through.
    pub fn named(facts: abi_plan::Plan, ir: &FunctionIr, names: &mut Names<'_>) -> Self {
        let declared = facts.declared().collect();
        let abi_plan::Plan {
            params,
            captures,
            pointers,
            result,
            big_endian,
            words,
            fixed: _,
            kept,
            ret,
            result_address,
        } = facts;
        let kept = kept.iter().map(|param| physical(ir, param.index)).collect();
        let object = |parameter: usize| params[parameter].0.clone();
        let mut captured: Vec<Option<String>> = captures
            .iter()
            .map(|capture| match &capture.field {
                Some(member) if capture.direct => {
                    Some(format!("{}.{}", object(capture.parameter), member.name))
                }
                None if capture.direct => Some(match capture.parts.as_slice() {
                    [member] => format!("{}.{}", object(capture.parameter), member.name),
                    _ => object(capture.parameter),
                }),
                None if words => Some(physical(ir, capture.register).name),
                None => Some(vacant_name(
                    &format!("{}_bits", object(capture.parameter)),
                    names,
                )),
                Some(_) => None,
            })
            .collect();
        let result = result.map(|result| {
            let name = vacant_name("result", names);
            let pieces = result
                .pieces
                .into_iter()
                .map(|piece| (piece, vacant_name("result_bits", names)))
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
            let address = physical(ir, register);
            let written = ir
                .code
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
        for (name, capture) in captured.iter_mut().zip(&captures) {
            if let (None, Some(field)) = (&*name, &capture.field) {
                let base = format!("{}_{}", object(capture.parameter), field.name);
                if vlk_types::types::reserved_identifier(&base) {
                    names.insert(base.clone());
                }
                *name = Some(vacant_name(&base, names));
            }
        }
        let captures = captures
            .into_iter()
            .zip(captured)
            .map(|(capture, name)| {
                let object = object(capture.parameter);
                Capture {
                    register: capture.register,
                    name: name.expect("every capture is named"),
                    direct: capture.direct,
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
        let pointers = abi_objects::bindings(&pointers, &objects, names);
        Self {
            params,
            captures,
            pointers,
            result,
            big_endian,
            words,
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

    /// Whether `register` captures an entry word declared as an integer.
    pub fn integer_capture(&self, register: RegisterIndex) -> bool {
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
            if capture.direct {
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
                    bits_of(format!("{}{path}", capture.object), *precision)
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
                            Some(precision) => bits_of(access, precision),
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
