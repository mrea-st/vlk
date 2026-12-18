use rustc_hash::FxHashSet;

use vlk_ir::ir::{FunctionIr, Stmt};
use vlk_types::types::{
    AbiLocation, AbiPiece, AbiProfile, CType, Param, Passing, RegisterClass, ValueAbi,
};

use super::{Symbols, abi_objects, declaration, expr, vacant_name};
use vlk_types::types::sanitize;

mod fields;
mod words;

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
    field: Option<String>,
    parts: Vec<vlk_types::types::Member>,
    pub direct: Option<String>,
}

#[derive(Clone)]
pub(super) struct ResultObject {
    pub name: String,
    pub ty: CType,
    pub pieces: Vec<(AbiPiece, String)>,
    pub indirect: bool,
    pub fields: Vec<String>,
    pub parts: Vec<Vec<vlk_types::types::Member>>,
}

#[derive(Clone)]
pub(super) struct Plan {
    pub params: Vec<(String, CType)>,
    pub variadic: bool,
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
}

pub(super) fn mask(value: &ValueAbi, piece: &AbiPiece) -> u64 {
    let start = piece.object_offset * 8;
    let end = start + piece.bytes * 8;
    let mut mask = 0;
    for &(offset, count) in &value.defined_bits {
        let low = offset.max(start);
        let high = (offset + count).min(end);
        if low < high {
            let bits = high - low;
            let range = u64::MAX >> (64 - bits);
            mask |= range << (low - start);
        }
    }
    mask
}

fn logical_type(ty: &CType, value: &ValueAbi, returned: bool) -> Option<CType> {
    if value.aggregate {
        return Some(ty.clone());
    }
    let wide_signed = match ty {
        CType::Int { bytes: 16, signed } => Some(*signed),
        CType::Named(name) => match name.split_whitespace().collect::<Vec<_>>().as_slice() {
            ["__int128"] | ["signed", "__int128"] | ["__int128", "signed"] => Some(true),
            ["unsigned", "__int128"] | ["__int128", "unsigned"] => Some(false),
            _ => None,
        },
        _ => None,
    };
    if value.size > 8 || wide_signed.is_some() {
        let Some(signed) = wide_signed else {
            return None;
        };
        if value.size != 16
            || value.alignment != 16
            || !matches!(value.defined_bits.as_slice(), [(0, 128)])
        {
            return None;
        }
        let Passing::Direct(pieces) = &value.passing else {
            return None;
        };
        let registers = pieces.len() == 2
            && pieces[0].location != pieces[1].location
            && pieces.iter().enumerate().all(|(index, piece)| {
                matches!(piece.location, AbiLocation::Register(_))
                    && piece.class == Some(RegisterClass::Integer)
                    && piece.object_offset == index as u64 * 8
                    && piece.bytes == 8
            });
        let stack = !returned
            && matches!(
                pieces.as_slice(),
                [AbiPiece {
                    location: AbiLocation::Stack(_),
                    object_offset: 0,
                    bytes: 16,
                    class: None,
                }]
            );
        if !registers && !stack {
            return None;
        }
        return Some(CType::Named(
            if signed {
                "__int128"
            } else {
                "unsigned __int128"
            }
            .to_owned(),
        ));
    }
    if ty
        .integer()
        .is_some_and(|(bits, _)| u64::from(bits) != value.size * 8)
    {
        return None;
    }
    Some(ty.clone())
}

struct ValidatedAbi<'ir> {
    signature: &'ir vlk_types::types::DeclaredSignature,
    params: Vec<(String, CType)>,
    ret: CType,
    demanded: rustc_hash::FxHashMap<u16, u64>,
    captured: FxHashSet<u16>,
    /// The words whose padding the body reads.
    padded: FxHashSet<u16>,
}

/// Whether the definition is printed with the parameters its declaration
/// gives rather than those the analysis recovered.
#[must_use]
pub fn prints_declaration(ir: &FunctionIr) -> bool {
    validate(ir).is_some()
}

fn validate(ir: &FunctionIr) -> Option<ValidatedAbi<'_>> {
    let Some(signature) = ir.declared_signature.as_ref() else {
        return None;
    };
    let Ok(abi) = signature.abi.as_ref() else {
        return None;
    };
    if signature.params.len() != abi.arguments.len()
        || !abi
            .arguments
            .iter()
            .chain(&abi.result)
            .any(|value| value.aggregate)
        || signature.variadic
        || (abi.profile != AbiProfile::Aapcs32
            && ir
                .blocks
                .iter()
                .flat_map(|block| &block.stmts)
                .any(|stmt| matches!(stmt, Stmt::Call { .. })))
    {
        return None;
    }
    for (ty, value) in signature
        .params
        .iter()
        .map(|(_, ty)| ty)
        .zip(&abi.arguments)
        .chain(abi.result.iter().map(|value| (&signature.ret, value)))
    {
        if value.validate().is_err() {
            return None;
        }
        if value.aggregate {
            let Some(definition) = ir
                .definitions
                .iter()
                .find(|definition| definition.name == ty.to_string())
            else {
                return None;
            };
            if definition.size != value.size
                || definition.alignment != Some(value.alignment)
                || !definition.compatible_profiles.contains(&abi.profile)
            {
                return None;
            }
        }
    }
    let params: Option<Vec<_>> = signature
        .params
        .iter()
        .zip(&abi.arguments)
        .map(|((name, ty), value)| logical_type(ty, value, false).map(|ty| (sanitize(name), ty)))
        .collect();
    let Some(params) = params else { return None };
    let ret = match &abi.result {
        Some(value) => match logical_type(&signature.ret, value, true) {
            Some(ty) => ty,
            None => return None,
        },
        None => signature.ret.clone(),
    };
    if abi.result.as_ref().is_some_and(|value| matches!(&value.passing, Passing::Direct(pieces) if pieces.iter().any(|piece| !matches!(piece.location, AbiLocation::Register(_))))) {
        return None;
    }
    let return_masks: Vec<_> = match abi.result.as_ref().map(|value| (&value.passing, value)) {
        // The body returns a scalar as one value, whatever words carry it.
        Some((Passing::Direct(_), value))
            if abi.profile == AbiProfile::Aapcs32 && !value.aggregate =>
        {
            vec![u64::MAX >> (64 - value.size.min(8) * 8)]
        }
        Some((Passing::Direct(pieces), value)) => {
            pieces.iter().map(|piece| mask(value, piece)).collect()
        }
        _ => vec![0],
    };
    let Some(demanded) = vlk_analysis::ssa::entry_demands(ir, &return_masks) else {
        return None;
    };
    let mut captured = FxHashSet::default();
    let mut padded = FxHashSet::default();
    for value in &abi.arguments {
        // A scalar on a 32-bit target stays the parameter the body reads.
        if abi.profile == AbiProfile::Aapcs32 && !value.aggregate {
            continue;
        }
        if let Passing::Direct(pieces) = &value.passing {
            for piece in pieces {
                let AbiLocation::Register(index) = piece.location else {
                    continue;
                };
                if !captured.insert(index) {
                    return None;
                }
                if demanded.get(&index).copied().unwrap_or(0) & !mask(value, piece) != 0 {
                    // Copied whole, a word carries the padding the object has.
                    if abi.profile != AbiProfile::Aapcs32 {
                        return None;
                    }
                    padded.insert(index);
                }
            }
        }
    }
    Some(ValidatedAbi {
        signature,
        params,
        ret,
        demanded,
        captured,
        padded,
    })
}

pub(super) fn prepare(ir: &mut FunctionIr, symbols: &Symbols) -> Option<Plan> {
    let Some(ValidatedAbi {
        signature,
        params,
        ret,
        demanded,
        captured,
        padded,
    }) = validate(ir)
    else {
        return None;
    };
    let Ok(abi) = signature.abi.as_ref() else {
        unreachable!("ABI validation requires a supported signature");
    };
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
            .chain(signature.params.iter().map(|(name, _)| sanitize(name)))
            .chain(
                ir.definitions
                    .iter()
                    .flat_map(|definition| definition.fields.iter().cloned()),
            ),
    );
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        if let Stmt::Assign { dest, .. } = stmt {
            reserved.insert(vlk_ir::ir::reg_name(ir.isa, dest.index, 64));
        }
    }
    let words = abi.profile == AbiProfile::Aapcs32;
    let mut params = params;
    let (storage, kept, fixed) = if words {
        words::storage(ir, &mut params, &abi.arguments)?
    } else {
        (
            parameter_storage(&params, &abi.arguments, &mut reserved)?,
            Vec::new(),
            Vec::new(),
        )
    };
    let mut storage = storage;
    let Some(result) = result_object(abi.result.as_ref(), &ret, &mut storage, &mut reserved) else {
        return None;
    };
    let Storage {
        objects,
        pointer_parameters,
        captures,
    } = storage;
    let variadic = signature.variadic;
    let mut rewritten = ir.clone();
    let Some(pointers) = abi_objects::prepare(&mut rewritten, &objects) else {
        return None;
    };
    if pointers.iter().any(|binding| {
        symbols.reserved_names.contains(&binding.name)
            || symbols
                .functions
                .values()
                .chain(symbols.data.values())
                .any(|name| sanitize(name) == binding.name)
    }) {
        return None;
    }
    let pointer_registers: FxHashSet<_> = objects
        .iter()
        .filter_map(|object| match object.source {
            abi_objects::Source::Register(index) => Some(index),
            abi_objects::Source::Stack(_) => None,
        })
        .collect();
    if ir.params.iter().any(|param| {
        !captured.contains(&param.index)
            && !pointer_registers.contains(&param.index)
            && !kept.iter().any(|kept| kept.index == param.index)
            && !captures
                .iter()
                .any(|capture| capture.register == param.index)
            && demanded.get(&param.index).copied().unwrap_or(0) != 0
    }) {
        return None;
    }
    let mut plan = Plan {
        params,
        variadic,
        captures,
        pointers,
        result,
        pointer_parameters,
        big_endian: ir.big_endian,
        words,
        fixed,
        kept,
        ret,
    };
    fields::project(&mut rewritten, &mut plan, reserved);
    fields::captures(&rewritten, &mut plan);
    for capture in &mut plan.captures {
        if padded.contains(&capture.register) {
            capture.parts.clear();
        }
    }
    mark_direct_captures(&rewritten, &mut plan);
    *ir = rewritten;
    Some(plan)
}

/// Where the values of a signature live on entry: the registers that
/// carry their bits and the objects passed in memory.
#[derive(Default)]
struct Storage {
    objects: Vec<abi_objects::Object>,
    /// The parameter each object stands for; `None` for the result.
    pointer_parameters: Vec<Option<usize>>,
    captures: Vec<Capture>,
}

/// The storage of each parameter; `None` where a parameter is split
/// between registers and the stack or its stack pieces do not line up.
fn parameter_storage(
    params: &[(String, CType)],
    arguments: &[ValueAbi],
    reserved: &mut super::names::Names<'_>,
) -> Option<Storage> {
    let mut storage = Storage::default();
    let parameter_values = params.iter().zip(arguments).enumerate();
    for (parameter, ((object, _), value)) in parameter_values {
        match &value.passing {
            Passing::Direct(pieces) => {
                let mut stack_base = None;
                for piece in pieces {
                    match piece.location {
                        AbiLocation::Register(register) => storage.captures.push(Capture {
                            register,
                            name: vacant_name(&format!("{object}_bits"), reserved),
                            object: object.clone(),
                            piece: piece.clone(),
                            ty: CType::U64,
                            parameter,
                            field: None,
                            parts: Vec::new(),
                            direct: None,
                        }),
                        AbiLocation::Stack(offset) => {
                            let Ok(object_offset) = i64::try_from(piece.object_offset) else {
                                return None;
                            };
                            let Some(base) = offset.checked_sub(object_offset) else {
                                return None;
                            };
                            if stack_base
                                .replace(base)
                                .is_some_and(|previous| previous != base)
                            {
                                return None;
                            }
                        }
                    }
                }
                if let Some(offset) = stack_base {
                    if pieces
                        .iter()
                        .any(|piece| matches!(piece.location, AbiLocation::Register(_)))
                    {
                        return None;
                    }
                    storage.objects.push(abi_objects::Object {
                        offset: 0,
                        name: object.clone(),
                        size: value.size,
                        defined_bits: value.defined_bits.clone(),
                        source: abi_objects::Source::Stack(offset),
                        output: false,
                    });
                    storage.pointer_parameters.push(Some(parameter));
                }
            }
            Passing::Indirect { pointer, .. } => {
                storage.objects.push(abi_objects::Object {
                    offset: 0,
                    name: object.clone(),
                    size: value.size,
                    defined_bits: value.defined_bits.clone(),
                    source: match pointer {
                        AbiLocation::Register(index) => abi_objects::Source::Register(*index),
                        AbiLocation::Stack(_) => return None,
                    },
                    output: false,
                });
                storage.pointer_parameters.push(Some(parameter));
            }
        }
    }
    Some(storage)
}

/// The object an aggregate or 16-byte result is built in, adding to
/// `storage` the memory a caller passes for it. The outer `None` is a
/// result passed in a way the plan does not cover.
fn result_object(
    value: Option<&ValueAbi>,
    ret: &CType,
    storage: &mut Storage,
    reserved: &mut super::names::Names<'_>,
) -> Option<Option<ResultObject>> {
    let result = match value {
        Some(value) if value.aggregate || value.size == 16 => {
            let name = vacant_name("result", reserved);
            let (pieces, indirect) = match &value.passing {
                Passing::Direct(pieces) => (
                    pieces
                        .iter()
                        .map(|piece| (piece.clone(), vacant_name("result_bits", reserved)))
                        .collect(),
                    false,
                ),
                Passing::Indirect {
                    pointer: AbiLocation::Register(index),
                    ..
                } => {
                    storage.objects.push(abi_objects::Object {
                        offset: 0,
                        name: name.clone(),
                        size: value.size,
                        defined_bits: value.defined_bits.clone(),
                        source: abi_objects::Source::Register(*index),
                        output: true,
                    });
                    storage.pointer_parameters.push(None);
                    (Vec::new(), true)
                }
                _ => return None,
            };
            Some(ResultObject {
                name,
                ty: ret.clone(),
                pieces,
                indirect,
                fields: Vec::new(),
                parts: Vec::new(),
            })
        }
        _ => None,
    };
    Some(result)
}

/// Lets a capture read as its parameter directly where it holds the whole
/// 64-bit value, the body never writes its register, and the parameter is
/// not volatile.
fn mark_direct_captures(rewritten: &FunctionIr, plan: &mut Plan) {
    let writes: FxHashSet<_> = rewritten
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .flat_map(vlk_ir::ir::visit::statement_writes)
        .collect();
    for capture in &mut plan.captures {
        if writes.contains(&capture.register)
            || capture.field.is_some()
            || capture.piece.bytes != 8
            || capture.ty != CType::U64
        {
            continue;
        }
        let ty = &plan.params[capture.parameter].1;
        if matches!(ty, CType::Named(name) if name.split_whitespace().any(|word| word == "volatile"))
            || capture.parts.iter().any(|member| matches!(&member.ty, CType::Named(name) if name.split_whitespace().any(|word| word == "volatile")))
        {
            continue;
        }
        if capture.piece.object_offset == 0 && ty.integer() == Some((64, false)) {
            capture.direct = Some(capture.object.clone());
        } else if let [member] = capture.parts.as_slice()
            && member.ty.integer() == Some((64, false))
        {
            capture.direct = Some(format!("{}.{}", capture.object, member.name));
        }
    }
}

impl Plan {
    /// The registers the body reads the parameters through: those that
    /// carry a parameter whole, the words captured from the others and
    /// the addresses of the objects passed in memory.
    pub fn entry_params(&self) -> Vec<Param> {
        self.kept
            .iter()
            .cloned()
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

    /// The registers the body sets from the entry values the declarations
    /// of the plan give instead.
    pub fn bound_registers(&self) -> impl Iterator<Item = u16> + '_ {
        self.pointers.iter().map(|binding| binding.register).chain(
            self.captures
                .iter()
                .filter(|capture| capture.field.is_some())
                .map(|capture| capture.register),
        )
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
    pub fn signature(&self) -> String {
        let mut params: Vec<_> = self
            .params
            .iter()
            .map(|(name, ty)| declaration(ty, name))
            .collect();
        if self.variadic {
            params.push("...".to_owned());
        }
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
        }
        for capture in &self.captures {
            if capture.direct.is_some() {
                continue;
            }
            if let Some(field) = &capture.field {
                declarations.push(format!(
                    "uint32_t {} = {}.{};",
                    capture.name, capture.object, field
                ));
                continue;
            }
            let ty = &self.params[capture.parameter].1;
            if let Some((bits, signed)) = ty.integer()
                && matches!(bits, 8 | 16 | 32 | 64)
                && !matches!(ty, CType::Named(name) if name.split_whitespace().any(|word| matches!(word, "bool" | "_Bool")))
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
                        let offset = member.offset as u64 - capture.piece.object_offset;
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
            declarations.push(format!(
                "__builtin_memcpy(&{}, {address}, {});",
                capture.name, capture.piece.bytes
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
