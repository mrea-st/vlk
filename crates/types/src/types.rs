//! C types and what a call passes: the types the printed code declares,
//! how a calling convention places a value, and what debug information
//! declares of a callee.

pub mod abi;
pub mod calls;
mod convention;
mod names;
mod origin;
mod placement;
mod registers;
pub mod unions;
pub mod variadic;

use std::borrow::Cow;
use std::collections::BTreeMap;
use std::fmt;
use vlk_arch::arch::RegisterIndex;

use vlk_arch::arch::DataModel;

pub use convention::{CallKind, Convention, EntryAlignment, Extension};
pub use names::{short_name, split_parameters, vacant, without_generics};
pub use origin::{Origin, is_numbered_member, is_recovered_tag, split_element};
pub use placement::Abi;
pub use registers::Registers;

#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum AbiIssue {
    UnknownLayout,
    UnsupportedProfile,
    UnsupportedType,
    NonTrivial,
    IncompatibleDefinition,
}

impl fmt::Display for AbiIssue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::UnknownLayout => "unknown object layout",
            Self::UnsupportedProfile => "unsupported target ABI",
            Self::UnsupportedType => "unsupported ABI type",
            Self::NonTrivial => "unresolved or nontrivial call semantics",
            Self::IncompatibleDefinition => "incompatible C object definition",
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum RegisterClass {
    Integer,
    Simd,
    /// The top of the x87 register stack.
    X87,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum AbiLocation {
    Register(RegisterIndex),
    Stack(i64),
}

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct AbiPiece {
    pub location: AbiLocation,
    /// The byte of the register the piece begins at, counted from its low
    /// end: a big-endian target keeps a short structure in the high end, and
    /// the odd 32-bit ARM float registers are the upper halves of doubles.
    pub low: u8,
    /// The general register, with the byte of it the piece begins at, or the
    /// stack slot that holds the piece as well: Windows and ELF v2 pass an
    /// unnamed float in both kinds of places.
    pub copy: Option<(AbiLocation, u8)>,
    pub object_offset: u64,
    pub bytes: u64,
    pub class: Option<RegisterClass>,
}

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum Passing {
    Direct(Vec<AbiPiece>),
    Indirect {
        pointer: AbiLocation,
        returned_pointer: Option<RegisterIndex>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct ValueAbi {
    pub aggregate: bool,
    pub size: u64,
    pub alignment: u64,
    /// Object bit offset and bit count, excluding padding and unused bit-fields.
    pub defined_bits: Vec<(u64, u64)>,
    pub passing: Passing,
}

impl AbiPiece {
    /// The bytes before the piece in the memory order of the word that holds it, one of
    /// `word` bytes.
    #[must_use]
    pub fn start(&self, word: u64, big_endian: bool) -> u64 {
        match self.location {
            _ if !big_endian => 0,
            AbiLocation::Register(_) => word.saturating_sub(u64::from(self.low) + self.bytes),
            AbiLocation::Stack(offset) => offset.rem_euclid(word as i64) as u64,
        }
    }
}

impl ValueAbi {
    /// A value of `bytes` bytes that is no structure, all of it in one place.
    #[must_use]
    pub fn scalar(location: AbiLocation, bytes: u64, class: Option<RegisterClass>) -> Self {
        Self {
            aggregate: false,
            size: bytes,
            alignment: bytes.next_power_of_two(),
            defined_bits: vec![(0, bytes * 8)],
            passing: Passing::Direct(vec![AbiPiece {
                location,
                low: 0,
                copy: None,
                object_offset: 0,
                bytes,
                class,
            }]),
        }
    }

    /// The bytes from the start of the value to the end of its last defined bit.
    #[must_use]
    pub fn defined_bytes(&self) -> u64 {
        self.defined_bits
            .iter()
            .map(|(offset, count)| (offset + count).div_ceil(8))
            .max()
            .unwrap_or(self.size)
    }

    pub fn validate(&self) -> Result<(), AbiIssue> {
        if self.size == 0
            || !self.alignment.is_power_of_two()
            || !self.size.is_multiple_of(self.alignment)
        {
            return Err(AbiIssue::UnknownLayout);
        }
        let Some(bits) = self.size.checked_mul(8) else {
            return Err(AbiIssue::UnknownLayout);
        };
        let mut end = 0;
        for &(offset, count) in &self.defined_bits {
            if count == 0 || offset < end {
                return Err(AbiIssue::UnknownLayout);
            }
            end = match offset.checked_add(count) {
                Some(value) => value,
                None => return Err(AbiIssue::UnknownLayout),
            };
            if end > bits {
                return Err(AbiIssue::UnknownLayout);
            }
        }
        if let Passing::Direct(pieces) = &self.passing {
            let mut end = 0;
            for piece in pieces {
                if piece.bytes == 0 || piece.object_offset < end {
                    return Err(AbiIssue::UnknownLayout);
                }
                end = match piece.object_offset.checked_add(piece.bytes) {
                    Some(value) => value,
                    None => return Err(AbiIssue::UnknownLayout),
                };
                if end > self.size
                    || match piece.location {
                        AbiLocation::Register(_) => piece.bytes > 8 || piece.class.is_none(),
                        AbiLocation::Stack(_) => piece.class.is_some(),
                    }
                {
                    return Err(AbiIssue::UnknownLayout);
                }
            }
            if pieces.is_empty() {
                return Err(AbiIssue::UnknownLayout);
            }
        }
        Ok(())
    }
}

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct SignatureAbi {
    pub convention: Convention,
    pub arguments: Vec<ValueAbi>,
    pub result: Option<ValueAbi>,
}

impl SignatureAbi {
    /// The bytes of the stack from where its arguments begin to the end of
    /// the last one's slot.
    #[must_use]
    pub fn stack_bytes(&self) -> u64 {
        let word = self.convention.stack_slot_bytes() as u64;
        let begin = self.convention.stack_arguments().unwrap_or(0);
        let pointer = |value: &ValueAbi| match value.passing {
            Passing::Indirect { pointer, .. } => Some((pointer, word)),
            Passing::Direct(_) => None,
        };
        let pieces = self
            .arguments
            .iter()
            .flat_map(|value| match &value.passing {
                Passing::Direct(pieces) => pieces.as_slice(),
                Passing::Indirect { .. } => &[],
            });
        pieces
            .map(|piece| (piece.location, piece.bytes))
            .chain(
                self.arguments
                    .iter()
                    .chain(&self.result)
                    .filter_map(pointer),
            )
            .filter_map(|(location, bytes)| match location {
                AbiLocation::Stack(offset) => u64::try_from(offset - begin)
                    .ok()
                    .map(|offset| (offset + bytes).next_multiple_of(word)),
                AbiLocation::Register(_) => None,
            })
            .max()
            .unwrap_or(0)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct DeclaredSignature {
    /// Source parameters in logical order; hidden result addresses are separate.
    pub params: Vec<(String, CType)>,
    pub ret: CType,
    pub variadic: bool,
    pub abi: Result<SignatureAbi, AbiIssue>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum CType {
    Void,
    Int {
        bytes: u8,
        signed: bool,
    },
    Pointer(#[serde(deserialize_with = "vlk_base::nesting::deserialize")] Box<CType>),
    Array(#[serde(deserialize_with = "vlk_base::nesting::deserialize")] Box<CType>),
    Function {
        #[serde(deserialize_with = "vlk_base::nesting::deserialize")]
        params: Vec<CType>,
        #[serde(deserialize_with = "vlk_base::nesting::deserialize")]
        ret: Box<CType>,
        variadic: bool,
        convention: Convention,
    },
    /// A type named by the debug info, kept as written (`struct pair`, `unsigned int`).
    Named(String),
}

impl CType {
    pub const U64: CType = CType::Int {
        bytes: 8,
        signed: false,
    };
    pub const I64: CType = CType::Int {
        bytes: 8,
        signed: true,
    };
    pub const U32: CType = CType::Int {
        bytes: 4,
        signed: false,
    };
    pub const I32: CType = CType::Int {
        bytes: 4,
        signed: true,
    };

    /// The integer type of an access `bytes` wide; unusual widths read as 64 bits.
    #[must_use]
    pub fn int(bytes: u8, signed: bool) -> Self {
        let bytes = if matches!(bytes, 1 | 2 | 4) { bytes } else { 8 };
        CType::Int { bytes, signed }
    }

    #[must_use]
    pub fn pointer_to(target: CType) -> Self {
        CType::Pointer(Box::new(target))
    }

    #[must_use]
    pub fn is_pointer(&self) -> bool {
        matches!(self, CType::Pointer(_))
    }

    /// True for `float` and `double`, which SSE registers carry.
    #[must_use]
    pub fn is_sse_float(&self) -> bool {
        let CType::Named(name) = self else {
            return false;
        };
        let words: Vec<&str> = name.split_whitespace().collect();
        (words.contains(&"float") || words.contains(&"double")) && !words.contains(&"long")
    }

    #[must_use]
    pub fn is_long_double(&self) -> bool {
        self.unqualified() == CType::Named("long double".to_owned())
    }

    /// The 128-bit format of IEEE 754, whatever `long double` is on the target.
    #[must_use]
    pub fn quad() -> Self {
        CType::Named("_Float128".to_owned())
    }

    #[must_use]
    pub fn is_quad(&self) -> bool {
        self.unqualified() == Self::quad()
    }

    /// The sum of two doubles, whatever `long double` is on the target.
    #[must_use]
    pub fn pair_of_doubles() -> Self {
        CType::Named("__ibm128".to_owned())
    }

    #[must_use]
    pub fn is_pair_of_doubles(&self) -> bool {
        self.unqualified() == Self::pair_of_doubles()
    }

    /// The type of a `long double` of `format`, which the name `long double` leaves open.
    #[must_use]
    pub fn long_double(format: vlk_base::target::LongDouble) -> Self {
        match format {
            vlk_base::target::LongDouble::Quad => Self::quad(),
            vlk_base::target::LongDouble::Pair => Self::pair_of_doubles(),
        }
    }

    /// The sizes in bytes of the vectors with a type of their own.
    pub const VECTOR_SIZES: [u64; 3] = [16, 32, 64];

    /// A vector of `bytes`, whatever its lanes: the compiler's own type, which it passes
    /// in a vector register as it does no structure.
    #[must_use]
    pub fn vector(bytes: u64) -> Self {
        CType::Named(format!("vlk_vector{}", bytes * 8))
    }

    /// The size in bytes of such a vector.
    #[must_use]
    pub fn vector_bytes(&self) -> Option<u64> {
        let CType::Named(name) = self else {
            return None;
        };
        if !name.contains("vlk_vector") {
            return None;
        }
        let ty = self.unqualified();
        Self::VECTOR_SIZES
            .into_iter()
            .find(|bytes| ty == Self::vector(*bytes))
    }

    #[must_use]
    pub fn precision(&self) -> Option<Precision> {
        let CType::Named(name) = self else {
            return None;
        };
        self.is_sse_float().then(|| {
            if name.split_whitespace().any(|word| word == "float") {
                Precision::Single
            } else {
                Precision::Double
            }
        })
    }

    /// The type a register holds a value of this one as, by [`Precision::held`].
    #[must_use]
    pub fn held(&self, isa: vlk_base::target::Isa, abi: vlk_base::target::FloatAbi) -> CType {
        match self.precision() {
            Some(precision) if precision.held(isa, abi) != precision => {
                CType::Named(precision.held(isa, abi).name().to_owned())
            }
            _ => self.clone(),
        }
    }

    #[must_use]
    pub fn named_with(&self, any: impl Fn(&str) -> bool) -> bool {
        match self {
            CType::Named(name) => name.split_whitespace().any(any),
            CType::Array(element) => element.named_with(any),
            _ => false,
        }
    }

    #[must_use]
    pub fn is_const(&self) -> bool {
        self.named_with(|word| word == "const")
    }

    #[must_use]
    pub fn is_volatile(&self) -> bool {
        self.named_with(|word| word == "volatile")
    }

    /// C's `bool`, whatever its qualifiers.
    #[must_use]
    pub fn is_bool(&self) -> bool {
        matches!(self, CType::Named(_)) && self.named_with(|word| matches!(word, "bool" | "_Bool"))
    }

    /// `char` alone, which is neither `signed char` nor `unsigned char`.
    #[must_use]
    pub fn is_plain_char(&self) -> bool {
        self.unqualified() == CType::Named("char".to_owned())
    }

    /// The type without its `const` and `volatile`.
    #[must_use]
    pub fn unqualified(&self) -> CType {
        match self {
            CType::Named(name) if self.is_const() || self.is_volatile() => {
                let words: Vec<&str> = name
                    .split_whitespace()
                    .filter(|word| !matches!(*word, "const" | "volatile"))
                    .collect();
                match words.as_slice() {
                    ["void"] => CType::Void,
                    words => CType::Named(words.join(" ")),
                }
            }
            CType::Array(element) => CType::Array(Box::new(element.unqualified())),
            ty => ty.clone(),
        }
    }

    /// The type with one spelling for each integer of a fixed width.
    #[must_use]
    pub fn canonical(&self) -> CType {
        match self {
            CType::Pointer(target) => CType::pointer_to(target.canonical()),
            CType::Named(name) => fixed_width_integer(name).unwrap_or_else(|| self.clone()),
            ty => ty.clone(),
        }
    }

    /// Whether C takes a pointer to this type for a pointer to `target` without a cast:
    /// to one type but for qualifiers it adds, or to or from `void`.
    #[must_use]
    pub fn points_as(&self, target: &CType) -> bool {
        if self == target {
            return true;
        }
        if (self.is_const() && !target.is_const()) || (self.is_volatile() && !target.is_volatile())
        {
            return false;
        }
        let (from, to) = (
            self.unqualified().canonical(),
            target.unqualified().canonical(),
        );
        let function = |ty: &CType| matches!(ty, CType::Function { .. });
        if function(&from) || function(&to) {
            return from == to;
        }
        from == CType::Void || to == CType::Void || from == to
    }

    /// The bits and the sign of the integer it is or, on a target whose pointers have
    /// `pointer` bytes, holds an address as.
    fn number(&self, pointer: u8) -> Option<(u32, bool)> {
        if self.is_pointer() {
            Some((u32::from(pointer) * 8, false))
        } else {
            self.integer()
        }
    }

    /// Whether a variable of this type loses no bit of what one of the type `held` holds.
    #[must_use]
    pub fn keeps(&self, held: &CType, pointer: u8) -> bool {
        self.canonical() == held.canonical()
            || !self.is_bool()
                && self
                    .number(pointer)
                    .zip(held.number(pointer))
                    .is_some_and(|((bits, _), (needed, _))| bits >= needed)
    }

    /// Whether C reads the values of `held` back from a variable of this type that keeps
    /// their bits, however wide it reads them, and computes with them as with those.
    #[must_use]
    pub fn extends(&self, held: &CType, pointer: u8) -> bool {
        self.canonical() == held.canonical()
            || (held.is_pointer() || !self.is_pointer())
                && self.number(pointer).zip(held.number(pointer)).is_some_and(
                    |((bits, signed), (needed, negative))| {
                        bits == 64
                            || !self.is_plain_char()
                                && (signed == negative || signed && bits > needed)
                    },
                )
    }

    #[must_use]
    pub fn is_32_bit_int(&self) -> bool {
        matches!(self, CType::Int { bytes: 4, .. })
    }

    #[must_use]
    pub fn is_narrow(&self) -> bool {
        match self {
            CType::Int { bytes, .. } => *bytes <= 4,
            CType::Named(name) => match self.integer() {
                Some((bits, _)) => bits <= 32,
                None => narrow_c_name(name),
            },
            CType::Void | CType::Pointer(_) | CType::Array(_) | CType::Function { .. } => false,
        }
    }

    /// The width and sign of an integer type where `long` and a pointer have
    /// 64 bits.
    #[must_use]
    pub fn integer(&self) -> Option<(u32, bool)> {
        self.integer_in(DataModel::LP64)
    }

    #[must_use]
    pub fn integer_in(&self, model: DataModel) -> Option<(u32, bool)> {
        let pointer = u32::from(model.pointer) * 8;
        match self {
            CType::Int { bytes, signed } => Some((u32::from(*bytes) * 8, *signed)),
            CType::Named(name) => {
                let words: Vec<&str> = name
                    .split_whitespace()
                    .filter(|word| !matches!(*word, "const" | "volatile"))
                    .collect();
                if words.iter().any(|word| matches!(*word, "float" | "double")) {
                    return None;
                }
                if let [word] = words.as_slice()
                    && let Some((sign, digits)) = word.split_at_checked(1)
                    && matches!(sign, "u" | "i")
                    && let Some(bits) = match digits {
                        "size" => Some(pointer),
                        digits => digits
                            .parse()
                            .ok()
                            .filter(|bits| matches!(bits, 8 | 16 | 32 | 64)),
                    }
                {
                    return Some((bits, sign == "i"));
                }
                let unsigned = words.iter().any(|word| {
                    matches!(
                        *word,
                        "unsigned" | "_Bool" | "bool" | "size_t" | "uintptr_t"
                    ) || word.starts_with("uint")
                });
                if let [word] = words.as_slice()
                    && let Some(known) = typedef_integer(word, model)
                {
                    return Some(known);
                }
                let bits = match words.as_slice() {
                    ["size_t" | "ssize_t" | "uintptr_t" | "intptr_t" | "ptrdiff_t"] => pointer,
                    _ => {
                        let size = scalar_size(name, model)?;
                        u32::from(size) * 8
                    }
                };
                Some((bits, !unsigned))
            }
            CType::Void | CType::Pointer(_) | CType::Array(_) | CType::Function { .. } => None,
        }
    }

    /// The bytes of a scalar of this type on a target whose pointers have `pointer`.
    #[must_use]
    pub fn size(&self, pointer: u8) -> Option<u8> {
        match self {
            CType::Int { bytes, .. } => Some(*bytes),
            CType::Pointer(_) => Some(pointer),
            CType::Named(name) if pointer == 4 => scalar_size(name, DataModel::ILP32),
            CType::Named(name) => scalar_size(name, DataModel::LP64),
            CType::Void | CType::Array(_) | CType::Function { .. } => None,
        }
    }

    /// The bytes C moves a pointer of this type by for each element, on a target whose
    /// pointers have `pointer`. Code of a 32-bit target is compiled for 64 bits too, so
    /// there it is only known of elements that have one size on both.
    #[must_use]
    pub fn pointee_size(&self, pointer: u8) -> Option<u8> {
        let CType::Pointer(target) = self else {
            return None;
        };
        target
            .size(pointer)
            .filter(|size| pointer == 8 || target.size(8) == Some(*size))
    }

    #[must_use]
    pub fn points_to_bytes(&self) -> bool {
        self.pointee_size(8) == Some(1)
    }

    pub fn pointee_struct(&self) -> Option<&str> {
        match self {
            CType::Pointer(target) => target.structure(),
            _ => None,
        }
    }

    /// The record it is, `struct s` or `union s`, whatever its qualifiers.
    #[must_use]
    pub fn record(&self) -> Option<&str> {
        let CType::Named(name) = self else {
            return None;
        };
        let mut name = name.trim();
        while let Some(rest) = name
            .strip_prefix("const ")
            .or_else(|| name.strip_prefix("volatile "))
        {
            name = rest.trim_start();
        }
        (name.starts_with("struct ") || name.starts_with("union ")).then_some(name)
    }

    /// The name of the structure it is, whatever its qualifiers.
    #[must_use]
    pub fn structure(&self) -> Option<&str> {
        self.record()?.strip_prefix("struct ").map(str::trim)
    }

    /// The type with each of the recovered `structures` in it as its layout instead of its tag,
    /// which another program or version gives to another. A member that points to a structure
    /// says only that, so structures that point to each other have an end.
    #[must_use]
    pub fn by_layout(&self, structures: &[Structure]) -> CType {
        self.described(
            structures,
            &|structure, _| structure.layout(structures),
            false,
        )
    }

    /// The type with what `text` says of each of the `structures` in it and of whether it is
    /// behind a pointer.
    fn described(
        &self,
        structures: &[Structure],
        text: &dyn Fn(&Structure, bool) -> String,
        pointed: bool,
    ) -> CType {
        let part = |ty: &CType| ty.described(structures, text, pointed);
        match self {
            CType::Pointer(target) => {
                CType::pointer_to(target.described(structures, text, /* pointed */ true))
            }
            CType::Array(element) => CType::Array(Box::new(part(element))),
            CType::Function {
                params,
                ret,
                variadic,
                convention,
            } => CType::Function {
                params: params.iter().map(part).collect(),
                ret: Box::new(part(ret)),
                variadic: *variadic,
                convention: *convention,
            },
            CType::Named(name) => {
                let recovered = name
                    .strip_prefix("struct ")
                    .and_then(|tag| structures.iter().find(|known| known.name == tag));
                recovered.map_or_else(
                    || self.clone(),
                    |structure| CType::Named(text(structure, pointed)),
                )
            }
            CType::Void | CType::Int { .. } => self.clone(),
        }
    }

    /// Gives the structures in it the tags that `retag` makes of those they have.
    pub fn retag(&mut self, retag: &dyn Fn(&str) -> Option<String>) {
        match self {
            CType::Pointer(inner) | CType::Array(inner) => inner.retag(retag),
            CType::Function { params, ret, .. } => {
                let types = params.iter_mut().chain([&mut **ret]);
                types.for_each(|ty| ty.retag(retag));
            }
            CType::Named(name) => {
                if let Some(tag) = name.strip_prefix("struct ").and_then(retag) {
                    *name = format!("struct {tag}");
                }
            }
            CType::Void | CType::Int { .. } => {}
        }
    }

    /// Whether it is a pointer to `void`, whatever the qualifiers of that.
    #[must_use]
    pub fn is_void_pointer(&self) -> bool {
        matches!(self, CType::Pointer(target) if target.unqualified() == CType::Void)
    }

    /// The name every C library gives this pointer, where the record it points to, if it is
    /// one at all, is another in each.
    #[must_use]
    pub fn library_name(&self) -> Option<&'static str> {
        let CType::Pointer(target) = self else {
            return None;
        };
        let CType::Named(record) = target.as_ref() else {
            return None;
        };
        Some(match record.as_str() {
            "struct _opaque_pthread_t" => "pthread_t",
            "struct _xlocale" | "struct __locale_struct" => "locale_t",
            "struct __tag_iconv_t" => "iconv_t",
            _ => return None,
        })
    }

    #[must_use]
    pub fn declaration(&self, name: &str) -> String {
        match self {
            Self::Pointer(target) if self.library_name().is_none() => {
                let name = if matches!(target.as_ref(), Self::Function { .. } | Self::Array(_)) {
                    format!("(*{name})")
                } else {
                    format!("*{name}")
                };
                target.declaration(&name)
            }
            Self::Function {
                params,
                ret,
                variadic,
                convention,
            } => {
                let mut params: Vec<String> = params.iter().map(ToString::to_string).collect();
                if *variadic {
                    params.push("...".to_owned());
                } else if params.is_empty() {
                    params.push("void".to_owned());
                }
                let attribute = convention.attribute();
                ret.declaration(&format!("{attribute}{name}({})", params.join(", ")))
            }
            Self::Array(element) => element.declaration(&format!("{name}[]")),
            _ if name.is_empty() => self.to_string(),
            _ => format!("{self} {name}"),
        }
    }
}

/// The fixed-width integer that `name` is another spelling of, whatever the order of
/// its words. `long` has no fixed width, and `char` is a type of its own.
#[must_use]
pub fn fixed_width_integer(name: &str) -> Option<CType> {
    let (mut unsigned, mut signed) = (false, false);
    let mut bytes = None;
    let mut int = false;
    for word in name.split_whitespace() {
        let seen = match word {
            "unsigned" => std::mem::replace(&mut unsigned, true),
            "signed" => std::mem::replace(&mut signed, true),
            "int" => std::mem::replace(&mut int, true),
            "short" => bytes.replace(2).is_some(),
            "char" => bytes.replace(1).is_some(),
            "int8_t" | "uint8_t" | "int16_t" | "uint16_t" | "int32_t" | "uint32_t"
                if word == name.trim() =>
            {
                return CType::Named(word.to_owned())
                    .integer()
                    .map(|(bits, signed)| CType::int((bits / 8) as u8, signed));
            }
            _ => return None,
        };
        if seen {
            return None;
        }
    }
    let plain_char = bytes == Some(1) && !unsigned && !signed;
    if unsigned && signed || int && bytes == Some(1) || plain_char {
        return None;
    }
    let named = unsigned || signed || int || bytes.is_some();
    named.then(|| CType::int(bytes.unwrap_or(4), !unsigned))
}

/// The width and sign of the system's integer typedefs. `mode_t` is 16 bits on
/// macOS, but a register passes it extended to 32. `time_t` has 64 bits on
/// 64-bit Windows, where `long` has 32.
fn typedef_integer(name: &str, model: DataModel) -> Option<(u32, bool)> {
    let (pointer, long) = (u32::from(model.pointer) * 8, u32::from(model.long) * 8);
    Some(match name {
        "intmax_t" => (64, true),
        "uintmax_t" => (64, false),
        "off_t" | "clock_t" => (long, true),
        "nfds_t" => (long, false),
        "time_t" => (pointer, true),
        "pthread_t" => (pointer, false),
        "pid_t" | "clockid_t" => (32, true),
        "uid_t" | "gid_t" | "mode_t" | "useconds_t" | "socklen_t" | "in_addr_t" => (32, false),
        _ => return None,
    })
}

fn scalar_size(name: &str, model: DataModel) -> Option<u8> {
    let words: Vec<&str> = name
        .split_whitespace()
        .filter(|word| !matches!(*word, "const" | "volatile" | "signed" | "unsigned"))
        .collect();
    Some(match words.as_slice() {
        ["char"] | ["_Bool"] | ["bool"] => 1,
        ["short"] | ["short", "int"] => 2,
        ["int"] | ["float"] => 4,
        ["long"] | ["long", "int"] => model.long,
        ["long", "long"] | ["long", "long", "int"] | ["double"] => 8,
        [] => 4,
        [other] => {
            let width_text = other
                .strip_prefix("uint")
                .or_else(|| other.strip_prefix("int"))?;
            let digits = width_text.strip_suffix("_t")?;
            let bits: u8 = digits.parse().ok()?;
            bits / 8
        }
        _ => return None,
    })
}

fn narrow_c_name(name: &str) -> bool {
    let mut narrow = false;
    for word in name.split_whitespace() {
        match word {
            "char" | "short" | "int" | "_Bool" | "bool" | "float" => narrow = true,
            "long" | "double" => return false,
            other => {
                if let Some(rest) = other
                    .strip_prefix("uint")
                    .or_else(|| other.strip_prefix("int"))
                {
                    narrow = rest
                        .strip_suffix("_t")
                        .and_then(|bits| bits.parse::<u32>().ok())
                        .is_some_and(|bits| bits <= 32);
                }
            }
        }
    }
    narrow
}

impl fmt::Display for CType {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CType::Void => f.write_str("void"),
            CType::Int { bytes: 16, signed } => f.write_str(if *signed {
                "__int128"
            } else {
                "unsigned __int128"
            }),
            CType::Int { bytes, signed } => {
                write!(
                    f,
                    "{}int{}_t",
                    if *signed { "" } else { "u" },
                    u32::from(*bytes) * 8
                )
            }
            CType::Pointer(target) => {
                if let Some(name) = self.library_name() {
                    return f.write_str(name);
                }
                let mut base = target.as_ref();
                while let CType::Pointer(inner) = base {
                    base = inner;
                }
                if matches!(base, CType::Function { .. } | CType::Array(_)) {
                    f.write_str(&self.declaration(""))
                } else if target.is_pointer() && target.library_name().is_none() {
                    write!(f, "{target}*")
                } else {
                    write!(f, "{target} *")
                }
            }
            CType::Array(element) => write!(f, "{element} []"),
            CType::Function { .. } => f.write_str(&self.declaration("")),
            CType::Named(name) => f.write_str(name),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Param {
    pub index: RegisterIndex,
    pub name: String,
    pub ty: CType,
}

impl Param {
    pub fn new(index: RegisterIndex, name: impl Into<String>, ty: CType) -> Self {
        Self {
            index,
            name: name.into(),
            ty,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct StackParam {
    /// Where it lies, from the stack pointer on entry.
    pub offset: i64,
    pub size: u64,
    pub name: String,
    pub ty: CType,
    /// Its place among all the parameters, the register ones included.
    pub position: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Access {
    pub register: RegisterIndex,
    pub fields: Vec<(u64, CType)>,
}

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Structure {
    pub name: String,
    pub fields: Vec<(u64, CType)>,
    /// The element size of an array of them, which the definition pads to.
    pub size: Option<u64>,
    /// The variables that point at the start of an element of that array.
    pub elements: Vec<RegisterIndex>,
    /// The names a project gives its members, by their offsets.
    pub names: BTreeMap<u64, String>,
}

impl Structure {
    /// The name of the member at `offset`.
    #[must_use]
    pub fn member(&self, offset: u64) -> Cow<'_, str> {
        match self.names.get(&offset) {
            Some(name) => name.into(),
            None => format!("f_{offset:x}").into(),
        }
    }

    fn layout(&self, structures: &[Structure]) -> String {
        let member = |structure: &Structure, pointed: bool| {
            if pointed {
                "struct".to_owned()
            } else {
                structure.layout(structures)
            }
        };
        let mut text = "struct {".to_owned();
        for (offset, ty) in &self.fields {
            let ty = ty.described(structures, &member, false);
            text.push_str(&format!(" {offset:#x}: {ty};"));
        }
        if let Some(size) = self.size {
            text.push_str(&format!(" size {size:#x};"));
        }
        text.push_str(" }");
        text
    }
}

#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct Definition {
    pub name: String,
    /// Each member's declaration, `int a;`, with gaps where the layout
    /// leaves bytes no member names, such as bit-fields.
    pub members: Vec<String>,
    pub fields: Vec<String>,
    /// The structures and unions it holds by value, which C defines first.
    pub contains: Vec<String>,
    pub size: u64,
    pub alignment: Option<u64>,
    /// Profiles where the generated declaration preserves the source ABI layout.
    pub compatible_with: Vec<Convention>,
}

impl Definition {
    /// Whether a compiler gives the definition the recorded size, alignment
    /// and member offsets on the target whose code follows `convention`.
    #[must_use]
    pub fn laid_out_for(&self, convention: Convention) -> bool {
        self.compatible_with
            .iter()
            .any(|known| known.platform() == convention.platform())
    }
}

#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct Member {
    /// Its tag.
    pub structure: String,
    pub offset: i64,
    pub name: String,
    pub ty: CType,
    pub width: u64,
}

/// The width of a floating-point value, held as its bit pattern in the low
/// 32 or 64 bits of a value.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum Precision {
    Single,
    Double,
}

impl Precision {
    /// The C type of that precision.
    #[must_use]
    pub fn name(self) -> &'static str {
        match self {
            Precision::Single => "float",
            Precision::Double => "double",
        }
    }

    /// What the names of C's functions of that precision end in.
    #[must_use]
    pub fn suffix(self) -> &'static str {
        match self {
            Precision::Single => "f",
            Precision::Double => "",
        }
    }

    /// The precision a register holds a float of this one in: a float register of
    /// `PowerPC` holds every float as a double.
    #[must_use]
    pub fn held(self, isa: vlk_base::target::Isa, abi: vlk_base::target::FloatAbi) -> Self {
        if isa.powerpc() && abi.in_registers(u64::from(self.bits() / 8)) {
            Precision::Double
        } else {
            self
        }
    }

    #[must_use]
    pub fn bits(self) -> u8 {
        match self {
            Precision::Single => 32,
            Precision::Double => 64,
        }
    }
}

/// A source variable whose storage has a fixed entry-stack offset.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct DebugLocal {
    pub name: String,
    pub ty: CType,
    pub slot: i64,
    pub size: u64,
}

/// Whether a value of the type is widened when passed without a prototype:
/// an integer narrower than `int`, or a `float`.
pub fn promoted_parameter(ty: &CType) -> bool {
    if ty.is_pointer() {
        return false;
    }
    ty.integer().is_some_and(|(bits, _)| bits < 32)
        || matches!(ty, CType::Named(name) if ty.is_sse_float() && name.split_whitespace().any(|word| word == "float"))
}

pub fn sanitize(name: &str) -> String {
    let mut sanitized = String::with_capacity(name.len());
    for c in name.chars() {
        sanitized.push(if c.is_ascii_alphanumeric() || c == '_' {
            c
        } else {
            '_'
        });
    }
    sanitized
}

pub fn reserved_identifier(name: &str) -> bool {
    matches!(
        name,
        "alignas"
            | "alignof"
            | "auto"
            | "bool"
            | "break"
            | "case"
            | "char"
            | "const"
            | "constexpr"
            | "continue"
            | "default"
            | "do"
            | "double"
            | "else"
            | "enum"
            | "extern"
            | "false"
            | "float"
            | "for"
            | "goto"
            | "if"
            | "inline"
            | "int"
            | "long"
            | "nullptr"
            | "register"
            | "restrict"
            | "return"
            | "short"
            | "signed"
            | "sizeof"
            | "static"
            | "static_assert"
            | "struct"
            | "switch"
            | "thread_local"
            | "true"
            | "typedef"
            | "typeof"
            | "typeof_unqual"
            | "union"
            | "unsigned"
            | "void"
            | "volatile"
            | "while"
            | "_Alignas"
            | "_Alignof"
            | "_Atomic"
            | "_BitInt"
            | "_Bool"
            | "_Complex"
            | "_Decimal32"
            | "_Decimal64"
            | "_Decimal128"
            | "_Generic"
            | "_Imaginary"
            | "_Noreturn"
            | "_Static_assert"
            | "_Thread_local"
            | "int8_t"
            | "int16_t"
            | "int32_t"
            | "int64_t"
            | "uint8_t"
            | "uint16_t"
            | "uint32_t"
            | "uint64_t"
            | "intptr_t"
            | "uintptr_t"
            | "size_t"
            | "ptrdiff_t"
            | "__builtin_memcpy"
            | "__builtin_memmove"
            | "__builtin_memset"
            | "__builtin_strlen"
            | "__builtin_strcmp"
            | "__builtin_strncmp"
            | "__builtin_memcmp"
            | "__builtin_strchr"
            | "__builtin_strcpy"
    )
}

pub fn type_of(width: u8, signed: bool) -> &'static str {
    match (width, signed) {
        (1, false) => "uint8_t",
        (2, false) => "uint16_t",
        (4, false) => "uint32_t",
        (8, false) => "uint64_t",
        (1, true) => "int8_t",
        (2, true) => "int16_t",
        (4, true) => "int32_t",
        _ => "int64_t",
    }
}

#[cfg(test)]
mod tests;
