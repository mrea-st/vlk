use super::machine::Machine;
use super::records::{Reader, leaf, records};
use crate::loader::aggregates::{
    Aggregate, Members, Padding, Part, StructureFields, Walk, arranged, definition, laid_out,
};
use crate::loader::qualifiers::{assignable, member, qualified};
use rustc_hash::FxHashMap;
use std::cell::Cell;
use std::collections::BTreeMap;
use std::sync::OnceLock;
use vlk_types::types::abi::{LayoutField, LayoutKind, TypeLayout};
use vlk_types::types::calls::{CallMember, TypeSource};
use vlk_types::types::{Abi, AbiIssue, CType, Convention, Definition, Precision};

/// The properties of a structure, union or enumeration.
mod property {
    pub const NESTED: u16 = 0x8;
    pub const CONTAINS_NESTED: u16 = 0x10;
    pub const FORWARD: u16 = 0x80;
    pub const SCOPED: u16 = 0x100;
    pub const UNIQUE_NAME: u16 = 0x200;
    pub const SEALED: u16 = 0x400;
    pub const PACKED: u16 = 0x1;
    /// The kind of the floating-point members, where there are no others.
    pub const FLOATS: u16 = 0x1800;
    /// Those that the members tell too, or that say nothing of how a value is passed.
    pub const PLAIN: u16 =
        PACKED | NESTED | CONTAINS_NESTED | SCOPED | UNIQUE_NAME | SEALED | FLOATS;
}

#[derive(Debug, Default)]
pub struct Types {
    pub(super) machine: Machine,
    pub records: BTreeMap<u32, (u16, Vec<u8>)>,
    /// The complete record of each tagged type by its kind and name, none
    /// where several records have the name. Read on first use, once the
    /// records are settled.
    complete: OnceLock<FxHashMap<(Tag, String), Option<u32>>>,
    definitions: OnceLock<BTreeMap<u32, (Definition, Vec<CallMember>)>>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Tag {
    Structure,
    Union,
    Enumeration,
}

/// The record of a structure, union or enumeration.
pub(super) struct Tagged {
    pub tag: Tag,
    count: u16,
    properties: u16,
    pub fields: u32,
    /// Of an enumeration, zero: it is as large as its underlying type.
    size: u64,
    /// Of an enumeration.
    pub underlying: Option<u32>,
    pub name: String,
}

impl Tagged {
    fn is_forward(&self) -> bool {
        self.properties & property::FORWARD != 0
    }

    /// `None` for an enumeration, which is written as its underlying type,
    /// and for one without a name C can give.
    fn spelling(&self) -> Option<String> {
        let keyword = match self.tag {
            Tag::Structure => "struct",
            Tag::Union => "union",
            Tag::Enumeration => return None,
        };
        valid_identifier(&self.name).then(|| format!("{keyword} {}", self.name))
    }
}

/// A data member of a structure or union.
pub(super) struct Field {
    /// `None` where C cannot give it.
    pub name: Option<String>,
    /// Of a bit-field, the type of the unit that holds it.
    pub ty: u32,
    pub at: u64,
    /// The first bit of a bit-field in its unit, and the number of its bits.
    pub bits: Option<(u8, u8)>,
}

/// What a list of fields has of the layout of a structure or union.
pub(super) struct Contents {
    /// The data members, with those of the base classes and the pointer to the virtual
    /// table, which have no name.
    pub fields: Vec<Field>,
    /// Whether there is nothing that C has not either.
    plain: bool,
}

pub(super) fn valid_identifier(text: &str) -> bool {
    let mut chars = text.chars();
    chars
        .next()
        .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
        && !vlk_types::types::reserved_identifier(text)
}

const CONST: u16 = 1;
const VOLATILE: u16 = 2;

/// The type a modifier changes, and its flags.
fn modifier(mut data: Reader<'_>) -> Option<(u32, u16)> {
    let (Some(inner), Some(flags)) = (data.u32(), data.u16()) else {
        return None;
    };
    (flags & !7 == 0).then_some((inner, flags))
}

/// The type a plain pointer of the platform's width points to.
fn pointed(mut data: Reader<'_>, machine: Machine) -> Option<u32> {
    let (inner, attributes) = (data.u32()?, data.u32()?);
    let (kind, mode, size) = (
        attributes & 0x1f,
        attributes >> 5 & 7,
        attributes >> 13 & 0x3f,
    );
    let plain = kind == machine.pointer_kinds().0 && size == u32::from(machine.pointer_bytes());
    (plain && mode == 0).then_some(inner)
}

impl Types {
    pub fn read(bytes: &[u8], start: u32) -> Self {
        let mut found = BTreeMap::new();
        for (index, (kind, data)) in records(bytes).enumerate() {
            let Some(index) = u32::try_from(index).ok().and_then(|i| start.checked_add(i)) else {
                break;
            };
            found.insert(index, (kind, data.to_vec()));
        }
        Self {
            records: found,
            ..Self::default()
        }
    }

    pub fn record(&self, index: u32) -> Option<(u16, Reader<'_>)> {
        self.records
            .get(&index)
            .map(|(kind, data)| (*kind, Reader(data)))
    }

    fn pointer_layout(&self) -> TypeLayout {
        let size = self.machine.pointer_bytes().into();
        TypeLayout {
            size,
            alignment: Some(size),
            kind: LayoutKind::Pointer,
            trivial: true,
        }
    }

    fn primitive(&self, index: u32) -> Option<(CType, TypeLayout)> {
        if index >= 0x1000 {
            return None;
        }
        if index & 0xf00 != 0 {
            if index & 0xf00 != self.machine.pointer_kinds().1 {
                return None;
            }
            let (target, _) = self.primitive(index & 0xff)?;
            return Some((CType::pointer_to(target), self.pointer_layout()));
        }
        let (spelling, size, kind) = match index {
            3 => (CType::Void, 0, LayoutKind::Integer),
            0x10 | 0x68 | 0x70 => (CType::int(1, true), 1, LayoutKind::Integer),
            0x20 | 0x69 | 0x7c => (CType::int(1, false), 1, LayoutKind::Integer),
            0x11 | 0x72 => (CType::int(2, true), 2, LayoutKind::Integer),
            0x21 | 0x73 | 0x71 | 0x7a => (CType::int(2, false), 2, LayoutKind::Integer),
            0x08 | 0x12 | 0x74 => (CType::I32, 4, LayoutKind::Integer),
            0x22 | 0x75 | 0x7b => (CType::U32, 4, LayoutKind::Integer),
            0x13 | 0x76 => (CType::I64, 8, LayoutKind::Integer),
            0x23 | 0x77 => (CType::U64, 8, LayoutKind::Integer),
            0x30 => (CType::Named("_Bool".into()), 1, LayoutKind::Boolean),
            0x40 => (
                CType::Named("float".into()),
                4,
                LayoutKind::Float(Precision::Single),
            ),
            0x41 => (
                CType::Named("double".into()),
                8,
                LayoutKind::Float(Precision::Double),
            ),
            _ => return None,
        };
        Some((
            spelling,
            TypeLayout {
                size,
                alignment: Some(size.max(1)),
                kind,
                trivial: true,
            },
        ))
    }

    pub fn spelling(&self, index: u32, depth: usize) -> Option<CType> {
        if depth == 0 {
            return None;
        }
        if let Some((ty, _)) = self.primitive(index) {
            return Some(ty);
        }
        let (kind, mut data) = self.record(index)?;
        match kind {
            leaf::MODIFIER => {
                let (inner, flags) = modifier(data)?;
                let mut ty = self.spelling(inner, depth - 1)?;
                for (flag, name) in [(VOLATILE, "volatile"), (CONST, "const")] {
                    if flags & flag != 0 {
                        ty = qualified(ty, name);
                    }
                }
                Some(ty)
            }
            leaf::POINTER => {
                let target = self.spelling(pointed(data, self.machine)?, depth - 1);
                Some(CType::pointer_to(target.unwrap_or(CType::Void)))
            }
            leaf::PROCEDURE => {
                let (ret, params, variadic, convention) = self.procedure(index)?;
                let params = params.into_iter().map(|ty| self.value(ty, depth - 1));
                Some(CType::Function {
                    params: params.collect::<Option<_>>()?,
                    ret: Box::new(self.value(ret, depth - 1)?),
                    variadic,
                    // Only 32-bit x86 has several.
                    convention: match self.machine {
                        Machine::X86 => convention,
                        _ => Convention::Cdecl,
                    },
                })
            }
            leaf::STRUCTURE | leaf::CLASS | leaf::UNION => {
                Some(CType::Named(self.tagged(index)?.spelling()?))
            }
            leaf::ENUM => {
                let complete = self.tagged(self.complete(index)?)?;
                self.spelling(complete.underlying?, depth - 1)
            }
            leaf::ARRAY => {
                let inner = data.u32()?;
                self.spelling(inner, depth - 1)
                    .map(|ty| CType::Array(Box::new(ty)))
            }
            _ => None,
        }
    }

    /// The type of what a function takes or returns, which its qualifiers say nothing of.
    pub(super) fn value(&self, index: u32, depth: usize) -> Option<CType> {
        let vector = self.vector(index, depth).map(|(ty, _)| ty);
        vector.or_else(|| Some(self.spelling(index, depth)?.unqualified()))
    }

    pub(super) fn tagged(&self, index: u32) -> Option<Tagged> {
        let (kind, mut data) = self.record(index)?;
        let tag = match kind {
            leaf::STRUCTURE | leaf::CLASS => Tag::Structure,
            leaf::UNION => Tag::Union,
            leaf::ENUM => Tag::Enumeration,
            _ => return None,
        };
        let (count, properties) = (data.u16()?, data.u16()?);
        let underlying = match tag {
            Tag::Enumeration => Some(data.u32()?),
            _ => None,
        };
        let fields = data.u32()?;
        // The list of base classes and the shape of the virtual table.
        if tag == Tag::Structure {
            data.take(8)?;
        }
        let size = match tag {
            Tag::Enumeration => 0,
            _ => data.number()?,
        };
        Some(Tagged {
            tag,
            count,
            properties,
            fields,
            size,
            underlying,
            name: data.name()?,
        })
    }

    /// The record that completes the one at `index`: itself where it has no
    /// name to find another by.
    pub(super) fn complete(&self, index: u32) -> Option<u32> {
        let tagged = self.tagged(index)?;
        if !valid_identifier(&tagged.name) && !tagged.is_forward() {
            return Some(index);
        }
        let complete = self.complete.get_or_init(|| {
            let mut complete = FxHashMap::default();
            for index in self.records.keys().copied() {
                if let Some(tagged) = self.tagged(index)
                    && !tagged.is_forward()
                {
                    complete
                        .entry((tagged.tag, tagged.name))
                        .and_modify(|known| *known = None)
                        .or_insert(Some(index));
                }
            }
            complete
        });
        complete.get(&(tagged.tag, tagged.name)).copied().flatten()
    }

    /// Calls `visit` with the kind of each entry of the list of fields at
    /// `index`, the two bytes that every entry has after it, and what follows.
    fn entries(
        &self,
        mut index: u32,
        mut visit: impl FnMut(u16, u16, &mut Reader<'_>) -> Option<()>,
    ) -> Option<()> {
        loop {
            let (leaf::FIELDLIST, mut data) = self.record(index)? else {
                return None;
            };
            let mut next = None;
            while let Some(&first) = data.0.first() {
                if first >= 0xf0 {
                    let count = usize::from(first & 0xf);
                    if count == 0 {
                        return None;
                    }
                    data.take(count)?;
                    continue;
                }
                let kind = data.u16()?;
                let attributes = data.u16()?;
                if kind == leaf::INDEX {
                    next = Some(data.u32()?);
                } else {
                    visit(kind, attributes, &mut data)?;
                }
            }
            // A record refers only to those before it.
            match next {
                Some(next) if next < index => index = next,
                Some(_) => return None,
                None => return Some(()),
            }
        }
    }

    /// The contents of a structure, class or union. A virtual base is left out, as its place
    /// is only known at run time, and so is a base of one byte: an empty one takes no room.
    pub fn contents(&self, aggregate: &Tagged) -> Option<Contents> {
        let mut fields: Vec<Field> = Vec::new();
        let mut count = 0;
        let mut plain = aggregate.properties & !property::PLAIN == 0;
        self.entries(aggregate.fields, |kind, attributes, data| {
            count += if kind == leaf::METHOD {
                usize::from(attributes)
            } else {
                1
            };
            let ty = data.u32()?;
            plain &= matches!(kind, leaf::MEMBER | leaf::NESTTYPE | leaf::STMEMBER);
            match kind {
                leaf::MEMBER => {}
                leaf::NESTTYPE | leaf::STMEMBER | leaf::METHOD => return data.name().map(drop),
                leaf::ONEMETHOD => {
                    // One that is the first of its name to be virtual has a slot.
                    if matches!(attributes >> 2 & 7, 4 | 6) {
                        data.u32()?;
                    }
                    return data.name().map(drop);
                }
                leaf::BCLASS => {
                    let at = data.number()?;
                    let size = self.tagged(self.complete(ty)?)?.size;
                    if size > 1 {
                        fields.push(Field {
                            name: None,
                            ty,
                            at,
                            bits: None,
                        });
                    }
                    return Some(());
                }
                leaf::VBCLASS | leaf::IVBCLASS => {
                    data.u32()?;
                    data.number()?;
                    return data.number().map(drop);
                }
                leaf::VFUNCTAB => {
                    if fields.iter().all(|field| field.at != 0) {
                        let table = Field {
                            name: None,
                            ty,
                            at: 0,
                            bits: None,
                        };
                        fields.insert(0, table);
                    }
                    return Some(());
                }
                _ => return None,
            }
            let mut field = Field {
                ty,
                at: data.number()?,
                name: data.name().filter(|name| valid_identifier(name)),
                bits: None,
            };
            if let Some((leaf::BITFIELD, mut data)) = self.record(ty) {
                field.ty = data.u32()?;
                let [length, position] = data.take(2)?.try_into().ok()?;
                field.bits = Some((position, length));
            }
            fields.push(field);
            Some(())
        })?;
        (count == usize::from(aggregate.count)).then_some(Contents { fields, plain })
    }

    /// Whether C code reads an object of the type as it is written the way the
    /// source does, which one whose `volatile` is lost does not.
    pub(super) fn faithful(&self, index: u32, volatile: bool) -> bool {
        let inner = |inner: Option<u32>, volatile| {
            inner.is_some_and(|inner| inner < index && self.faithful(inner, volatile))
        };
        match self.record(index) {
            None => self
                .primitive(index)
                .is_some_and(|(ty, _)| !volatile || !ty.is_pointer()),
            Some((leaf::MODIFIER, data)) => match modifier(data) {
                Some((target, flags)) => inner(Some(target), volatile || flags & VOLATILE != 0),
                None => false,
            },
            Some((leaf::ARRAY, mut data)) => inner(data.u32(), volatile),
            Some((leaf::POINTER, data)) => !volatile && inner(pointed(data, self.machine), false),
            Some((leaf::ENUM | leaf::PROCEDURE, _)) => true,
            Some((kind, _)) => {
                !volatile && matches!(kind, leaf::STRUCTURE | leaf::CLASS | leaf::UNION)
            }
        }
    }

    /// The names of the values of the enumeration at `index`.
    pub fn enumerators(&self, index: u32) -> Option<Vec<(String, i128)>> {
        let enumeration = self.tagged(self.complete(index)?)?;
        let mut found = Vec::new();
        if enumeration.count == 0 {
            return Some(found);
        }
        let underlying = self.spelling(enumeration.underlying?, DEPTH)?;
        self.entries(enumeration.fields, |kind, _, data| {
            if kind != leaf::ENUMERATE {
                return None;
            }
            let mut value = data.signed()?;
            // A negative value may be written as the unsigned one of its bits.
            if let CType::Int {
                bytes,
                signed: true,
            } = underlying
                && value >> (u32::from(bytes) * 8 - 1) == 1
            {
                value -= 1 << (u32::from(bytes) * 8);
            }
            found.push((data.name()?, value));
            Some(())
        })?;
        (found.len() == usize::from(enumeration.count)).then_some(found)
    }

    pub fn layout(&self, index: u32, depth: usize) -> Option<TypeLayout> {
        self.layout_with_budget(index, depth, &mut 4096)
    }

    pub(super) fn layout_with_budget(
        &self,
        index: u32,
        depth: usize,
        budget: &mut usize,
    ) -> Option<TypeLayout> {
        if *budget == 0 {
            return None;
        }
        *budget -= 1;
        if depth == 0 {
            return None;
        }
        if let Some((_, layout)) = self.primitive(index) {
            return Some(layout);
        }
        let (kind, mut data) = self.record(index)?;
        match kind {
            leaf::MODIFIER => {
                let inner = modifier(data)?.0;
                self.layout_with_budget(inner, depth - 1, budget)
            }
            leaf::POINTER => {
                pointed(data, self.machine)?;
                Some(self.pointer_layout())
            }
            leaf::ARRAY => {
                let (Some(inner), Some(_)) = (data.u32(), data.u32()) else {
                    return None;
                };
                let size = data.number()?;
                let element = self.layout_with_budget(inner, depth - 1, budget)?;
                let trivial = element.trivial;
                if element.size == 0 || size == 0 || size % element.size != 0 {
                    return None;
                }
                Some(TypeLayout {
                    size,
                    alignment: element.alignment,
                    kind: LayoutKind::Array {
                        count: size / element.size,
                        element: Box::new(element),
                    },
                    trivial,
                })
            }
            leaf::CLASS | leaf::STRUCTURE | leaf::UNION => {
                self.aggregate_layout(index, depth, budget)
            }
            leaf::ENUM => {
                let complete = self.tagged(self.complete(index)?)?;
                self.layout_with_budget(complete.underlying?, depth - 1, budget)
                    .filter(|layout| matches!(layout.kind, LayoutKind::Integer))
            }
            _ => None,
        }
    }

    /// The type and layout of the vector that a function takes or returns as the type `index`.
    /// It takes and returns no array, so that one stands for the vector of its elements. The
    /// vectors a compiler defines itself are unions with names of their own.
    pub(super) fn vector(&self, index: u32, depth: usize) -> Option<(CType, TypeLayout)> {
        let depth = depth.checked_sub(1)?;
        let (kind, data) = self.record(index)?;
        let size = match kind {
            leaf::MODIFIER => return self.vector(modifier(data)?.0, depth),
            leaf::ARRAY => self.layout(index, depth)?.size,
            leaf::UNION => match self.tagged(index)?.name.as_str() {
                "__n64" => 8,
                "__m128" | "__m128d" | "__m128i" | "__n128" => 16,
                "__m256" | "__m256d" | "__m256i" => 32,
                "__m512" | "__m512d" | "__m512i" => 64,
                _ => return None,
            },
            _ => return None,
        };
        if !vlk_arch::arch::vector_sizes(self.machine.isa()).contains(&size) {
            return None;
        }
        let (ty, kind) = if size == 8 {
            let double = CType::Named("double".to_owned());
            (double, LayoutKind::Float(Precision::Double))
        } else {
            (CType::vector(size), LayoutKind::Vector)
        };
        let layout = TypeLayout {
            size,
            alignment: Some(size),
            kind,
            trivial: true,
        };
        Some((ty, layout))
    }

    /// The alignment is unknown where members are misaligned or the size is not the end of
    /// the last member rounded up to that of the members: the structure is packed, aligned
    /// to more, or has parts that are not listed.
    fn aggregate_layout(&self, index: u32, depth: usize, budget: &mut usize) -> Option<TypeLayout> {
        let aggregate = self.tagged(self.complete(index)?)?;
        let contents = self.contents(&aggregate)?;
        let mut trivial = contents.plain;
        let mut layouts = Vec::new();
        let mut end = 0u64;
        let mut alignment = Some(1);
        for field in contents.fields {
            let layout = self.layout_with_budget(field.ty, depth - 1, budget)?;
            if layout.size == 0 {
                return None;
            }
            trivial &= layout.trivial;
            alignment = alignment
                .zip(layout.alignment.filter(|align| field.at % align == 0))
                .map(|(known, align)| known.max(align));
            let next = field.at.checked_add(layout.size)?;
            if next > aggregate.size {
                return None;
            }
            let mut bit_offset = field.at.checked_mul(8)?;
            if let Some((position, length)) = field.bits {
                let last = u64::from(position) + u64::from(length);
                let integer = matches!(layout.kind, LayoutKind::Integer | LayoutKind::Boolean);
                if !integer || length == 0 || last > layout.size * 8 {
                    return None;
                }
                bit_offset = bit_offset.checked_add(position.into())?;
            }
            end = end.max(next);
            layouts.push(LayoutField {
                bit_offset,
                bit_size: field.bits.map(|(_, length)| length.into()),
                defined: field.bits.is_none() || field.name.is_some(),
                layout,
            });
        }
        if aggregate.size == 0 {
            return None;
        }
        Some(TypeLayout {
            size: aggregate.size,
            alignment: alignment.filter(|alignment| {
                end.checked_next_multiple_of(*alignment) == Some(aggregate.size)
            }),
            kind: if aggregate.tag == Tag::Union {
                LayoutKind::Union(alternatives(layouts)?)
            } else {
                LayoutKind::Struct(nested(layouts)?)
            },
            trivial,
        })
    }

    /// What the function type at `index` returns and takes, whether it takes more, and the
    /// convention of its calls.
    pub fn procedure(&self, index: u32) -> Option<(u32, Vec<u32>, bool, Convention)> {
        let (kind, mut data) = self.record(index)?;
        if !matches!(kind, leaf::PROCEDURE | leaf::MFUNCTION) {
            return None;
        }
        let method = kind == leaf::MFUNCTION;
        let ret = data.u32()?;
        let mut args = Vec::new();
        if method {
            let (_, this) = (data.u32()?, data.u32()?);
            // A static one has none.
            args.extend(Some(this).filter(|this| *this != 0));
            // Its result goes through memory where that of a function does not.
            if self
                .tagged(ret)
                .is_some_and(|ret| ret.tag != Tag::Enumeration)
            {
                return None;
            }
        }
        let receivers = args.len();
        let &[convention, 0] = data.take(2)? else {
            return None;
        };
        let convention = self.machine.convention(convention)?;
        let (Some(count), Some(list)) = (data.u16(), data.u32()) else {
            return None;
        };
        // One that expects a pointer to another part of the object than its class.
        if method && data.u32()? != 0 {
            return None;
        }
        let Some((leaf::ARGLIST, mut data)) = self.record(list) else {
            return None;
        };
        let length = data.u32().map(|n| n as usize)?;
        if length > data.0.len() / 4 || length > 4096 {
            return None;
        }
        for _ in 0..length {
            let arg = data.u32()?;
            args.push(arg);
        }
        // An entry without a type stands for the others; the count may leave it out.
        let variadic = args[receivers..].last() == Some(&0);
        if variadic {
            args.pop();
        }
        let count = usize::from(count);
        if (count != length && count != args.len() - receivers)
            || args.iter().any(|ty| matches!(ty, 0 | 3))
        {
            return None;
        }
        Some((ret, args, variadic, convention))
    }

    /// How many records the types of all of them may be read from together.
    pub(super) fn budget(&self) -> usize {
        let bytes: usize = self.records.values().map(|(_, bytes)| bytes.len()).sum();
        bytes.saturating_mul(16).max(1 << 20)
    }

    /// The C definition of each structure and union with a name and a known
    /// layout, by its record, and its members as calls compare them.
    pub fn definitions(&self) -> &BTreeMap<u32, (Definition, Vec<CallMember>)> {
        self.definitions.get_or_init(|| {
            let mut budget = self.budget();
            let indices = self.records.keys().copied();
            indices
                .filter_map(|index| Some((index, self.definition(index, &mut budget)?)))
                .collect()
        })
    }

    fn definition(&self, index: u32, budget: &mut usize) -> Option<(Definition, Vec<CallMember>)> {
        let name = self.tagged(index)?.spelling()?;
        if self.complete(index) != Some(index) {
            return None;
        }
        let original = self.layout_with_budget(index, DEPTH, budget)?;
        let aggregate = aggregate(&original);
        let parts = self.parts(index, aggregate, DEPTH, budget)?;
        let generated = self.generated(index, DEPTH, budget);
        let compatible = |convention: &Convention| {
            let abi = Abi::new(*convention, vlk_base::target::Format::Pe);
            generated.as_ref().is_ok_and(|generated| {
                vlk_types::types::abi::compatible(abi, &original, generated).is_ok()
            })
        };
        let conventions = self.machine.conventions().iter().copied();
        definition(
            name,
            parts,
            aggregate,
            conventions.filter(compatible).collect(),
        )
    }

    /// The parts of the definition of the complete structure or union at `index`.
    fn parts(
        &self,
        index: u32,
        aggregate: Aggregate,
        depth: usize,
        budget: &mut usize,
    ) -> Option<Vec<Part>> {
        let mut members: Vec<Part> = Vec::new();
        for field in self.contents(&self.tagged(index)?)?.fields {
            let (ty, mut at) = (field.ty, field.at);
            let mut width = self.layout_with_budget(ty, depth, budget)?.size;
            // One of a structure without a name, which began with the last.
            if aggregate.union && at != 0 {
                members.pop();
                members.push(Part::Gap {
                    at: 0,
                    width: at + width,
                });
                continue;
            }
            let mut shared = field.bits.is_some();
            // The bytes of a union without a name are a gap, as those of any
            // member without one.
            while !aggregate.union
                && let Some(end) = members.last().map(Part::end).filter(|end| *end > at)
                && let Some(last) = members.pop()
            {
                width = end.max(at + width) - at.min(last.start());
                at = at.min(last.start());
                shared = true;
            }
            let name = field.name.filter(|_| !shared);
            members.push(match name.zip(self.spelling(ty, DEPTH).map(assignable)) {
                Some((name, spelling)) => Part::Field {
                    declaration: self.declaration(ty, &name, DEPTH)?,
                    name,
                    spelling,
                    ty: source(ty),
                    at,
                    width,
                    layout: self.generated(ty, depth - 1, budget),
                },
                None => Part::Gap { at, width },
            });
        }
        Some(arranged(members, aggregate))
    }

    /// The layout of a type as the definitions written for it have it.
    fn generated(
        &self,
        index: u32,
        depth: usize,
        budget: &mut usize,
    ) -> Result<TypeLayout, AbiIssue> {
        let layout = self.layout_with_budget(index, depth, budget);
        let layout = layout.ok_or(AbiIssue::UnknownLayout)?;
        let inner = self.record(index).and_then(|(_, mut data)| data.u32());
        let inner = inner.ok_or(AbiIssue::UnknownLayout);
        if self
            .record(index)
            .is_some_and(|(kind, _)| kind == leaf::MODIFIER)
        {
            return self.generated(inner?, depth - 1, budget);
        }
        match layout.kind {
            LayoutKind::Array { count, .. } => {
                let element = self.generated(inner?, depth - 1, budget)?;
                Ok(TypeLayout {
                    size: layout.size,
                    alignment: element.alignment,
                    trivial: element.trivial,
                    kind: LayoutKind::Array {
                        count,
                        element: Box::new(element),
                    },
                })
            }
            LayoutKind::Struct(_) | LayoutKind::Union(_) => {
                let parts = self
                    .complete(index)
                    .and_then(|index| self.parts(index, aggregate(&layout), depth, budget));
                laid_out(parts.ok_or(AbiIssue::UnknownLayout)?, &layout)
            }
            _ => Ok(layout),
        }
    }

    /// The fields the definitions declare.
    pub fn members(&self) -> Members {
        let mut fields: StructureFields<u32> = FxHashMap::default();
        for (&index, (definition, _)) in self.definitions() {
            let Some(aggregate) = self.tagged(index) else {
                continue;
            };
            let mut list = Vec::new();
            let contents = self.contents(&aggregate);
            for field in contents.map_or_else(Vec::new, |contents| contents.fields) {
                if field.bits.is_none()
                    && let Some(name) = field.name
                    && definition.fields.contains(&name)
                {
                    list.push((field.at, name, field.ty));
                }
            }
            fields.insert(index, (Some(aggregate.name), list));
        }
        let left = Cell::new(self.budget());
        Walk {
            fields: &fields,
            resolve: &|mut index| {
                while let Some((leaf::MODIFIER, data)) = self.record(index)
                    && let Some((inner, _)) = modifier(data).filter(|(inner, _)| *inner < index)
                {
                    index = inner;
                }
                self.complete(index).unwrap_or(index)
            },
            describe: &|index| {
                let layout = self.layout(index, DEPTH)?;
                Some((assignable(self.spelling(index, DEPTH)?), layout.size))
            },
            count: &|| {
                left.set(left.get().checked_sub(1)?);
                Some(())
            },
        }
        .members()
    }

    fn declaration(&self, index: u32, text: &str, depth: usize) -> Option<String> {
        if depth == 0 {
            return None;
        }
        match self.record(index) {
            Some((leaf::MODIFIER, data)) => {
                let declaration = self.declaration(modifier(data)?.0, text, depth - 1)?;
                Some(member(declaration, &self.spelling(index, depth)?))
            }
            Some((leaf::ARRAY, mut data)) => {
                let inner = data.u32()?;
                let LayoutKind::Array { count, .. } = self.layout(index, depth)?.kind else {
                    return None;
                };
                self.declaration(inner, &format!("{text}[{count}]"), depth - 1)
            }
            _ => Some(format!(
                "{};",
                self.spelling(index, depth)?.declaration(text)
            )),
        }
    }
}

/// How many types deep a type is followed.
const DEPTH: usize = 16;

pub(super) fn source(index: u32) -> TypeSource {
    TypeSource {
        unit: super::SOURCE,
        die: index as usize,
    }
}

/// The fields of a structure, from its members in the order of their
/// declaration. The members of a structure or union without a name are listed
/// among those of the one that holds it: those that overlap were in a union.
fn nested(members: Vec<LayoutField>) -> Option<Vec<LayoutField>> {
    let mut groups: Vec<Vec<LayoutField>> = Vec::new();
    for member in members {
        let start = member.bit_offset;
        let mut group = vec![member];
        while let Some(mut last) = groups.pop_if(|last| last.iter().any(|field| end(field) > start))
        {
            last.append(&mut group);
            group = last;
        }
        groups.push(group);
    }
    let union = |mut group: Vec<LayoutField>| {
        if group.len() == 1 {
            return group.pop();
        }
        // A union has more than one member at its start.
        let start = group[0].bit_offset;
        let members = group.iter().filter(|field| field.bit_offset == start);
        if members.count() < 2 {
            return None;
        }
        Some(unnamed(start, alternatives(group)?, LayoutKind::Union))
    };
    groups.into_iter().map(union).collect()
}

/// The fields of a union, from its members in the order of their declaration:
/// one that is not at the start is in a structure without a name.
fn alternatives(members: Vec<LayoutField>) -> Option<Vec<LayoutField>> {
    let base = members.first()?.bit_offset;
    let mut found: Vec<Vec<LayoutField>> = Vec::new();
    for mut member in members {
        member.bit_offset = member.bit_offset.checked_sub(base)?;
        match found.last_mut() {
            Some(last) if member.bit_offset != 0 => last.push(member),
            _ => found.push(vec![member]),
        }
    }
    let structure = |mut fields: Vec<LayoutField>| {
        if fields.len() == 1 {
            return fields.pop();
        }
        Some(unnamed(0, nested(fields)?, LayoutKind::Struct))
    };
    found.into_iter().map(structure).collect()
}

fn end(field: &LayoutField) -> u64 {
    field.bit_offset + field.bit_size.unwrap_or(field.layout.size * 8)
}

fn unnamed(
    bit_offset: u64,
    fields: Vec<LayoutField>,
    kind: fn(Vec<LayoutField>) -> LayoutKind,
) -> LayoutField {
    let alignment = fields.iter().filter_map(|field| field.layout.alignment);
    let alignment = alignment.max().unwrap_or(1);
    let bytes = fields.iter().map(end).max().unwrap_or(0).div_ceil(8);
    LayoutField {
        bit_offset,
        bit_size: None,
        defined: true,
        layout: TypeLayout {
            size: bytes.next_multiple_of(alignment),
            alignment: Some(alignment),
            kind: kind(fields),
            trivial: true,
        },
    }
}

fn aggregate(layout: &TypeLayout) -> Aggregate {
    Aggregate {
        union: matches!(layout.kind, LayoutKind::Union(_)),
        size: layout.size,
        alignment: layout.alignment,
        padding: Padding::Declared,
    }
}
