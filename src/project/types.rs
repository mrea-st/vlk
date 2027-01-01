use rustc_hash::FxHashSet;
use std::collections::BTreeMap;

use crate::arch::DataModel;
use crate::error::Result;
use crate::prototypes::headers::{Declared, Platform, header};
use crate::target::{Format, Isa};
use crate::types::{
    AbiIssue, CType, Convention, DeclaredSignature, Definition, Member, fixed_width_integer,
};

use super::{Project, Target, error};

const MISPLACED: &str =
    "`const` and `volatile` are kept only of what a pointer points to, as in `const char *`";

/// Whether an annotation can give `name`: an identifier of C that vlk does not use itself.
#[must_use]
pub fn is_name(name: &str) -> bool {
    !name.is_empty()
        && !name.starts_with(|c: char| c.is_ascii_digit())
        && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        && !crate::types::reserved_identifier(name)
        && !name.starts_with('_')
        && !name.starts_with("vlk_")
        && !name.starts_with("VLK_")
        && !matches!(
            name,
            "va_arg" | "va_start" | "va_end" | "va_copy" | "va_list"
        )
        && !name.strip_prefix("sub_").is_some_and(|suffix| {
            !suffix.is_empty() && suffix.bytes().all(|byte| byte.is_ascii_hexdigit())
        })
}

/// The scalars and the library types of a target.
#[derive(Clone, Copy)]
pub(crate) struct Layout {
    pointer: u8,
    long: u8,
    /// The alignment of an 8-byte integer.
    wide: u64,
    /// Whose headers declare its library types, or either where that is open.
    platform: Option<Platform>,
}

impl Layout {
    /// That of a target of which no more is known.
    pub(super) const ANY: Self = Self {
        pointer: 8,
        long: 8,
        wide: 8,
        platform: None,
    };

    pub(crate) fn of(isa: Isa, format: Format) -> Self {
        let model = DataModel::of(isa, format);
        Self {
            pointer: model.pointer,
            long: model.long,
            wide: match (isa, format) {
                (Isa::I386, Format::Pe | Format::Coff) => 8,
                (Isa::I386, _) => 4,
                _ => 8,
            },
            platform: Some(Platform::of(Some(format))),
        }
    }

    /// The integer `name` is where its width differs between targets, or has more than 32 bits.
    fn integer(self, name: &str) -> Option<CType> {
        Some(match name {
            "int64_t" | "long long" | "long long int" => CType::I64,
            "uint64_t" | "unsigned long long" | "unsigned long long int" => CType::U64,
            "long" | "long int" => CType::int(self.long, true),
            "unsigned long" | "unsigned long int" => CType::int(self.long, false),
            "ssize_t" | "intptr_t" | "ptrdiff_t" => CType::int(self.pointer, true),
            "size_t" | "uintptr_t" => CType::int(self.pointer, false),
            _ => return None,
        })
    }

    /// Whether a header of the library declares the type `name`, which is no integer above.
    pub(super) fn declares(self, name: &str) -> bool {
        let declares = |platform| {
            let mut kinds = [Declared::Type, Declared::Record].into_iter();
            kinds.any(|kind| header(platform, kind, name).is_some())
        };
        self.integer(name).is_none()
            && fixed_width_integer(name).is_none()
            && self.platform.map_or_else(
                || declares(Platform::Linux) || declares(Platform::MacOs),
                declares,
            )
    }
}

pub(super) fn unsupported(reason: String) -> crate::error::Error {
    error("unsupported_type", reason)
}

pub(super) struct Types {
    pub(super) layout: Layout,
    known: BTreeMap<String, (CType, u64, u64)>,
    pub definitions: Vec<Definition>,
    pub members: Vec<Member>,
    pub declarations: Vec<String>,
    pub ordinary_names: FxHashSet<String>,
}

impl Types {
    pub fn new(project: &Project, layout: Layout) -> Result<Self> {
        let mut types = Self {
            layout,
            known: BTreeMap::new(),
            definitions: Vec::new(),
            members: Vec::new(),
            declarations: Vec::new(),
            ordinary_names: FxHashSet::default(),
        };
        let mut tags = FxHashSet::default();
        for entry in &project.annotations {
            if let Target::Declaration { name } = &entry.target
                && let Some(tag) = name
                    .strip_prefix("struct ")
                    .or_else(|| name.strip_prefix("enum "))
                && !tags.insert(tag)
            {
                return Err(error(
                    "invalid_declaration",
                    "struct and enum tags must be distinct",
                ));
            }
        }
        // Forward declarations allow pointers to structures defined later.
        for entry in &project.annotations {
            if let Target::Declaration { name } = &entry.target
                && let Some(tag) = name.strip_prefix("struct ")
                && is_name(tag)
            {
                types
                    .known
                    .insert(name.clone(), (CType::Named(name.clone()), 0, 1));
            }
        }
        for entry in &project.annotations {
            if let Target::Declaration { name } = &entry.target {
                types.declaration(name, entry.text.as_deref().unwrap_or_default())?;
            }
        }
        Ok(types)
    }

    /// The type `text` is, or why it is none that can be given.
    pub fn parse(&self, text: &str) -> std::result::Result<CType, String> {
        let text = text.trim();
        if text.len() > 4096 || text.bytes().filter(|b| *b == b'*').count() > 16 {
            return Err("type exceeds supported length or pointer depth".to_owned());
        }
        let ty = self.target(text)?;
        if ty.is_const() || ty.is_volatile() {
            return Err(MISPLACED.to_owned());
        }
        Ok(ty)
    }

    /// The type `text`, which a pointer may point to.
    fn target(&self, text: &str) -> std::result::Result<CType, String> {
        if let Some(base) = text.trim_end().strip_suffix('*') {
            let ty = self.target(base)?;
            let mut depth = 1;
            let mut target = &ty;
            while let CType::Pointer(inner) = target {
                depth += 1;
                if depth > 16 {
                    return Err("expanded type exceeds supported pointer depth".to_owned());
                }
                target = inner;
            }
            return Ok(CType::pointer_to(ty));
        }
        let (qualifiers, words): (Vec<&str>, Vec<&str>) = text
            .split_whitespace()
            .partition(|word| matches!(*word, "const" | "volatile"));
        let name = words.join(" ");
        let ty = if let Some((ty, _, _)) = self.known.get(&name) {
            ty.clone()
        } else if name == "void" {
            CType::Void
        } else if matches!(name.as_str(), "char" | "bool" | "float" | "double")
            || self.layout.declares(&name)
        {
            CType::Named(name)
        } else if let Some(ty) = fixed_width_integer(&name).or_else(|| self.layout.integer(&name)) {
            ty
        } else if name.contains('*') {
            return Err(MISPLACED.to_owned());
        } else {
            return Err(format!("unsupported C type: {}", text.trim()));
        };
        match qualifiers.as_slice() {
            [] => Ok(ty),
            _ if ty.is_pointer() => Err(MISPLACED.to_owned()),
            qualifiers => Ok(CType::Named(format!("{} {ty}", qualifiers.join(" ")))),
        }
    }

    pub fn layout(&self, ty: &CType) -> Result<(u64, u64)> {
        self.object(ty)
            .ok_or_else(|| error("unknown_layout", format!("the size of {ty} is not known")))
    }

    /// The size and the alignment of an object of the type `ty`, where they are known and any
    /// bytes are a value of it.
    pub fn object(&self, ty: &CType) -> Option<(u64, u64)> {
        if let CType::Named(name) = ty
            && let Some((_, size, align)) = self.known.get(name)
        {
            return (*size > 0).then_some((*size, *align));
        }
        let size = ty.size(self.layout.pointer).filter(|_| !ty.is_bool())?;
        let wide = size == 8 && !ty.is_pointer();
        let align = if wide {
            self.layout.wide
        } else {
            u64::from(size)
        };
        Some((u64::from(size), align))
    }

    fn parse_named_declaration(&self, text: &str) -> Result<(String, CType)> {
        let text = text.trim();
        if !text.is_ascii() {
            return Err(error(
                "invalid_declaration",
                "C declarations must use ASCII identifiers",
            ));
        }
        let start = text
            .rfind(|c: char| !c.is_ascii_alphanumeric() && c != '_')
            .map_or(0, |index| index + 1);
        let name = &text[start..];
        if !is_name(name) {
            return Err(error(
                "invalid_declaration",
                format!("expected a named scalar declaration: {text}"),
            ));
        }
        let ty = self.parse(&text[..start]).map_err(unsupported)?;
        Ok((name.to_owned(), ty))
    }

    pub fn signature(&self, text: &str) -> Result<DeclaredSignature> {
        let Some((ret, params)) = text.trim().trim_end_matches(';').split_once('(') else {
            return Err(error(
                "invalid_signature",
                "expected return_type (type name, ...)",
            ));
        };
        let Some(params) = params.strip_suffix(')') else {
            return Err(error("invalid_signature", "signature must end with ')'"));
        };
        let ret = self.parse(ret).map_err(unsupported)?;
        if ret != CType::Void && !ret.is_pointer() && ret.integer().is_none() {
            return Err(error(
                "unsupported_signature",
                "only integer and pointer results are supported",
            ));
        }
        let mut names = FxHashSet::default();
        let mut parsed = Vec::new();
        if !params.trim().is_empty() && params.trim() != "void" {
            for param in params.split(',') {
                let (name, ty) = self.parse_named_declaration(param)?;
                if (!ty.is_pointer() && ty.integer().is_none()) || !names.insert(name.clone()) {
                    return Err(error(
                        "unsupported_signature",
                        "parameters require distinct names and integer or pointer types",
                    ));
                }
                parsed.push((name, ty));
            }
        }
        Ok(DeclaredSignature {
            params: parsed,
            ret,
            variadic: false,
            abi: Err(AbiIssue::UnsupportedType),
        })
    }

    fn declaration(&mut self, name: &str, text: &str) -> Result<()> {
        let text = text.trim();
        let emitted = text.split_whitespace().collect::<Vec<_>>().join(" ");
        if let Some(alias) = text
            .strip_prefix("typedef ")
            .and_then(|s| s.strip_suffix(';'))
        {
            return self.typedef_declaration(name, alias, emitted);
        }
        let Some((head, body)) = text.split_once('{') else {
            return Err(error(
                "invalid_declaration",
                "expected struct, enum, or typedef declaration",
            ));
        };
        let Some(body) = body.trim().strip_suffix("};") else {
            return Err(error(
                "invalid_declaration",
                "declaration must end with '};'",
            ));
        };
        if head.trim() != name {
            return Err(error(
                "invalid_declaration",
                "declaration name does not match its key",
            ));
        }
        if let Some(tag) = name.strip_prefix("enum ") {
            return self.enum_declaration(name, tag, body, emitted);
        }
        let Some(tag) = name.strip_prefix("struct ") else {
            return Err(error(
                "unsupported_declaration",
                "only struct, enum, and typedef declarations are supported",
            ));
        };
        self.struct_declaration(name, tag, body, emitted)
    }

    fn typedef_declaration(&mut self, name: &str, alias: &str, emitted: String) -> Result<()> {
        let (found, ty) = self.parse_named_declaration(alias)?;
        if found != name
            || self.known.contains_key(name)
            || !self.ordinary_names.insert(name.to_owned())
        {
            return Err(error(
                "invalid_declaration",
                "typedef name is duplicate or does not match its key",
            ));
        }
        let (size, align) = self.layout(&ty)?;
        self.known.insert(name.to_owned(), (ty, size, align));
        self.declarations.push(emitted);
        Ok(())
    }

    fn enum_declaration(
        &mut self,
        name: &str,
        tag: &str,
        body: &str,
        emitted: String,
    ) -> Result<()> {
        if !is_name(tag) || body.trim().is_empty() {
            return Err(error("invalid_declaration", "invalid enum"));
        }
        let mut names = FxHashSet::default();
        let mut next = 0i64;
        for value in body.trim().trim_end_matches(',').split(',') {
            let (key, number) = match value.trim().split_once('=') {
                Some((key, number)) => (key.trim(), number.trim().parse::<i64>().ok()),
                None => (value.trim(), Some(next)),
            };
            let Some(number) = number.filter(|n| i32::try_from(*n).is_ok()) else {
                return Err(error(
                    "invalid_declaration",
                    "enum values must be decimal signed 32-bit integers",
                ));
            };
            if !is_name(key) || !names.insert(key) || !self.ordinary_names.insert(key.to_owned()) {
                return Err(error(
                    "invalid_declaration",
                    "invalid or duplicate enum member",
                ));
            }
            next = number.saturating_add(1);
        }
        self.known
            .insert(name.to_owned(), (CType::int(4, true), 4, 4));
        self.declarations.push(emitted);
        Ok(())
    }

    fn struct_declaration(
        &mut self,
        name: &str,
        tag: &str,
        body: &str,
        emitted: String,
    ) -> Result<()> {
        if !is_name(tag) || body.trim().is_empty() {
            return Err(error("invalid_declaration", "invalid struct"));
        }
        let mut offset = 0u64;
        let mut alignment = 1u64;
        let mut members = Vec::new();
        let mut fields = Vec::new();
        let mut contains = Vec::new();
        for field in body.trim().trim_end_matches(';').split(';') {
            let (field, ty) = self.parse_named_declaration(field)?;
            if field.starts_with("gap_0x") {
                return Err(error(
                    "invalid_declaration",
                    "field name conflicts with explicit padding",
                ));
            }
            if fields.contains(&field) {
                return Err(error("invalid_declaration", "duplicate struct field"));
            }
            let (size, align) = self.layout(&ty)?;
            let previous = offset;
            offset = match offset.checked_add(align - 1) {
                Some(value) => value & !(align - 1),
                None => return Err(error("layout_overflow", "struct offset overflow")),
            };
            if offset > previous {
                members.push(format!(
                    "uint8_t gap_0x{previous:x}[0x{:x}];",
                    offset - previous
                ));
            }
            if offset > i64::MAX as u64 {
                return Err(error(
                    "layout_overflow",
                    "struct offset exceeds signed address range",
                ));
            }
            self.members.push(Member {
                structure: tag.to_owned(),
                offset: offset as i64,
                name: field.clone(),
                ty: ty.clone(),
                width: size,
            });
            members.push(format!("{ty} {field};"));
            fields.push(field);
            if let CType::Named(nested) = &ty {
                contains.push(nested.clone());
            }
            alignment = alignment.max(align);
            offset = match offset.checked_add(size) {
                Some(value) => value,
                None => return Err(error("layout_overflow", "struct size overflow")),
            };
        }
        let size = match offset.checked_add(alignment - 1) {
            Some(value) => value & !(alignment - 1),
            None => return Err(error("layout_overflow", "struct size overflow")),
        };
        if size > offset {
            members.push(format!("uint8_t gap_0x{offset:x}[0x{:x}];", size - offset));
        }
        self.known.insert(
            name.to_owned(),
            (CType::Named(name.to_owned()), size, alignment),
        );
        self.definitions.push(Definition {
            name: name.to_owned(),
            members,
            fields,
            contains,
            size,
            alignment: Some(alignment),
            compatible_with: if self.layout.pointer == 8 {
                vec![
                    Convention::SysV,
                    Convention::Win64,
                    Convention::Aapcs64,
                    Convention::AppleArm64,
                    Convention::WindowsArm64,
                ]
            } else {
                vec![Convention::Aapcs32, Convention::AppleArm32]
            },
        });
        self.declarations.push(emitted);
        Ok(())
    }
}
