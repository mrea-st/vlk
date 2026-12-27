//! What the calls of a function printed before its callees' definitions are known leave
//! open: the types those declare.

use std::borrow::Cow;
use std::cell::RefCell;
use std::sync::Arc;

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_types::types::CType;

use crate::render::int::{ALL, Form, Int, Printed, ValueKind};
use crate::render::unit::{Prototypes, Signature, returned_alike};

/// An open part of the code stands between two characters no C text has, the first followed
/// by one that numbers it.
const OPEN: char = '\u{3}';
const CLOSE: char = '\u{4}';
const FIRST: u32 = 0xf_0000;

/// The part of a call whose type its callee's definition tells.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(in crate::render) struct Part {
    callee: Arc<str>,
    place: Place,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Place {
    /// Its name, where the call passes `count` arguments and may read the result.
    Callee {
        count: usize,
        read: bool,
    },
    Argument(Box<Argument>),
    /// The result, read as an integer or a pointer of this type.
    Result(CType),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct Argument {
    position: usize,
    kind: ValueKind,
    ty: Int,
    precedence: u8,
    /// The pointer it was converted from.
    start: Option<Arc<Printed>>,
    /// The callee whose own result is passed.
    result: Option<Arc<str>>,
}

/// The open parts of a function's calls, by number.
#[derive(Clone, Debug, Default)]
pub(in crate::render) struct Parts(Vec<Arc<Part>>);

#[derive(Default)]
pub(in crate::render) struct Opened {
    parts: Parts,
    /// The numbers of the parts of each callee.
    numbers: FxHashMap<Arc<str>, Vec<usize>>,
}

/// `value`, the argument at `position` of a call to `callee`, written `text` there.
pub(super) fn argument(
    callee: &str,
    position: usize,
    value: &Printed,
    text: String,
    opened: &RefCell<Opened>,
) -> String {
    let result = opened.borrow().result_of(&text).cloned();
    let argument = match &value.kind {
        _ if result.is_some() => Argument {
            position,
            kind: ValueKind::Integer,
            ty: Int::INT,
            precedence: 12,
            start: None,
            result,
        },
        ValueKind::Integer if value.text == "0" => return text,
        ValueKind::Integer | ValueKind::Pointer(_) => Argument {
            position,
            kind: value.kind.clone(),
            ty: value.ty,
            precedence: value.precedence,
            start: match &value.form {
                Form::Converted(start) => Some(Arc::clone(start)),
                _ => None,
            },
            result: None,
        },
        ValueKind::Float(_) | ValueKind::Opaque => return text,
    };
    let place = Place::Argument(Box::new(argument));
    opened.borrow_mut().mark(callee, place, text)
}

/// `callee`, where a call passes it `count` arguments and may `read` its result.
pub(super) fn callee(callee: &str, count: usize, read: bool, opened: &RefCell<Opened>) -> String {
    let place = Place::Callee { count, read };
    opened.borrow_mut().mark(callee, place, callee.to_owned())
}

/// `text`, a call to `callee` whose result is read as an integer or a pointer of type `ty`.
pub(super) fn result(callee: &str, ty: CType, text: String, opened: &RefCell<Opened>) -> String {
    opened.borrow_mut().mark(callee, Place::Result(ty), text)
}

/// How long `text` is once its open parts are closed.
pub(super) fn length(text: &str) -> usize {
    let marks: usize = text
        .matches([OPEN, CLOSE])
        .map(|mark| match mark.starts_with(OPEN) {
            true => 1 + char::from_u32(FIRST).map_or(0, char::len_utf8),
            false => 1,
        })
        .sum();
    text.len() - marks
}

impl Opened {
    fn mark(&mut self, callee: &str, place: Place, text: String) -> String {
        let known = self.numbers.get_key_value(callee);
        let callee = known.map_or_else(|| callee.into(), |(known, _)| Arc::clone(known));
        let numbers = self.numbers.entry(Arc::clone(&callee)).or_default();
        let part = Part { callee, place };
        let known = numbers
            .iter()
            .copied()
            .find(|number| *self.parts.0[*number] == part);
        let number = known.unwrap_or(self.parts.0.len());
        let Some(name) = u32::try_from(number)
            .ok()
            .and_then(|number| char::from_u32(FIRST + number))
        else {
            return text;
        };
        if known.is_none() {
            numbers.push(number);
            self.parts.0.push(Arc::new(part));
        }
        format!("{OPEN}{name}{text}{CLOSE}")
    }

    /// The callee when all of `text` is one call whose result is open, read as an integer.
    fn result_of(&self, text: &str) -> Option<&Arc<str>> {
        let (part, rest) = self.parts.of(text.strip_prefix(OPEN)?)?;
        let mut depth = 1usize;
        let end = rest.find(|c| {
            depth += usize::from(c == OPEN);
            depth -= usize::from(c == CLOSE);
            depth == 0
        });
        (matches!(&part.place, Place::Result(ty) if !ty.is_pointer())
            && end == rest.len().checked_sub(CLOSE.len_utf8()))
        .then_some(&part.callee)
    }

    pub(in crate::render) fn starts(&self) -> impl Iterator<Item = &str> {
        self.parts.starts()
    }

    pub(in crate::render) fn take(&mut self) -> Parts {
        let mut parts = std::mem::take(&mut self.parts);
        parts.0.shrink_to_fit();
        parts
    }
}

impl Parts {
    pub(in crate::render) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Keeps those that are in `common` as well only once in memory, and adds the others to it.
    pub(in crate::render) fn share(&mut self, common: &mut FxHashSet<Arc<Part>>) {
        for part in &mut self.0 {
            match common.get(part) {
                Some(known) => *part = Arc::clone(known),
                None => {
                    common.insert(Arc::clone(part));
                }
            }
        }
    }

    /// The part whose number `text` begins with, and what follows it.
    fn of<'a>(&self, text: &'a str) -> Option<(&Part, &'a str)> {
        let mut rest = text.chars();
        let number = u32::from(rest.next()?).checked_sub(FIRST)?;
        Some((self.0.get(number as usize)?, rest.as_str()))
    }

    /// The pointers that arguments were converted from, one of which closing a part may
    /// write in place of the argument.
    pub(in crate::render) fn starts(&self) -> impl Iterator<Item = &str> {
        self.0.iter().filter_map(|part| match &part.place {
            Place::Argument(argument) => Some(argument.start.as_ref()?.text.as_str()),
            _ => None,
        })
    }

    /// The callees `code` passes one of `places` to.
    pub(in crate::render) fn given(&self, code: &str, places: Vec<String>) -> Vec<Arc<str>> {
        let holds = |text: &str| places.iter().any(|place| text.contains(place.as_str()));
        if places.is_empty() || !holds(code) {
            return Vec::new();
        }
        let mut callees = Vec::new();
        let mut within = Vec::new();
        for (at, mark) in code.match_indices([OPEN, CLOSE]) {
            if mark.starts_with(OPEN) {
                let part = self.of(&code[at + mark.len()..]);
                within.push((at, part.expect("an open part has a number").0));
                continue;
            }
            let (start, part) = within.pop().expect("a part closes once it is open");
            if let Place::Argument(argument) = &part.place
                && (holds(&code[start..at])
                    || argument
                        .start
                        .as_ref()
                        .is_some_and(|start| holds(&start.text)))
            {
                callees.push(Arc::clone(&part.callee));
            }
        }
        callees
    }

    /// `code`, printed with the callees `declared` as given, with each open part converted
    /// to what the definition of its callee declares; one no definition is known of stays
    /// as it is.
    pub(in crate::render) fn closed<'c>(
        &self,
        code: &'c str,
        declared: &FxHashMap<&str, &Signature>,
        prototypes: &Prototypes,
    ) -> Cow<'c, str> {
        if self.is_empty() {
            return code.into();
        }
        let mut output = String::with_capacity(code.len());
        let mut within = Vec::new();
        let mut rest = code;
        while let Some(at) = rest.find([OPEN, CLOSE]) {
            output.push_str(&rest[..at]);
            let opens = rest[at..].starts_with(OPEN);
            rest = &rest[at + OPEN.len_utf8()..];
            if opens {
                let (part, after) = self.of(rest).expect("an open part has a number");
                within.push((output.len(), part));
                rest = after;
            } else {
                let (start, part) = within.pop().expect("a part closes once it is open");
                let text = output.split_off(start);
                let closed = part.closed(text, self, declared, prototypes);
                let postfix = rest.starts_with("->") || rest.starts_with('[');
                output.push_str(&closed.within(if postfix { 13 } else { 0 }, false).text);
            }
        }
        output.push_str(rest);
        output.into()
    }
}

impl Part {
    fn closed(
        &self,
        text: String,
        parts: &Parts,
        declared: &FxHashMap<&str, &Signature>,
        prototypes: &Prototypes,
    ) -> Printed {
        let open = |text| Printed::opaque(text, 13);
        let Some(prototype) = prototypes.get(self.callee.as_ref()) else {
            return open(text);
        };
        match &self.place {
            // C calls a function with other arguments than it takes, or for another kind of
            // value than it returns, as machine code may, only through a pointer.
            Place::Callee { count, read } => {
                let declared = declared.get(self.callee.as_ref());
                let other = declared
                    .filter(|declared| *read && !returned_alike(&declared.ret, &prototype.ret));
                if other.is_none() && prototype.takes.is_none_or(|takes| takes == *count) {
                    return open(text);
                }
                let ret = other.map_or(&prototype.ret, |declared| &declared.ret);
                let params = declared
                    .filter(|declared| declared.params.len() == *count)
                    .map_or(String::new(), |declared| declared.passing(prototype));
                let pointer = crate::render::declaration(ret, &format!("(*)({params})"));
                open(format!("(({pointer}){text})"))
            }
            Place::Argument(argument) => {
                let returned = argument
                    .result
                    .as_deref()
                    .and_then(|callee| Some(&prototypes.get(callee)?.ret));
                // Closed, it is the address as an integer already.
                let ty = if returned.is_some_and(CType::is_pointer) {
                    Int::U64
                } else {
                    argument.ty
                };
                let form = argument.start.as_ref().map_or(Form::Plain, |start| {
                    let text = parts.closed(&start.text, declared, prototypes).into_owned();
                    Form::Converted(Arc::new(Printed {
                        text,
                        ..start.as_ref().clone()
                    }))
                });
                let value = Printed {
                    kind: argument.kind.clone(),
                    form,
                    ..Printed::new(text, ty, ALL, argument.precedence)
                };
                match prototype.params.get(argument.position) {
                    Some(CType::Pointer(target)) => value.converted_to(target),
                    Some(param) if param.integer().is_some() && !param.is_bool() => {
                        value.address_integer()
                    }
                    _ => value,
                }
            }
            Place::Result(read) => {
                let returned = match (&prototype.ret, prototype.ret.integer()) {
                    (CType::Pointer(target), _) => {
                        Printed::pointer(text, 13, Some(target.as_ref().clone()))
                    }
                    (_, Some((bits, signed))) => {
                        Printed::new(text, Int::promoted(bits, signed), ALL, 13)
                    }
                    _ => return open(text),
                };
                match (read, read.integer(), prototype.ret.integer()) {
                    (CType::Pointer(_), ..) if *read == prototype.ret => returned,
                    (CType::Pointer(target), ..) if returned.is_pointer() => {
                        returned.pointing(target)
                    }
                    (CType::Pointer(target), ..) => returned.converted_to(target),
                    // Of a wider result the caller reads the low part.
                    (_, Some((bits, signed)), Some((wide, sign)))
                        if wide > bits || (wide == bits && sign != signed && bits >= 32) =>
                    {
                        returned.cast(bits, signed, ALL)
                    }
                    _ => returned.address_integer(),
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::render::unit::Prototype;

    #[test]
    fn open_parts_take_the_types_of_the_definitions() {
        let opened = RefCell::new(Opened::default());
        let number = Printed::new("x".into(), Int::U32, ALL, 13);
        let word = Printed::word("a + b".into());
        let word = Printed {
            precedence: 10,
            ..word
        };
        let pointer = Printed::pointer("p".into(), 13, Some(CType::U32));
        let pass = |callee: &str, value: &Printed| {
            let text = argument(callee, 0, value, value.text.clone(), &opened);
            format!("{callee}({text})")
        };
        let inner = result("find", CType::U64, "find()".into(), &opened);
        let inner = Printed::opaque(inner, 13);
        let bytes = Printed::pointer("q".into(), 13, None).pointing(&CType::int(1, false));
        let words = CType::pointer_to(CType::U32);
        let found = result("find", words, "find()".into(), &opened);
        let found = Printed::pointer(found, 13, Some(CType::U32));
        let code = [
            pass("fill", &number),
            pass("fill", &word),
            pass("fill", &pointer),
            pass("fill", &inner),
            pass("count", &pointer),
            pass("count", &bytes),
            pass("fill", &bytes),
            pass("other", &bytes),
            pass("count", &inner),
            pass("other", &pointer),
            result("count_all", CType::U32, "count_all()".into(), &opened),
            pass("count", &found),
            format!("{}->f_0", found.text),
            result(
                "fill",
                CType::pointer_to(CType::U32),
                "fill()".into(),
                &opened,
            ),
            callee("fill", 1, true, &opened),
            callee("find", 2, true, &opened),
        ]
        .join("; ");
        let bytes = CType::pointer_to(CType::Int {
            bytes: 1,
            signed: false,
        });
        let definitions = [
            (
                "fill",
                Prototype::new("void fill(uint8_t *a)", &CType::Void, [&bytes]),
            ),
            (
                "count",
                Prototype::new("void count(uint64_t a)", &CType::Void, [&CType::U64]),
            ),
            ("find", Prototype::new("uint8_t *find(void)", &bytes, [])),
            (
                "count_all",
                Prototype::new("uint64_t count_all(void)", &CType::U64, []),
            ),
        ];
        let prototypes = definitions
            .into_iter()
            .map(|(name, prototype)| (name.into(), prototype.into()))
            .collect();
        assert_eq!(
            length(&code),
            "fill(x); fill(a + b); fill(p); fill(find()); count(p); \
             count((uint8_t *)q); fill((uint8_t *)q); other((uint8_t *)q); count(find()); other(p); count_all(); \
             count(find()); find()->f_0; fill(); fill; find".len()
        );
        assert_eq!(
            opened
                .borrow_mut()
                .take()
                .closed(&code, &FxHashMap::default(), &prototypes),
            "fill((uint8_t *)(uintptr_t)x); fill((uint8_t *)(a + b)); fill((uint8_t *)p); \
             fill((uint8_t *)(uintptr_t)find()); count((uintptr_t)p); \
             count((uintptr_t)q); fill((uint8_t *)q); other((uint8_t *)q); \
             count((uintptr_t)find()); other(p); (uint32_t)count_all(); \
             count((uintptr_t)(uint32_t *)find()); ((uint32_t *)find())->f_0; fill(); fill; ((uint8_t *(*)())find)"
        );
    }

    #[test]
    fn a_result_of_another_kind_than_declared_is_read_through_a_pointer_to_the_callee() {
        let named = |name: &str| CType::Named(name.to_owned());
        let (double, float) = (named("double"), named("float"));
        let one_float = [float.clone()];
        let closed = |read: &CType, params: &[CType], ret: &CType| {
            let opened = RefCell::new(Opened::default());
            let name = callee("f", params.len(), true, &opened);
            let code = match read.is_pointer() || read.integer().is_some() {
                true => result("f", read.clone(), format!("{name}(x)"), &opened),
                false => format!("{name}(x)"),
            };
            let signature = Signature::new(read, params);
            let prototype = Prototype::new("f", ret, params);
            let parts = opened.borrow_mut().take();
            let closed = parts.closed(
                &code,
                &[("f", &signature)].into_iter().collect(),
                &[("f".into(), prototype.into())].into_iter().collect(),
            );
            closed.into_owned()
        };
        for (read, params, ret, text) in [
            (
                &CType::U32,
                &[CType::U64],
                &double,
                "((uint32_t (*)())f)(x)",
            ),
            (&double, &[CType::U64], &CType::U64, "((double (*)())f)(x)"),
            (&double, &[CType::U64], &float, "((double (*)())f)(x)"),
            (
                &CType::U64,
                &[CType::U64],
                &CType::Void,
                "((uint64_t (*)())f)(x)",
            ),
            (
                &CType::U32,
                &one_float,
                &double,
                "((uint32_t (*)(float))f)(x)",
            ),
            (&double, &one_float, &double, "f(x)"),
            (&CType::U64, &[CType::U64], &CType::U64, "f(x)"),
        ] {
            assert_eq!(closed(read, params, ret), text);
        }
    }
}
