//! A printed function in parts, and the program such functions are joined into.

use std::borrow::Cow;
use std::collections::BTreeSet;
use std::ops::Range;
use std::sync::Arc;

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;
use vlk_prototypes::prototypes::headers::Platform;
use vlk_types::types::CType;

use super::calls::{Part, Parts};
use super::globals::{Shared, Uses};
use super::written::{Write, Written};
use super::{EntryRead, Global, InlineFunction, Rendered, SegmentBaseRead};

mod definition;
mod printed;

pub(super) use definition::{Definition, Definitions, Signature, held, returned_alike};
pub use printed::Printed;

const START: &str = "/* vlk prelude */\n";
const END: &str = "/* end vlk prelude */\n";

/// A printed function with what its code needs declared. The data it names is declared
/// only once [`close`] knows the functions of the program that name it too.
#[derive(Clone, Debug)]
pub struct Unit {
    pub(super) platform: Platform,
    pub(super) definitions: Definitions,
    pub(super) globals: Uses,
    /// The data it names, once their declarations are settled, and whether those define each.
    data: Vec<(Global, bool)>,
    /// Its name and how it is declared to the functions that call it.
    pub(super) prototype: Option<(Arc<str>, Arc<Prototype>)>,
    pub(super) open: Parts,
    pub(super) before: String,
    pub(super) code: String,
    pub(super) after: String,
    /// How many jumps to a label the body has.
    pub(super) jumps: usize,
    /// The instruction each line of the body is read from, where they are printed.
    pub(super) origins: Option<Vec<Option<u64>>>,
    /// Its variables by their names, where the instructions are printed too.
    pub(super) variables: Vec<(String, Variable)>,
    /// The variables its writes are of, where the instructions are printed too.
    pub(super) written: Written,
    /// The writes a project annotates that stand for no variable of it.
    pub unprinted: Vec<Write>,
    /// Two names a project gives one variable.
    pub conflict: Option<(String, String)>,
    pub entry_reads: Vec<EntryRead>,
    pub segment_bases: Vec<SegmentBaseRead>,
    /// Memory and string effects replaced by standard function calls.
    pub inline_functions: Vec<InlineFunction>,
    /// The calls, by address, whose comments are in `code`.
    pub(super) commented: Vec<u64>,
}

/// What a variable of the printed code holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Variable {
    Register(RegisterIndex),
    /// The parameter at an offset on the stack.
    Argument(i64),
    /// The local at an offset in the frame.
    Local(i64),
}

/// How each function is declared, by its name.
pub(super) type Prototypes = FxHashMap<Arc<str>, Arc<Prototype>>;

/// The declaration of a function as its definition has it.
#[derive(Clone, Debug)]
pub(super) struct Prototype {
    definition: Arc<Definition>,
    pub(super) params: Vec<CType>,
    /// How many arguments it takes, where it takes no more than it names.
    pub(super) takes: Option<usize>,
    pub(super) ret: CType,
}

impl Prototype {
    pub(super) fn new<'a>(
        signature: &str,
        ret: &CType,
        params: impl IntoIterator<Item = &'a CType>,
    ) -> Self {
        let params: Vec<CType> = params.into_iter().cloned().collect();
        Self {
            definition: Definition::helper(format!("{signature};"))
                .holding([ret])
                .taking(&params)
                .into(),
            takes: Some(params.len()),
            params,
            ret: ret.clone(),
        }
    }
}

/// What the printed function `code` is without what it needs declared.
#[cfg(test)]
pub(crate) fn body(code: &str) -> &str {
    code.split_once(END).map_or(code, |(_, body)| body)
}

impl serde::Serialize for Unit {
    /// As the code it is printed as.
    fn serialize<S: serde::Serializer>(
        &self,
        serializer: S,
    ) -> std::result::Result<S::Ok, S::Error> {
        serializer.serialize_str(&self.code())
    }
}

impl Unit {
    pub(super) fn new(mut definitions: Definitions, code: String, platform: Platform) -> Self {
        let whole = format!("{}{code}", definitions.texts());
        let support = super::support::definitions(&whole, &definitions, platform);
        definitions.extend(support);
        Self {
            platform,
            definitions,
            globals: Uses::default(),
            data: Vec::new(),
            prototype: None,
            open: Parts::default(),
            before: String::new(),
            code,
            after: String::new(),
            jumps: 0,
            origins: None,
            variables: Vec::new(),
            written: Written::default(),
            unprinted: Vec::new(),
            conflict: None,
            entry_reads: Vec::new(),
            segment_bases: Vec::new(),
            inline_functions: Vec::new(),
            commented: Vec::new(),
        }
    }

    /// Notes what declares the function `name`, which `heading` opens and which takes more
    /// than `params` where it is `variadic`.
    pub(super) fn declared_by<'a>(
        &mut self,
        name: String,
        heading: &str,
        ret: &CType,
        params: impl IntoIterator<Item = &'a CType>,
        variadic: bool,
    ) {
        let signature = heading.trim_end().trim_end_matches(" {");
        let mut prototype = Prototype::new(signature, ret, params);
        prototype.takes = prototype.takes.filter(|_| !variadic);
        self.prototype = Some((name.into(), prototype.into()));
    }

    /// Puts `comments` before the function.
    pub fn comment(&mut self, comments: &str) {
        self.before.insert_str(0, comments);
    }

    /// Adds the declarations of the project the function is printed for.
    pub fn declare(&mut self, declarations: &str) {
        self.definitions.add(Definition::project(declarations));
    }

    /// Whether what the function needs defines `struct tag` or `union tag`.
    #[must_use]
    pub fn defines(&self, tag: &str) -> bool {
        self.definitions.defines(tag)
    }

    /// Keeps what `common` has as well only once in memory, and no room for more comments.
    pub fn share(&mut self, common: &mut Common) {
        self.before.shrink_to_fit();
        self.definitions.share(&mut common.definitions);
        self.open.share(&mut common.parts);
    }

    pub(super) fn cost(&self) -> super::cost::Cost {
        let code = self.code();
        super::cost::Cost {
            casts: super::cost::casts(&code),
            lines: code.lines().count(),
            jumps: self.jumps,
        }
    }

    /// The functions it calls or takes the address of, and whether a known prototype
    /// declares each that the program does not define.
    pub fn called(&self) -> impl Iterator<Item = (&str, bool)> {
        self.definitions.called()
    }

    /// The function as it compiles on its own.
    #[must_use]
    pub fn code(&self) -> String {
        join([self])
    }

    /// What it is printed as when it compiles on its own, without the comments before and
    /// after it and the addresses of its lines.
    pub(super) fn alone(&self) -> Alone {
        let program = Program::of(&[self], codes(&[self]));
        let settled = self.data.iter().map(|(global, _)| global);
        let own = program.globals.data.iter().map(|datum| &datum.global);
        Alone {
            code: program.globals.written(&self.globals, &program.closed[0]),
            declarations: program.declarations(),
            data: settled
                .chain(own)
                .map(|global| (global.name.clone(), global.address))
                .collect(),
        }
    }

    #[must_use]
    pub fn rendered(mut self) -> Rendered {
        close(&mut [&mut self], &[]);
        let code = self.code();
        let left = self.data.into_iter().filter(|(_, defined)| !defined);
        Rendered {
            code,
            globals: left.map(|(global, _)| global).collect(),
            entry_reads: self.entry_reads,
            segment_bases: self.segment_bases,
            inline_functions: self.inline_functions,
        }
    }
}

pub(super) struct Alone {
    pub(super) declarations: String,
    pub(super) code: String,
    /// The address of each datum declared, by its name.
    pub(super) data: FxHashMap<String, u64>,
}

/// The declarations and the open parts of calls that several units have.
#[derive(Default)]
pub struct Common {
    definitions: Definitions,
    parts: FxHashSet<Arc<Part>>,
}

/// Functions that make up a program.
pub struct Joined {
    /// What they need declared, each thing once.
    pub declarations: String,
    /// The code of each.
    pub functions: Vec<String>,
}

/// The program `units` make up, each thing they need declared once before them.
#[must_use]
pub fn join<'u>(units: impl IntoIterator<Item = &'u Unit>) -> String {
    let units: Vec<&Unit> = units.into_iter().collect();
    let program = Program::of(&units, codes(&units));
    let mut text = program.prelude();
    for (unit, code) in units.iter().zip(&program.closed) {
        text.push_str(&written(&program.globals, unit, code));
    }
    text
}

/// The parts of the program `units` make up.
#[must_use]
pub fn joined<'u>(units: impl IntoIterator<Item = &'u Unit>) -> Joined {
    let units: Vec<&Unit> = units.into_iter().collect();
    let program = Program::of(&units, codes(&units));
    let functions = units.iter().zip(&program.closed);
    Joined {
        declarations: program.prelude(),
        functions: functions
            .map(|(unit, code)| written(&program.globals, unit, code))
            .collect(),
    }
}

/// The program `units` make up, piece by piece. A unit goes once its function is given, so that
/// a large program is never whole in memory.
pub fn pieces(mut units: Vec<Unit>) -> impl Iterator<Item = String> {
    let codes = owned_codes(&mut units);
    let program = Program::of(&units.iter().collect::<Vec<_>>(), codes);
    let declarations = program.prelude();
    let Program {
        closed, globals, ..
    } = program;
    let closed: Vec<String> = closed.into_iter().map(Cow::into_owned).collect();
    let functions = units
        .into_iter()
        .zip(closed)
        .map(move |(unit, code)| written(&globals, &unit, &code));
    std::iter::once(declarations).chain(functions)
}

/// Settles what `units` leave open as functions of a program that `others` belong to too, so
/// that each is printed alike alone and with any others.
pub fn close(units: &mut [&mut Unit], others: &[&Unit]) {
    let mut codes = owned_codes(units.iter_mut().map(|unit| &mut **unit));
    codes.extend(others.iter().map(|unit| Cow::Borrowed(unit.code.as_str())));
    let own = units.iter().map(|unit| &**unit);
    let all: Vec<&Unit> = own.chain(others.iter().copied()).collect();
    let Program {
        prototypes,
        definitions,
        closed,
        globals,
        ..
    } = Program::of(&all, codes);
    let records = definitions.records();
    for (unit, code) in units.iter_mut().zip(closed) {
        unit.code = globals.written(&unit.globals, &code);
        for datum in globals.named(&unit.globals, &code) {
            let datum = &globals.data[datum];
            unit.definitions.insert(Arc::clone(&datum.declaration));
            unit.data.push((datum.global.clone(), datum.defined));
        }
        unit.definitions.declare_as(&prototypes);
        unit.definitions.complete(&records);
        unit.globals = Uses::default();
        unit.open = Parts::default();
    }
}

/// What of a program tells how the data that some of its functions name are printed.
pub struct Shown {
    /// Where the data lie, as far as those known show of each: who else names them matters.
    pub data: Vec<Range<u64>>,
    /// The functions given an address in them, whose definitions tell what it points to.
    pub callees: BTreeSet<Arc<str>>,
}

/// What tells how the data of `units` are printed, as far as they and `others` show.
#[must_use]
pub fn shown(units: &[&mut Unit], others: &[&Unit]) -> Shown {
    let own = units.iter().map(|unit| &**unit);
    let all: Vec<&Unit> = own.chain(others.iter().copied()).collect();
    let Program {
        closed, globals, ..
    } = Program::of(&all, codes(&all));
    let named = |at: usize| globals.named(&all[at].globals, &closed[at]);
    let own: BTreeSet<usize> = (0..units.len()).flat_map(named).collect();
    let data = own
        .into_iter()
        .filter_map(|datum| globals.data[datum].extent.clone());
    let data: Vec<Range<u64>> = data.collect();
    let callees = others.iter().flat_map(|unit| {
        let places = unit.globals.places(&data);
        unit.open.given(&unit.code, places)
    });
    Shown {
        callees: callees.collect(),
        data,
    }
}

fn codes<'u>(units: &[&'u Unit]) -> Vec<Cow<'u, str>> {
    units.iter().map(|unit| unit.code.as_str().into()).collect()
}

fn owned_codes<'u>(units: impl IntoIterator<Item = &'u mut Unit>) -> Vec<Cow<'static, str>> {
    units
        .into_iter()
        .map(|unit| Cow::Owned(std::mem::take(&mut unit.code)))
        .collect()
}

/// What the functions of a program need declared, and their code with its open parts closed.
struct Program<'u> {
    prototypes: Prototypes,
    definitions: Definitions,
    closed: Vec<Cow<'u, str>>,
    globals: Shared,
    platform: Platform,
}

impl<'u> Program<'u> {
    /// The program of `units`, each with its code in `codes`, which goes once it is closed.
    fn of(units: &[&Unit], codes: Vec<Cow<'u, str>>) -> Self {
        let mut prototypes: Prototypes = units
            .iter()
            .filter_map(|unit| unit.prototype.clone())
            .collect();
        let mut definitions = Definitions::default();
        for unit in units {
            definitions.join(&unit.definitions);
        }
        prototypes.extend(definitions.reconciled(&prototypes));
        let closed: Vec<Cow<'_, str>> = units
            .iter()
            .zip(codes)
            .map(|(unit, code)| {
                if unit.open.is_empty() {
                    return code;
                }
                let signatures = unit.definitions.signatures();
                let closed = match unit.open.closed(&code, &signatures, &prototypes) {
                    Cow::Owned(closed) => Some(closed),
                    Cow::Borrowed(_) => None,
                };
                closed.map_or(code, Cow::Owned)
            })
            .collect();
        let globals = Shared::of(
            units
                .iter()
                .zip(&closed)
                .map(|(unit, code)| (&unit.globals, code.as_ref())),
        );
        Self {
            prototypes,
            definitions,
            closed,
            globals,
            platform: units
                .first()
                .map_or_else(Platform::default, |unit| unit.platform),
        }
    }

    fn declarations(&self) -> String {
        let mut definitions = self.definitions.clone();
        for datum in &self.globals.data {
            definitions.insert(Arc::clone(&datum.declaration));
        }
        definitions.declare_as(&self.prototypes);
        let texts = definitions.texts();
        let vectors =
            CType::VECTOR_SIZES.map(|bytes| (CType::vector(bytes), Definition::vector(bytes)));
        let types = [
            (CType::quad(), Definition::quad()),
            (CType::pair_of_doubles(), Definition::pair_of_doubles()),
        ];
        for (ty, definition) in types.into_iter().chain(vectors) {
            let ty = ty.to_string();
            let mut codes = self.closed.iter().map(Cow::as_ref).chain([texts.as_str()]);
            if codes.any(|code| super::function::code_mentions(code, &ty)) {
                definitions.add(definition);
            }
        }
        definitions.print(self.platform)
    }

    fn prelude(&self) -> String {
        let declarations = self.declarations();
        if declarations.is_empty() {
            return declarations;
        }
        format!("{START}{declarations}{END}")
    }
}

/// The function `unit`, whose code is `closed`, with the data it names as `globals` declares
/// them.
fn written(globals: &Shared, unit: &Unit, closed: &str) -> String {
    let written = globals.written(&unit.globals, closed);
    let written = match &unit.origins {
        Some(origins) => super::lines::with_addresses(&written, origins),
        None => written,
    };
    format!("{}{written}{}", unit.before, unit.after)
}
