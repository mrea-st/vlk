use std::collections::BTreeSet;
use vlk_arch::arch::RegisterIndex;

use vlk_ir::ir::{Call, Expr, FunctionIr, Stmt, StmtKind};
use vlk_loader::loader::Image;
use vlk_program::program::Program;

/// The most characters every compiler takes in one string literal (C11 5.2.4.1).
const LONGEST_LITERAL: u64 = 4095;

/// The fewest characters a constant needs to read as a string when nothing
/// says it points at one: shorter text is as likely any other data, unless it
/// follows such a string.
const SHORTEST_GUESSED: usize = 3;

#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct Reference {
    pub addr: u64,
    pub section: String,
    pub text: Option<String>,
    pub pointer: Option<u64>,
    pub guid: Option<vlk_prototypes::prototypes::LibraryGuid>,
}

impl Reference {
    #[must_use]
    pub fn describe(&self) -> String {
        if let Some(guid) = &self.guid {
            return format!(
                "0x{:x} {} ({})",
                self.addr,
                guid.names.join(" / "),
                guid.value
            );
        }
        match (&self.text, self.pointer) {
            (Some(text), Some(pointer)) => {
                format!("0x{:x} -> 0x{pointer:x} \"{}\"", self.addr, escape(text))
            }
            (Some(text), None) => format!("0x{:x} \"{}\"", self.addr, escape(text)),
            (None, _) => format!("0x{:x} {}", self.addr, self.section),
        }
    }
}

fn escape(text: &str) -> String {
    text.chars().flat_map(|c| c.escape_default()).collect()
}

/// The text from `addr` to its terminating zero byte, when every byte before
/// that zero is printable and there are at least `shortest` of them.
fn string_at(image: &Image, addr: u64, shortest: usize) -> Option<String> {
    if image.section_at(addr)?.executable {
        return None;
    }
    let text = image.c_string(addr, LONGEST_LITERAL)?;
    if text.len() < shortest && (text.is_empty() || !follows_string(image, addr)) {
        return None;
    }
    if !text.iter().all(is_text) {
        return None;
    }
    Some(String::from_utf8_lossy(text).into_owned())
}

fn is_text(byte: &u8) -> bool {
    (0x20..0x7f).contains(byte) || matches!(byte, b'\t' | b'\n' | b'\r')
}

/// Whether the end of a string lies right before `addr`, with no more zero bytes than align the
/// next, or `addr` is within a string, as where the linker gives its end to a shorter one.
fn follows_string(image: &Image, addr: u64) -> bool {
    (0..=4).any(|zeros| {
        let length = SHORTEST_GUESSED as u64 + zeros;
        let before = addr.checked_sub(length);
        let before = before.and_then(|start| image.read_vaddr(start, length));
        before.is_some_and(|bytes| {
            let (text, rest) = bytes.split_at(SHORTEST_GUESSED);
            text.iter().all(is_text) && rest.iter().all(|byte| *byte == 0)
        })
    })
}

#[must_use]
pub fn name_hints(strings: &[String]) -> Vec<String> {
    let mut hints = Vec::new();
    for text in strings {
        let slug: String = text
            .chars()
            .map(|c| {
                if c.is_ascii_alphanumeric() {
                    c.to_ascii_lowercase()
                } else {
                    '_'
                }
            })
            .collect();
        let slug = slug.trim_matches('_').to_owned();
        if slug.len() >= 3 && !hints.contains(&slug) {
            hints.push(slug);
        }
        if hints.len() >= 4 {
            break;
        }
    }
    hints
}

pub fn collect(ir: &FunctionIr, program: &Program) -> Vec<Reference> {
    let image = program.image();
    // The literals of code in C and the languages built on it end at their
    // zero byte, so a length passed with one counts only where that byte
    // follows; those of Go and Rust code have exactly the length passed.
    let literals = image.language_of(ir.addr).and_then(|language| {
        if language.terminated_strings() {
            Some(true)
        } else if language.sized_strings() {
            Some(false)
        } else {
            None
        }
    });
    let mut found = Found {
        ir,
        program,
        image,
        literals,
        assumed: literals == Some(false) && !image.shows_language(ir.addr),
        cfg: vlk_ir::ir::cfg::Cfg::of(ir),
        references: Vec::new(),
        settled: Vec::new(),
        places: Vec::new(),
        measured: Vec::new(),
    };
    found.constants();
    for (block, contents) in ir.code.blocks.iter().enumerate() {
        for (index, stmt) in contents.stmts.iter().enumerate() {
            match &stmt.kind {
                StmtKind::Call(call)
                    if let Call {
                        args: Some(args),
                        target,
                        through,
                        ..
                    } = &**call =>
                {
                    found.call((block, index), *target, through.as_ref(), args)
                }
                // A string among the values a function returns is a pointer and a
                // length too, as Go returns one.
                StmtKind::Ret {
                    value:
                        Expr::Apply {
                            op: vlk_ir::ir::Operation::Results,
                            args,
                        },
                    ..
                } => {
                    for pair in args.windows(2) {
                        found.sized((block, index), pair);
                    }
                }
                _ => {}
            }
        }
    }
    found.name_measured();
    found.references.sort_by_key(|reference| reference.addr);
    found.references
}

struct Found<'a> {
    ir: &'a FunctionIr,
    program: &'a Program,
    image: &'a Image,
    /// Whether a literal of the code's language ends at a zero byte, where the language
    /// is known.
    literals: Option<bool>,
    /// Whether that language is Rust or Go only as other code of the program is.
    assumed: bool,
    cfg: std::sync::Arc<vlk_ir::ir::cfg::Cfg>,
    references: Vec<Reference>,
    /// Strings not guessed: a prototype declares them C strings, or a call
    /// passes them with their length.
    settled: Vec<u64>,
    /// The address of each constant, once for each time the code names it.
    places: Vec<u64>,
    measured: Vec<Measured>,
}

/// A length passed with the string at `addr`.
struct Measured {
    addr: u64,
    length: u64,
    /// Whether it counts only where a zero byte follows.
    terminated: bool,
    /// Whether a register holds the address there.
    held: bool,
}

impl Found<'_> {
    /// A literal of Go or Rust has no zero byte after it: the bytes that
    /// follow are those of the next literal, so its text is known only from
    /// a length passed or stored with it, or a parameter a prototype
    /// declares a C string. Without that, the constant stays an address
    /// rather than run on.
    fn guessed(&self) -> bool {
        self.literals != Some(false)
    }

    /// The constants that are addresses, with the text there.
    fn constants(&mut self) {
        let image = self.image;
        let mut candidates = Vec::new();
        for stmt in self.ir.code.blocks.iter().flat_map(|block| &block.stmts) {
            for value in stmt.operands() {
                places(value, &mut candidates);
            }
        }
        candidates.sort_unstable();
        self.places.clone_from(&candidates);
        candidates.dedup();
        let guessed = self.guessed();
        for addr in candidates {
            let Some(section) = image.section_at(addr) else {
                continue;
            };
            let guid = vlk_prototypes::prototypes::guid_at(image, addr);
            let mut text = if guid.is_none() && guessed {
                string_at(image, addr, SHORTEST_GUESSED)
            } else {
                None
            };
            let mut pointer = None;
            if let Some((characters, constant)) = image.constant_string(addr) {
                text = Some(constant);
                pointer = Some(characters);
            } else if text.is_none() && guid.is_none() && !section.executable {
                let resolved = if guessed {
                    pointed_string(image, addr)
                } else {
                    string_header(image, addr)
                };
                if let Some((target, resolved)) = resolved {
                    text = Some(resolved);
                    pointer = Some(target);
                }
            }
            if text.is_none() && section.executable {
                continue;
            }
            self.references.push(Reference {
                addr,
                section: section.name.clone(),
                text,
                pointer,
                guid,
            });
        }
    }

    /// The strings a call takes. A small constant passed as a pointer or format points
    /// into read-only data too, as in a PIE whose data starts low.
    fn call(
        &mut self,
        at: (usize, usize),
        target: Option<u64>,
        through: Option<&Expr>,
        args: &[Expr],
    ) {
        let image = self.image;
        let guessed = self.guessed();
        let prototype = vlk_prototypes::prototypes::called_name(image, target, through)
            .and_then(|name| vlk_prototypes::prototypes::for_image(name, image));
        // A parameter the prototype declares a C string ends at its zero byte,
        // whatever argument follows it.
        let c_string = |position: usize| {
            prototype.is_some_and(|prototype| {
                prototype.params.get(position).is_some_and(|ty| {
                    matches!(ty.to_string().trim_end(), "const char *" | "char *")
                })
            })
        };
        let named = prototype
            .and_then(|prototype| prototype.format)
            .map_or(0, |format| 1u64 << format.min(63));
        let strings = (0..64)
            .filter(|position| c_string(*position))
            .fold(0, |mask, position| mask | 1u64 << position);
        let pointers = named
            | strings
            | target.map_or(0, |target| {
                u64::from(crate::analysis::summary::parameter_kinds(self.program, target).pointers)
            });
        let first_arguments = args.iter().enumerate().take(64);
        for (position, arg) in first_arguments {
            let Some(addr) = arg.place() else {
                continue;
            };
            if pointers & 1 << position == 0 {
                continue;
            }
            if self
                .references
                .iter()
                .any(|known| known.addr == addr && known.text.is_some())
            {
                if c_string(position) {
                    self.settled.push(addr);
                }
                continue;
            }
            let Some(section) = image.section_at(addr) else {
                continue;
            };
            if section.executable || !section.read_only {
                continue;
            }
            if vlk_prototypes::prototypes::guid_at(image, addr).is_some() {
                continue;
            }
            // A parameter declared a C string holds one whatever its length.
            let shortest = if c_string(position) {
                0
            } else if guessed {
                SHORTEST_GUESSED
            } else {
                continue;
            };
            if let Some(text) = string_at(image, addr, shortest) {
                if c_string(position) {
                    self.settled.push(addr);
                }
                self.references.retain(|known| known.addr != addr);
                self.references.push(Reference {
                    addr,
                    section: section.name.clone(),
                    text: Some(text),
                    pointer: None,
                    guid: None,
                });
            }
        }
        for (position, pair) in args.windows(2).enumerate() {
            if c_string(position) {
                continue;
            }
            self.sized(at, pair);
        }
    }

    /// A pointer and a length, as Go and Rust pass a string, name that many characters
    /// with no terminating zero. Where the language is not known, the number may be anything
    /// else: the text up to its zero byte has the bytes a callee reads either way, and only
    /// one that no zero byte follows is as long as the number tells.
    fn sized(&mut self, (block, index): (usize, usize), pair: &[Expr]) {
        for (addr, length) in constant_pairs(
            self.ir,
            &self.cfg.predecessors,
            block,
            index,
            &pair[0],
            &pair[1],
        ) {
            let whole = if self.assumed {
                self.past(addr, length)
            } else {
                None
            };
            let terminated = whole.is_some()
                || (self.literals).unwrap_or_else(|| self.image.c_string(addr, u64::MAX).is_some());
            let length = whole.unwrap_or(length);
            self.measured.push(Measured {
                addr,
                length,
                terminated,
                held: matches!(pair[0], Expr::Reg { .. }),
            });
        }
    }

    /// How long the text at `addr` is that goes on past `length` as one of C does. C may be
    /// linked into a program of Rust or Go, whose texts have no zero byte around them, and
    /// whose code or data names the next one where a text ends. A text printed too long still
    /// has the bytes that such code reads.
    fn past(&self, addr: u64, length: u64) -> Option<u64> {
        let before = self.image.read_vaddr(addr.checked_sub(1)?, 1)?;
        let text = string_at(self.image, addr, 0)?;
        let named = |place: u64| {
            let addressed = &self.program.facts().addressed;
            self.places.contains(&place)
                || self.image.relocated.pointed.contains(&place)
                || addressed
                    .get_or_init(|| crate::analysis::jump_table::referenced_addresses(self.image))
                    .contains(&place)
        };
        // Rust passes a text that needs no formatting with twice its length and one.
        let half = (length % 2 == 1 && length > 1).then_some(length / 2);
        let ends = || {
            let mut lengths = half.into_iter().chain([length]);
            lengths.any(|length| addr.checked_add(length).is_some_and(named))
        };
        (*before == [0] && text.len() as u64 > length && !ends()).then_some(text.len() as u64)
    }

    /// Names each string passed with a length. The output has one text for an address, so
    /// the longest length decides, and only where every use of the address has one.
    fn name_measured(&mut self) {
        let mut without = rustc_hash::FxHashMap::<u64, usize>::default();
        for place in &self.places {
            *without.entry(*place).or_default() += 1;
        }
        // Several paths bring the one address a register holds.
        let mut held = rustc_hash::FxHashSet::default();
        for measured in &self.measured {
            if (!measured.held || held.insert(measured.addr))
                && let Some(uses) = without.get_mut(&measured.addr)
            {
                *uses = uses.saturating_sub(1);
            }
        }
        self.measured
            .sort_by_key(|measured| std::cmp::Reverse(measured.length));
        for measured in &self.measured {
            note_sized_string(
                &mut self.references,
                &mut self.settled,
                self.image,
                measured,
                without.get(&measured.addr).is_some_and(|uses| *uses > 0),
            );
        }
    }
}

/// The address and text of a string the word at `addr` points to, up to
/// its zero byte.
fn pointed_string(image: &Image, addr: u64) -> Option<(u64, String)> {
    let word = u64::from(vlk_arch::arch::pointer_bytes(image.isa));
    let bytes = image.read_vaddr(addr, word)?;
    let target = image.value(bytes);
    if target == 0 || image.section_at(target).is_none() {
        return None;
    }
    Some((target, string_at(image, target, SHORTEST_GUESSED)?))
}

/// The address and text of the string whose pointer and length are the two
/// words at `addr`, as Go and Rust lay out a string they keep in data.
fn string_header(image: &Image, addr: u64) -> Option<(u64, String)> {
    let word = u64::from(vlk_arch::arch::pointer_bytes(image.isa));
    let target = image.value(image.read_vaddr(addr, word)?);
    let length = image.value(image.read_vaddr(addr.checked_add(word)?, word)?);
    let (_, text) = sized_string(image, target, length, false)?;
    (text.len() >= SHORTEST_GUESSED).then_some((target, text))
}

/// The constants the references name as the addresses of objects the
/// output shows: strings, pointers to them, and library identifiers.
#[must_use]
pub fn addresses(references: &[Reference]) -> std::collections::BTreeSet<u64> {
    references
        .iter()
        .filter(|reference| reference.text.is_some() || reference.guid.is_some())
        .map(|reference| reference.addr)
        .collect()
}

/// The constants of `ir` that are whole values and the addresses of functions, which
/// the output names.
pub fn functions(ir: &FunctionIr, image: &Image) -> BTreeSet<u64> {
    fn whole(value: &Expr, out: &mut Vec<u64>) {
        match value {
            Expr::Const(..) => out.extend(value.place()),
            Expr::Select(select) => {
                whole(&select.then, out);
                whole(&select.els, out);
            }
            _ => {}
        }
    }
    let mut values = Vec::new();
    for value in ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .flat_map(Stmt::operands)
    {
        whole(value, &mut values);
    }
    let named = |value: &u64| image.functions.contains_key(&image.code_address(*value));
    values.into_iter().filter(named).collect()
}

/// Names the bytes that `measured` says as a string passed with its length.
/// The length decides the text over one only guessed up to a zero byte, unless
/// that text is used `whole` elsewhere. A length that counts only where a zero
/// byte follows names the same text that byte ends.
fn note_sized_string(
    references: &mut Vec<Reference>,
    settled: &mut Vec<u64>,
    image: &Image,
    measured: &Measured,
    whole: bool,
) {
    let &Measured {
        addr,
        length,
        terminated,
        ..
    } = measured;
    let known = references.iter().position(|known| known.addr == addr);
    if known.is_some_and(|known| {
        let known = &references[known];
        known.guid.is_some()
            || known.pointer.is_some()
            || (known.text.is_some() && (terminated || whole || settled.contains(&addr)))
    }) {
        return;
    }
    let Some((section, text)) = sized_string(image, addr, length, terminated) else {
        return;
    };
    if !terminated {
        settled.push(addr);
    }
    match known {
        Some(known) => references[known].text = Some(text),
        None => references.push(Reference {
            addr,
            section,
            text: Some(text),
            pointer: None,
            guid: vlk_prototypes::prototypes::guid_at(image, addr),
        }),
    }
}

/// The constant pointers and lengths two adjacent arguments of the call at
/// `index` in `block` take together: the constants themselves, the two arms
/// of selections on one condition, or the constants both registers last
/// receive on one path to the call.
fn constant_pairs(
    ir: &FunctionIr,
    predecessors: &vlk_ir::ir::cfg::Lists<usize>,
    block: usize,
    index: usize,
    pointer: &Expr,
    length: &Expr,
) -> Vec<(u64, u64)> {
    match (pointer, length) {
        (Expr::Const(..), Expr::Const(length, _)) => pointer
            .place()
            .map(|pointer| (pointer, *length))
            .into_iter()
            .collect(),
        (Expr::Select(pointer), Expr::Select(length)) if pointer.chooses_as(length) => {
            [(&pointer.then, &length.then), (&pointer.els, &length.els)]
                .into_iter()
                .filter_map(|pair| match pair {
                    (pointer, Expr::Const(length, _)) => Some((pointer.place()?, *length)),
                    _ => None,
                })
                .collect()
        }
        (Expr::Reg { index: pointer, .. }, Expr::Reg { index: length, .. }) => {
            reaching_pairs(ir, predecessors, (block, index), [*pointer, *length])
        }
        _ => Vec::new(),
    }
}

/// Follows each path back from the statement at `at` until both `registers`
/// have been written, and collects the constants a path writes to both.
fn reaching_pairs(
    ir: &FunctionIr,
    predecessors: &vlk_ir::ir::cfg::Lists<usize>,
    at: (usize, usize),
    registers: [RegisterIndex; 2],
) -> Vec<(u64, u64)> {
    let read: [fn(&Expr) -> Option<u64>; 2] = [Expr::place, |length| match length {
        Expr::Const(length, _) => Some(*length),
        _ => None,
    }];
    let mut pairs = Vec::new();
    let mut visited = rustc_hash::FxHashSet::default();
    // Where each path is and what it has seen of the registers so far.
    let mut paths: Vec<(_, [Option<Option<u64>>; 2])> = vec![(at, [None, None])];
    while let Some(((block, end), found)) = paths.pop() {
        let before = &ir.code.blocks[block].stmts[..end];
        let found = [0, 1].map(|slot| {
            found[slot]
                .or_else(|| last_write(before, registers[slot]).map(|value| read[slot](value?)))
        });
        match found {
            [Some(Some(pointer)), Some(Some(length))] => pairs.push((pointer, length)),
            [Some(None), _] | [_, Some(None)] => {}
            _ => {
                for &predecessor in &predecessors[block] {
                    if visited.insert((predecessor, found)) {
                        let end = ir.code.blocks[predecessor].stmts.len();
                        paths.push(((predecessor, end), found));
                    }
                }
            }
        }
    }
    pairs.sort_unstable();
    pairs.dedup();
    pairs
}

/// What the last write to `register` among `stmts` leaves in it: `None`
/// without a write, `Some(None)` when that write is no assignment.
fn last_write(stmts: &[Stmt], register: RegisterIndex) -> Option<Option<&Expr>> {
    stmts.iter().rev().find_map(|stmt| match &stmt.kind {
        StmtKind::Assign { dest, value, .. } if dest.index == register => Some(Some(value)),
        StmtKind::Call(_)
            if stmt.call_clobbers().contains(register)
                || stmt
                    .call_outputs()
                    .iter()
                    .any(|output| output.register == register || output.dest.index == register) =>
        {
            Some(None)
        }
        StmtKind::Machine { .. } | StmtKind::Unsupported { .. } => Some(None),
        _ => None,
    })
}

/// The `length` characters at `addr`, followed by a zero byte when
/// `terminated` asks for one.
fn sized_string(
    image: &Image,
    addr: u64,
    length: u64,
    terminated: bool,
) -> Option<(String, String)> {
    if !(1..=LONGEST_LITERAL).contains(&length) {
        return None;
    }
    // Only read-only data holds string literals; a size passed with a count
    // could fall anywhere else.
    let section = image.section_at(addr)?;
    if section.executable || !section.read_only {
        return None;
    }
    let bytes = image.read_vaddr(addr, length + u64::from(terminated))?;
    if terminated && bytes.last() != Some(&0) {
        return None;
    }
    if !bytes[..length as usize]
        .iter()
        .all(|b| (0x20..0x7f).contains(b) || matches!(b, b'\t' | b'\n'))
    {
        return None;
    }
    Some((
        section.name.clone(),
        String::from_utf8_lossy(&bytes[..length as usize]).into_owned(),
    ))
}

fn places(expr: &Expr, out: &mut Vec<u64>) {
    out.extend(expr.place());
    for child in vlk_ir::ir::visit::children(expr) {
        places(child, out);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use vlk_base::target::{Format, Isa};
    use vlk_ir::ir::Origin;
    use vlk_loader::loader::{Function, NameSource, Section};
    use vlk_types::types::Convention;

    #[test]
    fn a_pointer_to_a_string_is_as_wide_as_the_target_has_them() {
        for (isa, word) in [(Isa::I386, 4), (Isa::X86_64, 8)] {
            // Two pointers to the text after them.
            let mut bytes = Vec::new();
            for _ in 0..2 {
                bytes.extend_from_slice(&(0x1000u64 + 2 * word).to_le_bytes()[..word as usize]);
            }
            bytes.extend_from_slice(b"some text\0");
            let mut image = Image::from_code(isa, 0x1000, bytes);
            image.sections[0].executable = false;
            image.sections[0].read_only = true;
            let text = Some((0x1000 + 2 * word, "some text".to_owned()));
            assert_eq!(pointed_string(&image, 0x1000), text, "{isa:?}");
        }
    }

    #[test]
    fn a_string_is_named_as_long_as_a_literal_may_be() {
        for (length, named) in [(96, true), (4095, true), (4096, false)] {
            let mut bytes = vec![b'a'; length as usize];
            bytes.push(0);
            let mut image = Image::from_code(Isa::X86_64, 0x1000, bytes);
            image.sections[0].executable = false;
            image.sections[0].read_only = true;
            let text = string_at(&image, 0x1000, SHORTEST_GUESSED);
            assert_eq!(text.map(|text| text.len() as u64), named.then_some(length));
            let sized = sized_string(&image, 0x1000, length, true);
            assert_eq!(sized.is_some(), named, "{length}");
        }
    }

    const UNKNOWN_IMPORT: u64 = 0x1000;
    const SETLOCALE: u64 = 0x1010;
    const INTERNAL: u64 = 0x1020;
    const RODATA: &[u8] = b"%s: failed to unlock %s\n\0C\0\0\x02\0\0\0ab\0";
    /// Where "unlock %s\n" starts inside the first string.
    const TAIL: u64 = 14;
    const ONE_CHARACTER: u64 = 25;
    const EMPTY: u64 = 27;
    const AFTER_A_NUMBER: u64 = 32;

    fn program(data: u64) -> Program {
        program_with(data, &[])
    }

    /// The program of `program`, with `more` in the file after its data.
    fn program_with(data: u64, more: &[u8]) -> Program {
        let mut bytes = vec![0xc3; 0x30];
        bytes.extend_from_slice(RODATA);
        bytes.extend_from_slice(more);
        let mut image = Image::from_code(Isa::X86_64, 0x1000, bytes);
        image.format = Format::Elf;
        image.sections[0].size = 0x30;
        image.sections[0].file_size = 0x30;
        image.sections.push(Section {
            name: ".rodata".to_owned(),
            vaddr: data,
            size: RODATA.len() as u64,
            file_offset: Some(0x30),
            file_size: RODATA.len() as u64,
            executable: false,
            loaded: true,
            read_only: true,
        });
        for (addr, name, sources) in [
            (
                UNKNOWN_IMPORT,
                "unknown_text_function",
                vec![NameSource::Plt],
            ),
            (SETLOCALE, "setlocale", vec![NameSource::Plt]),
            (INTERNAL, "internal", vec![NameSource::Symtab]),
        ] {
            image.functions.insert(
                addr,
                Function {
                    addr,
                    size: Some(16),
                    size_estimated: false,
                    name: Some(name.to_owned()),
                    aliases: Vec::new(),
                    sources,
                    library: None,
                },
            );
        }
        Program::new(image)
    }

    fn call(target: u64, args: Vec<Expr>) -> Stmt {
        Stmt::from(Call {
            outputs: vlk_ir::ir::fallback_call_outputs(
                Convention::SysV,
                vlk_base::target::Isa::X86_64,
                None,
            ),
            ..Call::to(target, Convention::SysV).with_args(args)
        })
    }

    fn texts(program: &Program, stmts: Vec<Stmt>) -> Vec<(u64, Option<String>)> {
        let ir = FunctionIr::single_block(Isa::X86_64, stmts);
        collect(&ir, program)
            .into_iter()
            .map(|reference| (reference.addr, reference.text))
            .collect()
    }

    #[test]
    fn a_length_chosen_with_its_pointer_names_that_many_bytes() {
        let data = 0x20000;
        let program = in_language(data, vlk_loader::loader::language::Language::Rust);
        let assign = |register: RegisterIndex, value: Expr| {
            Stmt::assign(vlk_ir::ir::RegRef::new(register, 8), value)
        };
        let mut ir = FunctionIr::single_block(Isa::X86_64, Vec::new());
        *ir.code.blocks = vec![
            vlk_ir::ir::Block {
                start: 0,
                stmts: vec![Stmt::brif(
                    vlk_ir::ir::Cond::Eq,
                    Expr::reg(0, 64),
                    Expr::number(0),
                    0x20,
                )],
            },
            vlk_ir::ir::Block {
                start: 0x10,
                stmts: vec![
                    assign(17, Expr::address(data)),
                    assign(18, Expr::number(5)),
                    Stmt::branch(0x30),
                ],
            },
            vlk_ir::ir::Block {
                start: 0x20,
                stmts: vec![
                    assign(17, Expr::address(data + TAIL)),
                    assign(18, Expr::number(3)),
                ],
            },
            vlk_ir::ir::Block {
                start: 0x30,
                stmts: vec![
                    call(INTERNAL, vec![Expr::reg(17, 64), Expr::reg(18, 64)]),
                    Stmt::ret(Expr::number(0)),
                ],
            },
        ];
        let expected = [
            (data, Some("%s: f".to_owned())),
            (data + TAIL, Some("unl".to_owned())),
        ];
        let found: Vec<_> = collect(&ir, &program)
            .into_iter()
            .map(|reference| (reference.addr, reference.text))
            .collect();
        assert_eq!(found, expected);
        let select = |then: Expr, els: Expr| {
            Expr::choice(
                vlk_ir::ir::Cond::Eq,
                Expr::reg(0, 64),
                Expr::number(0),
                then,
                els,
            )
        };
        let found = texts(
            &program,
            vec![call(
                INTERNAL,
                vec![
                    select(Expr::address(data), Expr::address(data + TAIL)),
                    select(Expr::number(5), Expr::number(3)),
                ],
            )],
        );
        assert_eq!(found, expected);
    }

    #[test]
    fn a_length_is_found_however_long_the_way_to_the_call_is() {
        let data = 0x20000;
        let set = |register, value| Stmt::assign(vlk_ir::ir::RegRef::new(register, 64), value);
        let mut bodies = vec![Vec::new(); 200_000];
        bodies[0] = vec![set(17, Expr::address(data)), set(18, Expr::number(5))];
        bodies.push(vec![
            call(INTERNAL, vec![Expr::reg(17, 64), Expr::reg(18, 64)]),
            Stmt::ret(Expr::number(0)),
        ]);
        let ir = crate::testing::function(Isa::X86_64, bodies);
        let program = in_language(data, vlk_loader::loader::language::Language::Rust);
        let found = collect(&ir, &program);
        assert_eq!(found[0].text.as_deref(), Some("%s: f"));
    }

    fn in_language(data: u64, language: vlk_loader::loader::language::Language) -> Program {
        let mut program = program(data);
        program.image_mut().set_language(language);
        program
    }

    fn assign(value: u64) -> Stmt {
        Stmt::assign(vlk_ir::ir::RegRef::new(0, 64), Expr::address(value))
    }

    /// The read-only text from `RODATA` at each address.
    fn at(data: u64, texts: &[(u64, Option<&str>)]) -> Vec<(u64, Option<String>)> {
        texts
            .iter()
            .map(|(offset, text)| (data + offset, text.map(str::to_owned)))
            .collect()
    }

    #[test]
    fn the_text_a_reference_names_follows_its_language_and_its_uses() {
        use vlk_loader::loader::language::Language;
        const FULL: Option<&str> = Some("%s: failed to unlock %s\n");
        const UNLOCK: Option<&str> = Some("unlock %s\n");
        const FIVE: Option<&str> = Some("%s: f");
        type Row = (
            &'static str,
            &'static [Option<Language>],
            fn(u64) -> Vec<Stmt>,
            &'static [(u64, Option<&'static str>)],
        );
        let (c, rust_go) = (
            &[Some(Language::C), Some(Language::Cpp)],
            &[Some(Language::Rust), Some(Language::Go)],
        );
        let rows: &[Row] = &[
            (
                "a string and its tail end at their shared zero byte",
                &[None],
                |d| {
                    vec![
                        call(
                            UNKNOWN_IMPORT,
                            vec![Expr::number(0), Expr::address(d), Expr::number(5)],
                        ),
                        call(
                            UNKNOWN_IMPORT,
                            vec![Expr::address(d + TAIL), Expr::number(6)],
                        ),
                    ]
                },
                &[(0, FULL), (TAIL, UNLOCK)],
            ),
            (
                "a number after text passed to an unknown import is no length",
                &[None],
                |d| {
                    vec![
                        call(
                            UNKNOWN_IMPORT,
                            vec![Expr::number(0), Expr::address(d), Expr::number(5)],
                        ),
                        call(
                            UNKNOWN_IMPORT,
                            vec![Expr::address(d + TAIL), Expr::number(10)],
                        ),
                    ]
                },
                &[(0, FULL), (TAIL, UNLOCK)],
            ),
            (
                "a number after text passed to a function is no length",
                &[None],
                |d| vec![call(INTERNAL, vec![Expr::address(d), Expr::number(5)])],
                &[(0, FULL)],
            ),
            (
                "a number after text passed through a pointer is no length",
                &[None],
                |d| {
                    let args = vec![Expr::address(d), Expr::number(5)];
                    let through = Expr::reg(0, 64);
                    vec![Stmt::from(
                        Call::through(through, Convention::SysV).with_args(args),
                    )]
                },
                &[(0, FULL)],
            ),
            (
                "a number returned after text is no length",
                &[None],
                |d| vec![returned(d, 5)],
                &[(0, FULL)],
            ),
            (
                "a string also used without a length ends at its zero byte",
                &[None],
                |d| {
                    vec![
                        call(INTERNAL, vec![Expr::address(d), Expr::number(5)]),
                        call(INTERNAL, vec![Expr::address(d)]),
                    ]
                },
                &[(0, FULL)],
            ),
            (
                "the longest of the lengths passed with a string counts",
                rust_go,
                |d| {
                    vec![
                        call(INTERNAL, vec![Expr::address(d), Expr::number(2)]),
                        call(INTERNAL, vec![Expr::address(d), Expr::number(5)]),
                    ]
                },
                &[(0, FIVE)],
            ),
            (
                "a prototype's C string keeps its zero byte whatever a later call passes",
                &[None],
                |d| {
                    vec![
                        call(SETLOCALE, vec![Expr::number(6), Expr::address(d + TAIL)]),
                        call(INTERNAL, vec![Expr::address(d + TAIL), Expr::number(6)]),
                    ]
                },
                &[(TAIL, UNLOCK)],
            ),
            (
                "C reads a literal a function takes to its zero byte",
                c,
                |d| vec![call(INTERNAL, vec![Expr::address(d), Expr::number(5)])],
                &[(0, FULL)],
            ),
            (
                "C reads a literal an import takes to its zero byte",
                c,
                |d| {
                    vec![call(
                        UNKNOWN_IMPORT,
                        vec![Expr::address(d), Expr::number(5)],
                    )]
                },
                &[(0, FULL)],
            ),
            (
                "C reads a literal and its tail a function takes to their zero byte",
                c,
                |d| {
                    vec![
                        call(INTERNAL, vec![Expr::address(d), Expr::number(5)]),
                        call(INTERNAL, vec![Expr::address(d + TAIL), Expr::number(10)]),
                    ]
                },
                &[(0, FULL), (TAIL, UNLOCK)],
            ),
            (
                "C reads a literal and its tail an import takes to their zero byte",
                c,
                |d| {
                    vec![
                        call(UNKNOWN_IMPORT, vec![Expr::address(d), Expr::number(5)]),
                        call(
                            UNKNOWN_IMPORT,
                            vec![Expr::address(d + TAIL), Expr::number(10)],
                        ),
                    ]
                },
                &[(0, FULL), (TAIL, UNLOCK)],
            ),
            (
                "Rust and Go read a literal a function takes to its length",
                rust_go,
                |d| vec![call(INTERNAL, vec![Expr::address(d), Expr::number(5)])],
                &[(0, FIVE)],
            ),
            (
                "Rust and Go read a literal an import takes to its length",
                rust_go,
                |d| {
                    vec![call(
                        UNKNOWN_IMPORT,
                        vec![Expr::address(d), Expr::number(5)],
                    )]
                },
                &[(0, FIVE)],
            ),
            (
                "a language of unknown strings reads them to their zero byte",
                &[Some(Language::Other)],
                |d| {
                    vec![
                        call(UNKNOWN_IMPORT, vec![Expr::address(d), Expr::number(5)]),
                        call(INTERNAL, vec![Expr::address(d + TAIL), Expr::number(3)]),
                    ]
                },
                &[(0, FULL), (TAIL, UNLOCK)],
            ),
            (
                "Go returns a string with its length",
                &[Some(Language::Go)],
                |d| vec![returned(d, 5)],
                &[(0, FIVE)],
            ),
            (
                "C returns a string that ends at its zero byte",
                &[Some(Language::C)],
                |d| vec![returned(d, 5)],
                &[(0, FULL)],
            ),
            (
                "a declared C string may be short or empty",
                &[None],
                |d| {
                    vec![
                        call(
                            SETLOCALE,
                            vec![Expr::number(6), Expr::address(d + ONE_CHARACTER)],
                        ),
                        call(SETLOCALE, vec![Expr::number(6), Expr::address(d + EMPTY)]),
                    ]
                },
                &[(ONE_CHARACTER, Some("C")), (EMPTY, Some(""))],
            ),
            (
                "an undeclared short run of text is as likely other data",
                &[None],
                |d| {
                    vec![call(
                        UNKNOWN_IMPORT,
                        vec![Expr::address(d + AFTER_A_NUMBER)],
                    )]
                },
                &[(AFTER_A_NUMBER, None)],
            ),
            (
                "a short run of text after a string, or at the end of one, is a string",
                &[None],
                |d| {
                    let places = [d + ONE_CHARACTER, d + ONE_CHARACTER - 2, d + EMPTY];
                    let args = places.map(Expr::address).to_vec();
                    vec![call(UNKNOWN_IMPORT, args)]
                },
                &[
                    (ONE_CHARACTER - 2, Some("\n")),
                    (ONE_CHARACTER, Some("C")),
                    (EMPTY, None),
                ],
            ),
            (
                "C ends a constant address at its zero byte",
                &[Some(Language::C)],
                |d| vec![assign(d)],
                &[(0, FULL)],
            ),
            // The bytes after a literal of Rust or Go are the next one's.
            (
                "Rust and Go keep a constant without a length an address",
                rust_go,
                |d| vec![assign(d)],
                &[(0, None)],
            ),
            (
                "Rust and Go keep a pointer a function takes alone an address",
                rust_go,
                |d| vec![call(INTERNAL, vec![Expr::address(d + TAIL)])],
                &[(TAIL, None)],
            ),
            (
                "Rust and Go end a literal at a length or a declared C string",
                rust_go,
                |d| {
                    vec![
                        assign(d),
                        call(INTERNAL, vec![Expr::address(d), Expr::number(5)]),
                        call(
                            SETLOCALE,
                            vec![Expr::number(6), Expr::address(d + ONE_CHARACTER)],
                        ),
                    ]
                },
                &[(0, FIVE), (ONE_CHARACTER, Some("C"))],
            ),
        ];
        for (name, languages, stmts, expected) in rows {
            for language in *languages {
                for data in [0x2000, 0x20000] {
                    let program = match language {
                        Some(language) => in_language(data, *language),
                        None => program(data),
                    };
                    assert_eq!(
                        texts(&program, stmts(data)),
                        at(data, expected),
                        "{name}: {language:?} {data:#x}"
                    );
                }
            }
        }
    }

    /// A program of Go or Rust that nothing shows to be one may keep a text that no zero byte
    /// follows.
    #[test]
    fn a_text_that_no_zero_byte_follows_is_as_long_as_the_number_after_it() {
        use vlk_loader::loader::language::Language;
        let data = 0x20000;
        for (language, expected) in [
            (None, Some("%s: f")),
            (Some(Language::Other), Some("%s: f")),
            (Some(Language::Go), Some("%s: f")),
            (Some(Language::C), None),
        ] {
            for callee in [INTERNAL, UNKNOWN_IMPORT] {
                let mut program = match language {
                    Some(language) => in_language(data, language),
                    None => program(data),
                };
                let section = program.image_mut().sections.last_mut().unwrap();
                (section.size, section.file_size) = (TAIL + 10, TAIL + 10);
                let passed = call(callee, vec![Expr::address(data), Expr::number(5)]);
                assert_eq!(
                    texts(&program, vec![passed]),
                    [(data, expected.map(str::to_owned))],
                    "{language:?} {callee:#x}"
                );
            }
        }
    }

    fn returned(data: u64, length: u64) -> Stmt {
        Stmt::ret(Expr::Apply {
            op: vlk_ir::ir::Operation::Results,
            args: Box::new([Expr::address(data), Expr::number(length)]),
        })
    }

    /// A program whose data holds, at the returned address, a pointer to
    /// the read-only text and the length `length`.
    fn with_header(
        data: u64,
        length: u64,
        language: vlk_loader::loader::language::Language,
    ) -> (Program, u64) {
        let header = 0x30000;
        let mut words = data.to_le_bytes().to_vec();
        words.extend_from_slice(&length.to_le_bytes());
        let mut program = program_with(data, &words);
        program.image_mut().sections.push(Section {
            name: ".data.rel.ro".to_owned(),
            vaddr: header,
            size: 16,
            file_offset: Some(0x30 + RODATA.len() as u64),
            file_size: 16,
            executable: false,
            loaded: true,
            read_only: true,
        });
        program.image_mut().set_language(language);
        (program, header)
    }

    #[test]
    fn a_string_kept_in_data_has_the_length_beside_its_pointer() {
        use vlk_loader::loader::language::Language;
        let data = 0x20000;
        for language in [Language::Rust, Language::Go] {
            let (program, header) = with_header(data, 5, language);
            let found: Vec<_> = collect(
                &FunctionIr::single_block(Isa::X86_64, vec![assign(header)]),
                &program,
            )
            .into_iter()
            .map(|reference| (reference.addr, reference.pointer, reference.text))
            .collect();
            assert_eq!(
                found,
                [(header, Some(data), Some("%s: f".to_owned()))],
                "{language:?}"
            );
            // A word beside the pointer too large for a string's length
            // says nothing of its end.
            let (program, header) = with_header(data, 0x10000, language);
            assert_eq!(
                texts(&program, vec![assign(header)]),
                [(header, None)],
                "{language:?}"
            );
        }
        // C code reads the string the word points to up to its zero byte.
        let (program, header) = with_header(data, 5, Language::C);
        assert_eq!(
            texts(&program, vec![assign(header)]),
            [(header, Some("%s: failed to unlock %s\n".to_owned()))]
        );
    }

    #[test]
    fn a_constant_names_a_string_unless_it_is_a_number() {
        let data = 0x20000;
        let first = "%s: failed to unlock %s\n".to_owned();
        for (origin, expected) in [
            (Origin::Address, vec![(data, Some(first.clone()))]),
            (Origin::Unknown, vec![(data, Some(first))]),
            (Origin::Number, Vec::new()),
        ] {
            let passed = call(0x20, vec![Expr::literal(data, origin)]);
            assert_eq!(texts(&program(data), vec![passed]), expected, "{origin:?}");
        }
    }
}
