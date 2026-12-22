use std::collections::BTreeSet;

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_ir::ir::{Expr, FunctionIr, Stmt};
use vlk_loader::loader::Image;
use vlk_program::program::Program;

const MAX_STRING: u64 = 96;

/// The fewest characters a constant needs to read as a string when nothing
/// says it points at one: shorter text is as likely any other data.
const SHORTEST_GUESSED: usize = 3;

const SMALL_CONSTANT: u64 = 0x10000;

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
    let section = image.section_at(addr)?;
    if section.executable || !section.read_only {
        return None;
    }
    let available = (section.vaddr + section.size)
        .saturating_sub(addr)
        .min(MAX_STRING);
    let bytes = image.read_vaddr(addr, available)?;
    let end = bytes.iter().position(|b| *b == 0)?;
    if end < shortest {
        return None;
    }
    let text = &bytes[..end];
    if !text
        .iter()
        .all(|b| (0x20..0x7f).contains(b) || matches!(b, b'\t' | b'\n' | b'\r'))
    {
        return None;
    }
    Some(String::from_utf8_lossy(text).into_owned())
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
    let image = &program.image;
    let relocated = relocated_constants(ir, program);
    let address = |value: u64| value > SMALL_CONSTANT || relocated.contains(&value);
    let mut candidates = Vec::new();
    for block in &ir.blocks {
        for stmt in &block.stmts {
            match stmt {
                Stmt::Assign { value, .. } => expr_constants(value, &address, &mut candidates),
                Stmt::Store { addr, value, .. } => {
                    expr_constants(addr, &address, &mut candidates);
                    expr_constants(value, &address, &mut candidates);
                }
                Stmt::Brif { lhs, rhs, .. } => {
                    expr_constants(lhs, &address, &mut candidates);
                    expr_constants(rhs, &address, &mut candidates);
                }
                Stmt::Ret { value, .. } => expr_constants(value, &address, &mut candidates),
                Stmt::BrIndirect { target, .. } => {
                    expr_constants(target, &address, &mut candidates)
                }
                Stmt::Switch { index, .. } => expr_constants(index, &address, &mut candidates),
                Stmt::Call { .. } => {
                    for value in stmt.operands() {
                        expr_constants(value, &address, &mut candidates);
                    }
                }
                _ => {}
            }
        }
    }

    candidates.sort_unstable();
    candidates.dedup();

    let mut references = Vec::new();
    // Strings not guessed: a prototype declares them C strings, or a call
    // passes them with their length.
    let mut settled = Vec::new();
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
    // A literal of Go or Rust has no zero byte after it: the bytes that
    // follow are those of the next literal, so its text is known only from
    // a length passed or stored with it, or a parameter a prototype
    // declares a C string. Without that, the constant stays an address
    // rather than run on.
    let guessed = literals != Some(false);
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
        if text.is_none() && guid.is_none() && !section.executable {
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
        references.push(Reference {
            addr,
            section: section.name.clone(),
            text,
            pointer,
            guid,
        });
    }
    // A pointer and a length, as Go and Rust pass a string, name that many characters
    // with no terminating zero. A small constant passed as a pointer or format points
    // into read-only data too, as in a PIE whose data starts low.
    let predecessors = vlk_ir::ir::cfg::Cfg::of(ir).predecessors;
    let calls = ir
        .blocks
        .iter()
        .enumerate()
        .flat_map(|(block, statements)| {
            statements
                .stmts
                .iter()
                .enumerate()
                .map(move |(index, stmt)| (block, index, stmt))
        });
    for (block, index, stmt) in calls {
        let Stmt::Call {
            args: Some(args),
            target,
            through,
            ..
        } = stmt
        else {
            continue;
        };
        let prototype = target
            .and_then(|target| image.functions.get(&target))
            .and_then(|function| function.name.as_deref())
            .or_else(|| match through {
                Some(through) => vlk_prototypes::prototypes::import_name(image, through),
                None => None,
            })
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
                u64::from(crate::analysis::summary::parameter_kinds(program, target).pointers)
            });
        let first_arguments = args.iter().enumerate().take(64);
        for (position, arg) in first_arguments {
            let Expr::Const(addr) = arg else {
                continue;
            };
            if pointers & 1 << position == 0 {
                continue;
            }
            if references
                .iter()
                .any(|known| known.addr == *addr && known.text.is_some())
            {
                if c_string(position) {
                    settled.push(*addr);
                }
                continue;
            }
            let Some(section) = image.section_at(*addr) else {
                continue;
            };
            let read_only = string_section(&section.name);
            if !read_only {
                continue;
            }
            if vlk_prototypes::prototypes::guid_at(image, *addr).is_some() {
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
            if let Some(text) = string_at(image, *addr, shortest) {
                if c_string(position) {
                    settled.push(*addr);
                }
                references.retain(|known| known.addr != *addr);
                references.push(Reference {
                    addr: *addr,
                    section: section.name.clone(),
                    text: Some(text),
                    pointer: None,
                    guid: None,
                });
            }
        }
        // Without the language of the code, the callee decides: a library
        // function no prototype describes takes text as C does, up to its
        // zero byte, so a number passed after the text is its length only
        // where that zero byte follows. Any other callee given a pointer and
        // a length reads that many bytes, whatever follows them.
        let terminated = literals.unwrap_or_else(|| {
            prototype.is_none()
                && (through.as_ref().is_some_and(|through| {
                    vlk_prototypes::prototypes::import_name(image, through).is_some()
                }) || target
                    .and_then(|target| image.functions.get(&target))
                    .is_some_and(|function| {
                        function
                            .sources
                            .contains(&vlk_loader::loader::NameSource::Plt)
                    }))
        });
        for (position, pair) in args.windows(2).enumerate() {
            if c_string(position) {
                continue;
            }
            for (addr, length) in
                constant_pairs(ir, &predecessors, block, index, &pair[0], &pair[1])
            {
                note_sized_string(
                    &mut references,
                    &mut settled,
                    image,
                    addr,
                    length,
                    terminated,
                );
            }
        }
    }
    // A string among the values a function returns is a pointer and a
    // length too, as Go returns one.
    let returns = ir
        .blocks
        .iter()
        .enumerate()
        .flat_map(|(block, statements)| {
            statements
                .stmts
                .iter()
                .enumerate()
                .map(move |(index, stmt)| (block, index, stmt))
        });
    for (block, index, stmt) in returns {
        let Stmt::Ret {
            value:
                Expr::Apply {
                    op: vlk_ir::ir::Operation::Results,
                    args,
                },
            ..
        } = stmt
        else {
            continue;
        };
        for pair in args.windows(2) {
            for (addr, length) in
                constant_pairs(ir, &predecessors, block, index, &pair[0], &pair[1])
            {
                note_sized_string(
                    &mut references,
                    &mut settled,
                    image,
                    addr,
                    length,
                    literals == Some(true),
                );
            }
        }
    }
    references.sort_by_key(|reference| reference.addr);
    references
}

/// The small constants of `ir` that are addresses, as relocations put them into the code
/// of an object. One that an instruction without a relocation holds as well stays a number.
fn relocated_constants(ir: &FunctionIr, program: &Program) -> FxHashSet<u64> {
    let image = &program.image;
    let mut constants = FxHashSet::default();
    if image.relocated_addresses.is_empty() && image.relocated_distances.is_empty() {
        return constants;
    }
    let size = image
        .functions
        .get(&ir.addr)
        .and_then(|function| function.size)
        .unwrap_or(super::UNKNOWN_SIZE);
    let fields = || {
        image
            .relocated_addresses
            .range(ir.addr..ir.addr.saturating_add(size))
    };
    constants.extend(
        fields()
            .map(|(_, address)| *address)
            .filter(|address| *address <= SMALL_CONSTANT),
    );
    let distances = image
        .relocated_distances
        .range(ir.addr..ir.addr.saturating_add(size))
        .next();
    if constants.is_empty() && distances.is_none() {
        return constants;
    }
    let Ok(blocks) = crate::lift::lift(program, ir.addr, size, &FxHashSet::default()) else {
        return FxHashSet::default();
    };
    let stmts = || blocks.iter().flat_map(|block| &block.stmts);
    let instructions: BTreeSet<u64> = stmts().filter_map(Stmt::origin).collect();
    // The instruction a field is in is the last that starts by it.
    let mut relocated: FxHashSet<u64> = fields()
        .filter_map(|(field, _)| instructions.range(..=*field).next_back().copied())
        .collect();
    // An ARM instruction holds the word it loads from beside the code. Where the word is a
    // distance, the instruction that adds the program counter to it forms the address.
    if image.isa == vlk_base::target::Isa::Arm32 {
        let mut distances = Vec::new();
        for stmt in stmts() {
            let Some(at) = stmt.origin() else { continue };
            let Some(word) = crate::lift::arm32_literal_address(image, at) else {
                continue;
            };
            if image.relocated_addresses.contains_key(&word) {
                relocated.insert(at);
            } else if image.relocated_distances.contains(&word)
                && let Stmt::Assign { dest, .. } = stmt
                && let Some(distance) = image.read_vaddr(word, 4)
            {
                distances.push((dest.index, image.value(distance)));
            }
        }
        for stmt in stmts() {
            let Some(at) = stmt.origin() else { continue };
            let thumb = image.arm_mode(at) == vlk_loader::loader::ArmMode::Thumb;
            let counter = at + if thumb { 4 } else { 8 };
            let mut read = Vec::new();
            for value in stmt.operands() {
                expr_constants(value, &|value| value == counter, &mut read);
            }
            if read.is_empty() {
                continue;
            }
            constants.extend(
                distances
                    .iter()
                    .filter(|(register, _)| {
                        vlk_ir::ir::visit::statement_reads_register(stmt, *register)
                    })
                    .map(|(_, distance)| u64::from(counter.wrapping_add(*distance) as u32))
                    .filter(|address| *address <= SMALL_CONSTANT),
            );
        }
    }
    let mut numbers = Vec::new();
    for stmt in stmts() {
        if stmt.origin().is_none_or(|at| !relocated.contains(&at)) {
            for value in stmt.operands() {
                expr_constants(value, &|value| constants.contains(&value), &mut numbers);
            }
        }
    }
    for number in numbers {
        constants.remove(&number);
    }
    constants
}

/// The constants of `ir` that are numbers though a function is at that address, or a
/// page an `AArch64` instruction could address: the instructions of the object hold or
/// compute them, where no relocation puts an address.
pub fn numbers(ir: &FunctionIr, program: &Program) -> Option<BTreeSet<u64>> {
    let image = &program.image;
    if !image.relocatable {
        return None;
    }
    let pages = image.isa == vlk_base::target::Isa::AArch64;
    let place = |value: u64| {
        value != 0
            && (image.functions.contains_key(&image.code_address(value))
                || pages && value.is_multiple_of(0x1000))
    };
    let mut candidates = Vec::new();
    for value in ir
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .flat_map(Stmt::operands)
    {
        expr_constants(value, &place, &mut candidates);
    }
    if candidates.is_empty() {
        return Some(BTreeSet::new());
    }
    let size = image
        .functions
        .get(&ir.addr)
        .and_then(|function| function.size)
        .unwrap_or(super::UNKNOWN_SIZE);
    let Ok(blocks) = crate::lift::lift(program, ir.addr, size, &FxHashSet::default()) else {
        return Some(BTreeSet::new());
    };
    let instructions: BTreeSet<u64> = blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter_map(Stmt::origin)
        .collect();
    let mut numbers = Vec::new();
    for block in &blocks {
        let mut known = FxHashMap::default();
        let mut origins: Vec<u64> = block.stmts.iter().filter_map(Stmt::origin).collect();
        origins.dedup();
        for at in origins {
            let end = instructions
                .range(at + 1..)
                .next()
                .copied()
                .unwrap_or(ir.addr.saturating_add(size))
                .min(at + LONGEST_INSTRUCTION)
                .max(at);
            follow_numbers(program, at, end, &mut known, &candidates, &mut numbers);
        }
    }
    Some(numbers.into_iter().collect())
}

const LONGEST_INSTRUCTION: u64 = 16;

/// Notes in `found` those of `candidates` the instruction from `at` to `end` holds or
/// computes as numbers, and in `known` the numbers it leaves in registers. It is lifted
/// alone at another address, where the addresses it forms from its own are others.
fn follow_numbers(
    program: &Program,
    at: u64,
    end: u64,
    known: &mut FxHashMap<u16, u64>,
    candidates: &[u64],
    found: &mut Vec<u64>,
) {
    let image = &program.image;
    let arm = image.isa == vlk_base::target::Isa::Arm32;
    // ARM code is decoded by the mode its address is in, and says where it reads the
    // program counter.
    let moved = if arm { at } else { at + (1 << 24) };
    let counters = if arm { [at + 4, at + 8] } else { [0, 0] };
    let Some(Ok(blocks)) = image
        .read_vaddr(at, end - at)
        .map(|bytes| crate::lift::lift_written_for_execution(program, moved, bytes))
    else {
        known.clear();
        return;
    };
    // It loads a constant from a word beside the code too.
    let literal = arm
        .then(|| crate::lift::arm32_literal_address(image, at))
        .flatten();
    let word = literal
        .filter(|word| !image.relocated_fields.contains(word))
        .and_then(|word| image.read_vaddr(word, 4))
        .map(|bytes| image.value(bytes));
    // A MIPS branch is lifted with the instruction in its delay slot, which holds the
    // number.
    let mips = matches!(
        image.isa,
        vlk_base::target::Isa::Mips32 | vlk_base::target::Isa::Mips64
    );
    let held = if mips && end - at == 8 { at + 4 } else { at };
    // A field may hold another operand of the instruction than the number.
    let fields: Vec<Option<u64>> = image
        .relocated_fields
        .range(held..end)
        .map(|field| image.relocated_addresses.get(field).copied())
        .collect();
    let number = |value: &u64| {
        candidates.contains(value)
            && fields.iter().all(|field| {
                field.is_some_and(|address| {
                    image.code_address(address) != image.code_address(*value)
                })
            })
    };
    for stmt in blocks.iter().flat_map(|block| &block.stmts) {
        let mut constants = Vec::new();
        for value in stmt.operands() {
            expr_constants(value, &|_| true, &mut constants);
        }
        let relative = counters.iter().any(|counter| constants.contains(counter));
        let computed = match stmt {
            Stmt::Assign { value, .. } if literal.is_none() && fields.is_empty() && !relative => {
                vlk_ir::ir::semantics::evaluate(value, &|register| known.get(&register).copied())
            }
            Stmt::Assign { .. } => word,
            _ => None,
        };
        if literal.is_none() && !relative {
            found.extend(constants.into_iter().filter(number));
        }
        found.extend(computed.filter(number));
        vlk_ir::ir::visit::for_each_write(stmt, |register| {
            known.remove(&register);
        });
        if let (Stmt::Assign { dest, .. }, Some(value)) = (stmt, computed) {
            known.insert(dest.index, value);
        }
    }
}

/// The address and text of a string the word at `addr` points to, up to
/// its zero byte.
fn pointed_string(image: &Image, addr: u64) -> Option<(u64, String)> {
    // A big-endian pointer shorter than eight bytes is not the low part of
    // the eight bytes at its address.
    let bytes = image.read_vaddr(
        addr,
        if image.byte_order() == Some(object::Endianness::Big) {
            u64::from(vlk_arch::arch::pointer_bytes(image.isa))
        } else {
            8
        },
    )?;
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
            Expr::Const(value) => out.push(*value),
            Expr::Select { then, els, .. } => {
                whole(then, out);
                whole(els, out);
            }
            _ => {}
        }
    }
    let mut values = Vec::new();
    for value in ir
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .flat_map(Stmt::operands)
    {
        whole(value, &mut values);
    }
    let named = |value: &u64| {
        let address = image.code_address(*value);
        // A small odd number is seldom a Thumb function of a linked file.
        let small = address != *value && ir.numbers.is_none() && *value <= 0x1000;
        *value != 0
            && !small
            && image.functions.contains_key(&address)
            && ir
                .numbers
                .as_ref()
                .is_none_or(|numbers| !numbers.contains(value))
    };
    values.into_iter().filter(named).collect()
}

/// Names the `length` bytes at `addr` as a string passed with its length.
/// The length decides the text over one only guessed up to a zero byte;
/// with `terminated`, the length counts only where a zero byte follows, and
/// then names the same text that byte ends.
fn note_sized_string(
    references: &mut Vec<Reference>,
    settled: &mut Vec<u64>,
    image: &Image,
    addr: u64,
    length: u64,
    terminated: bool,
) {
    let known = references.iter().position(|known| known.addr == addr);
    if known.is_some_and(|known| {
        let known = &references[known];
        known.guid.is_some()
            || known.pointer.is_some()
            || (known.text.is_some() && (terminated || settled.contains(&addr)))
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
    predecessors: &[Vec<usize>],
    block: usize,
    index: usize,
    pointer: &Expr,
    length: &Expr,
) -> Vec<(u64, u64)> {
    match (pointer, length) {
        (Expr::Const(pointer), Expr::Const(length)) => vec![(*pointer, *length)],
        (
            Expr::Select {
                cond,
                lhs,
                rhs,
                then,
                els,
            },
            Expr::Select {
                cond: length_cond,
                lhs: length_lhs,
                rhs: length_rhs,
                then: length_then,
                els: length_els,
            },
        ) if (cond, lhs, rhs) == (length_cond, length_lhs, length_rhs) => [
            (then.as_ref(), length_then.as_ref()),
            (els.as_ref(), length_els.as_ref()),
        ]
        .into_iter()
        .filter_map(|pair| match pair {
            (Expr::Const(pointer), Expr::Const(length)) => Some((*pointer, *length)),
            _ => None,
        })
        .collect(),
        (Expr::Reg { index: pointer, .. }, Expr::Reg { index: length, .. }) => {
            let mut pairs = Vec::new();
            let mut visited = rustc_hash::FxHashSet::default();
            reaching_pairs(
                ir,
                predecessors,
                (block, index),
                [*pointer, *length],
                [None, None],
                &mut visited,
                &mut pairs,
            );
            pairs.sort_unstable();
            pairs.dedup();
            pairs
        }
        _ => Vec::new(),
    }
}

/// Follows each path back from the statement at `end` until both
/// `registers` have been written, and collects the constants a path writes
/// to both. `found` holds what the path has seen so far.
fn reaching_pairs(
    ir: &FunctionIr,
    predecessors: &[Vec<usize>],
    (block, end): (usize, usize),
    registers: [u16; 2],
    found: [Option<Option<u64>>; 2],
    visited: &mut rustc_hash::FxHashSet<(usize, [Option<Option<u64>>; 2])>,
    pairs: &mut Vec<(u64, u64)>,
) {
    let before = &ir.blocks[block].stmts[..end];
    let found = [0, 1].map(|slot| found[slot].or_else(|| last_constant(before, registers[slot])));
    match found {
        [Some(Some(pointer)), Some(Some(length))] => pairs.push((pointer, length)),
        [Some(None), _] | [_, Some(None)] => {}
        _ => {
            for &predecessor in &predecessors[block] {
                if !visited.insert((predecessor, found)) {
                    continue;
                }
                let end = ir.blocks[predecessor].stmts.len();
                reaching_pairs(
                    ir,
                    predecessors,
                    (predecessor, end),
                    registers,
                    found,
                    visited,
                    pairs,
                );
            }
        }
    }
}

/// What the last write to `register` among `stmts` leaves in it: `None`
/// without a write, `Some(None)` when that write is not a constant.
fn last_constant(stmts: &[Stmt], register: u16) -> Option<Option<u64>> {
    stmts.iter().rev().find_map(|stmt| match stmt {
        Stmt::Assign { dest, value, .. } if dest.index == register => Some(match value {
            Expr::Const(value) => Some(*value),
            _ => None,
        }),
        Stmt::Call { .. }
            if stmt.call_clobbers().contains(&register)
                || stmt
                    .call_outputs()
                    .iter()
                    .any(|output| output.register == register || output.dest.index == register) =>
        {
            Some(None)
        }
        Stmt::Machine { .. } | Stmt::Unsupported { .. } => Some(None),
        _ => None,
    })
}

fn string_section(name: &str) -> bool {
    ["rodata", "rdata", "cstring", "__const"]
        .iter()
        .any(|kind| name.contains(kind))
}

/// The `length` characters at `addr`, followed by a zero byte when
/// `terminated` asks for one.
fn sized_string(
    image: &Image,
    addr: u64,
    length: u64,
    terminated: bool,
) -> Option<(String, String)> {
    if !(1..=256).contains(&length) {
        return None;
    }
    // Only read-only data holds string literals; a size passed with a count
    // could fall anywhere else.
    let Some(section) = image.section_at(addr) else {
        return None;
    };
    let read_only = string_section(&section.name);
    if section.executable || !read_only {
        return None;
    }
    let Some(bytes) = image.read_vaddr(addr, length + u64::from(terminated)) else {
        return None;
    };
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

fn expr_constants(expr: &Expr, address: &impl Fn(u64) -> bool, out: &mut Vec<u64>) {
    match expr {
        Expr::Reg { .. } => {}
        Expr::Const(value) if address(*value) => out.push(*value),
        Expr::Const(_) => {}
        Expr::Bin { lhs, rhs, .. } => {
            expr_constants(lhs, address, out);
            expr_constants(rhs, address, out);
        }
        Expr::Load { addr, .. } => expr_constants(addr, address, out),
        Expr::SignExtend { value, .. } => expr_constants(value, address, out),
        Expr::Select {
            lhs,
            rhs,
            then,
            els,
            ..
        } => {
            expr_constants(lhs, address, out);
            expr_constants(rhs, address, out);
            expr_constants(then, address, out);
            expr_constants(els, address, out);
        }
        Expr::Apply { args, .. } => {
            for arg in args {
                expr_constants(arg, address, out);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use vlk_base::target::{Format, Isa};
    use vlk_loader::loader::{Function, NameSource, Section};
    use vlk_types::types::{CallKind, Convention};

    const UNKNOWN_IMPORT: u64 = 0x1000;
    const SETLOCALE: u64 = 0x1010;
    const INTERNAL: u64 = 0x1020;
    const RODATA: &[u8] = b"%s: failed to unlock %s\n\0C\0\0";
    /// Where "unlock %s\n" starts inside the first string.
    const TAIL: u64 = 14;
    const ONE_CHARACTER: u64 = 25;
    const EMPTY: u64 = 27;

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
        Stmt::Call {
            kind: CallKind::Invoke,
            target: Some(target),
            through: None,
            convention: Convention::SysV,
            args: Some(args),
            floats_named: false,
            outputs: vlk_ir::ir::fallback_call_outputs(
                Convention::SysV,
                vlk_base::target::Isa::X86_64,
                None,
            ),
            clobbers: None,
            via: None,
            pushed_args: 0,
            stack_depth: 0,
            argument_bytes: None,
            at: None,
        }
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
        let program = program(data);
        let assign = |register: u16, value: u64| Stmt::Assign {
            at: None,
            dest: vlk_ir::ir::RegRef {
                index: register,
                width: 8,
            },
            value: Expr::Const(value),
        };
        let mut ir = FunctionIr::single_block(Isa::X86_64, Vec::new());
        ir.blocks = vec![
            vlk_ir::ir::Block {
                start: 0,
                stmts: vec![Stmt::Brif {
                    at: None,
                    cond: vlk_ir::ir::Cond::Eq,
                    lhs: Expr::reg(0, 64),
                    rhs: Expr::Const(0),
                    target: 0x20,
                }],
            },
            vlk_ir::ir::Block {
                start: 0x10,
                stmts: vec![
                    assign(17, data),
                    assign(18, 5),
                    Stmt::Br {
                        at: None,
                        target: Some(0x30),
                    },
                ],
            },
            vlk_ir::ir::Block {
                start: 0x20,
                stmts: vec![assign(17, data + TAIL), assign(18, 3)],
            },
            vlk_ir::ir::Block {
                start: 0x30,
                stmts: vec![
                    call(INTERNAL, vec![Expr::reg(17, 64), Expr::reg(18, 64)]),
                    Stmt::Ret {
                        at: None,
                        value: Expr::Const(0),
                    },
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
        let select = |then: u64, els: u64| Expr::Select {
            cond: vlk_ir::ir::Cond::Eq,
            lhs: Box::new(Expr::reg(0, 64)),
            rhs: Box::new(Expr::Const(0)),
            then: Box::new(Expr::Const(then)),
            els: Box::new(Expr::Const(els)),
        };
        let found = texts(
            &program,
            vec![call(
                INTERNAL,
                vec![select(data, data + TAIL), select(5, 3)],
            )],
        );
        assert_eq!(found, expected);
    }

    fn in_language(data: u64, language: vlk_loader::loader::language::Language) -> Program {
        let program = program(data);
        program
            .image
            .languages
            .set(vlk_loader::loader::language::Languages::uniform(language))
            .unwrap();
        program
    }

    fn assign(value: u64) -> Stmt {
        Stmt::Assign {
            dest: vlk_ir::ir::RegRef {
                index: 0,
                width: 64,
            },
            value: Expr::Const(value),
            at: None,
        }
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
            &'static [u64],
            fn(u64) -> Vec<Stmt>,
            &'static [(u64, Option<&'static str>)],
        );
        let (c, rust_go) = (
            &[Some(Language::C), Some(Language::Cpp)],
            &[Some(Language::Rust), Some(Language::Go)],
        );
        // Below 0x10000 an address is not guessed at without other evidence.
        let (low, high, both) = (&[0x2000], &[0x20000], &[0x2000, 0x20000]);
        let rows: &[Row] = &[
            (
                "a string and its tail end at their shared zero byte",
                &[None],
                high,
                |d| {
                    vec![
                        call(
                            UNKNOWN_IMPORT,
                            vec![Expr::Const(0), Expr::Const(d), Expr::Const(5)],
                        ),
                        call(UNKNOWN_IMPORT, vec![Expr::Const(d + TAIL), Expr::Const(6)]),
                    ]
                },
                &[(0, FULL), (TAIL, UNLOCK)],
            ),
            (
                "a number after text passed to an unknown import is no length",
                &[None],
                low,
                |d| {
                    vec![
                        call(
                            UNKNOWN_IMPORT,
                            vec![Expr::Const(0), Expr::Const(d), Expr::Const(5)],
                        ),
                        call(UNKNOWN_IMPORT, vec![Expr::Const(d + TAIL), Expr::Const(10)]),
                    ]
                },
                &[(TAIL, UNLOCK)],
            ),
            // Go and Rust pass a string as a pointer and a length, and the
            // bytes after it are often the next string rather than a zero byte.
            (
                "a pointer passed with its length names that many bytes",
                &[None],
                both,
                |d| vec![call(INTERNAL, vec![Expr::Const(d), Expr::Const(5)])],
                &[(0, FIVE)],
            ),
            (
                "a prototype's C string keeps its zero byte whatever a later call passes",
                &[None],
                high,
                |d| {
                    vec![
                        call(SETLOCALE, vec![Expr::Const(6), Expr::Const(d + TAIL)]),
                        call(INTERNAL, vec![Expr::Const(d + TAIL), Expr::Const(6)]),
                    ]
                },
                &[(TAIL, UNLOCK)],
            ),
            (
                "C reads a literal a function takes to its zero byte",
                c,
                high,
                |d| vec![call(INTERNAL, vec![Expr::Const(d), Expr::Const(5)])],
                &[(0, FULL)],
            ),
            (
                "C reads a literal an import takes to its zero byte",
                c,
                high,
                |d| vec![call(UNKNOWN_IMPORT, vec![Expr::Const(d), Expr::Const(5)])],
                &[(0, FULL)],
            ),
            (
                "C names low data a function takes only where the zero byte follows",
                c,
                low,
                |d| {
                    vec![
                        call(INTERNAL, vec![Expr::Const(d), Expr::Const(5)]),
                        call(INTERNAL, vec![Expr::Const(d + TAIL), Expr::Const(10)]),
                    ]
                },
                &[(TAIL, UNLOCK)],
            ),
            (
                "C names low data an import takes only where the zero byte follows",
                c,
                low,
                |d| {
                    vec![
                        call(UNKNOWN_IMPORT, vec![Expr::Const(d), Expr::Const(5)]),
                        call(UNKNOWN_IMPORT, vec![Expr::Const(d + TAIL), Expr::Const(10)]),
                    ]
                },
                &[(TAIL, UNLOCK)],
            ),
            (
                "Rust and Go read a literal a function takes to its length",
                rust_go,
                both,
                |d| vec![call(INTERNAL, vec![Expr::Const(d), Expr::Const(5)])],
                &[(0, FIVE)],
            ),
            (
                "Rust and Go read a literal an import takes to its length",
                rust_go,
                both,
                |d| vec![call(UNKNOWN_IMPORT, vec![Expr::Const(d), Expr::Const(5)])],
                &[(0, FIVE)],
            ),
            (
                "a language of unknown strings follows the callee",
                &[Some(Language::Other)],
                low,
                |d| {
                    vec![
                        call(UNKNOWN_IMPORT, vec![Expr::Const(d), Expr::Const(5)]),
                        call(INTERNAL, vec![Expr::Const(d + TAIL), Expr::Const(3)]),
                    ]
                },
                &[(TAIL, Some("unl"))],
            ),
            (
                "Go returns a string with its length",
                &[Some(Language::Go)],
                high,
                |d| vec![returned(d, 5)],
                &[(0, FIVE)],
            ),
            (
                "C returns a string that ends at its zero byte",
                &[Some(Language::C)],
                high,
                |d| vec![returned(d, 5)],
                &[(0, FULL)],
            ),
            (
                "a declared C string may be short or empty",
                &[None],
                both,
                |d| {
                    vec![
                        call(
                            SETLOCALE,
                            vec![Expr::Const(6), Expr::Const(d + ONE_CHARACTER)],
                        ),
                        call(SETLOCALE, vec![Expr::Const(6), Expr::Const(d + EMPTY)]),
                    ]
                },
                &[(ONE_CHARACTER, Some("C")), (EMPTY, Some(""))],
            ),
            (
                "an undeclared short run of text is as likely other data",
                &[None],
                high,
                |d| vec![call(UNKNOWN_IMPORT, vec![Expr::Const(d + ONE_CHARACTER)])],
                &[(ONE_CHARACTER, None)],
            ),
            (
                "C ends a constant address at its zero byte",
                &[Some(Language::C)],
                high,
                |d| vec![assign(d)],
                &[(0, FULL)],
            ),
            // The bytes after a literal of Rust or Go are the next one's.
            (
                "Rust and Go keep a constant without a length an address",
                rust_go,
                high,
                |d| vec![assign(d)],
                &[(0, None)],
            ),
            (
                "Rust and Go keep a pointer a function takes alone an address",
                rust_go,
                high,
                |d| vec![call(INTERNAL, vec![Expr::Const(d + TAIL)])],
                &[(TAIL, None)],
            ),
            (
                "Rust and Go end a literal at a length or a declared C string",
                rust_go,
                high,
                |d| {
                    vec![
                        assign(d),
                        call(INTERNAL, vec![Expr::Const(d), Expr::Const(5)]),
                        call(
                            SETLOCALE,
                            vec![Expr::Const(6), Expr::Const(d + ONE_CHARACTER)],
                        ),
                    ]
                },
                &[(0, FIVE), (ONE_CHARACTER, Some("C"))],
            ),
        ];
        for (name, languages, bases, stmts, expected) in rows {
            for language in *languages {
                for data in *bases {
                    let program = match language {
                        Some(language) => in_language(*data, *language),
                        None => program(*data),
                    };
                    assert_eq!(
                        texts(&program, stmts(*data)),
                        at(*data, expected),
                        "{name}: {language:?} {data:#x}"
                    );
                }
            }
        }
    }

    fn returned(data: u64, length: u64) -> Stmt {
        Stmt::Ret {
            at: None,
            value: Expr::Apply {
                op: vlk_ir::ir::Operation::Results,
                args: vec![Expr::Const(data), Expr::Const(length)],
            },
        }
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
        program.image.sections.push(Section {
            name: ".data.rel.ro".to_owned(),
            vaddr: header,
            size: 16,
            file_offset: Some(0x30 + RODATA.len() as u64),
            file_size: 16,
            executable: false,
            loaded: true,
            read_only: true,
        });
        program
            .image
            .languages
            .set(vlk_loader::loader::language::Languages::uniform(language))
            .unwrap();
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

    /// Objects start at zero, so their addresses are as small as numbers.
    #[test]
    fn a_small_constant_is_an_address_where_a_relocation_puts_it() {
        let data = 0x40;
        let texts = |code: &[u8]| {
            let mut bytes = code.to_vec();
            bytes.resize(0x30, 0xc3);
            bytes.extend_from_slice(RODATA);
            let mut image = Image::from_code(Isa::X86_64, 0, bytes);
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
            image.functions.insert(
                0,
                Function {
                    addr: 0,
                    size: Some(code.len() as u64),
                    size_estimated: false,
                    name: Some("function".to_owned()),
                    aliases: Vec::new(),
                    sources: vec![NameSource::Symtab],
                    library: None,
                },
            );
            // mov edi, 0x40
            image.relocated_addresses.insert(1, data);
            texts(
                &Program::new(image),
                vec![call(0x20, vec![Expr::Const(data)])],
            )
        };
        let first = "%s: failed to unlock %s\n".to_owned();
        assert_eq!(texts(&[0xbf, 0x40, 0, 0, 0, 0xc3]), [(data, Some(first))]);
        // mov esi, 0x40, without a relocation
        assert_eq!(texts(&[0xbf, 0x40, 0, 0, 0, 0xbe, 0x40, 0, 0, 0, 0xc3]), []);
    }
}
