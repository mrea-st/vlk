use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use super::frame::FrameAddresses;
use crate::{BITS, MEMORY, Script, modeled, registers_read};
use vlk_ir::ir::semantics::mask;
use vlk_ir::ir::{Expr, RegRef, Stmt};
use vlk_smt::smt::{Value, constant, low, memory_value_read, signed, wrapped};

/// The most stores a load compares its address with, and changes of memory it tests for
/// keeping its bytes, while the query is built. Each is at most a term for each pair of a
/// byte read and a byte written, so a load is a bounded number of terms however many changes
/// of memory its block makes. A load that would pass more compares with none of them and
/// reads the memory as the first leaves it: the solver reads that memory through every store
/// under it anyway, and comparisons ahead of such a read only add to its work.
pub(super) const COMPARED: usize = 16;

#[derive(Clone)]
pub(super) struct Side {
    /// The prefix of the symbols for the registers' values on entry.
    pub(super) entry: &'static str,
    /// The symbols of registers the block's invariants make equal to registers of the
    /// other side on entry, which both sides read as one symbol.
    pub(super) shared: Rc<BTreeMap<u16, String>>,
    pub(super) registers: BTreeMap<u16, String>,
    pub(super) memory: String,
    pub(super) pointer_bits: u32,
    pub(super) big_endian: bool,
    pub(super) defined: String,
    /// The changes of memory so far in the block, which both sides share.
    pub(super) layers: Rc<RefCell<Vec<Layer>>>,
    /// What the registers and memory hold of the frame, where the side's
    /// frame addresses are followed.
    pub(super) frame: Option<FrameAddresses>,
    /// The stack pointer with the pointers' width, and what each side's was on entry to the
    /// function, where both are known.
    pub(super) stacks: Option<((u16, u8), (String, String))>,
    /// The registers that take variable arguments, which lie apart from the list they are
    /// read through.
    pub(super) arguments: Rc<BTreeSet<u16>>,
}

/// The accesses that `expr` loads a variable argument by, each with one its address loads
/// from the list.
fn through_lists<'e>(expr: &'e Expr, found: &mut Vec<[(&'e Expr, u8); 2]>) {
    fn within<'e>(expr: &'e Expr, found: &mut Vec<(&'e Expr, u8)>) {
        if let Expr::Load { addr, width, .. } = expr {
            found.push((addr, *width));
        }
        for child in vlk_ir::ir::visit::children(expr) {
            within(child, found);
        }
    }
    if let Expr::Load { addr, width, .. } = expr {
        let mut lists = Vec::new();
        within(addr, &mut lists);
        found.extend(lists.into_iter().map(|list| [(&**addr, *width), list]));
        return;
    }
    for child in vlk_ir::ir::visit::children(expr) {
        through_lists(child, found);
    }
}

/// A change of memory from `inner` to `memory`, with what it may write.
pub(super) struct Layer {
    pub(super) memory: String,
    pub(super) inner: String,
    pub(super) writes: Option<Writes>,
    pub(super) stored: Option<Stored>,
}

/// A store of the `width` low bytes of `value` at `base` plus `offset`.
pub(super) struct Stored {
    base: String,
    offset: u64,
    value: String,
    width: u8,
    /// For each byte it writes, whether its address lies in constant data, which the store
    /// leaves as it was, when the binary has constant data.
    within: Vec<Option<String>>,
}

impl Stored {
    /// The byte the store wrote `past` bytes from its address.
    fn byte(&self, past: u8, big_endian: bool) -> String {
        let byte = if big_endian {
            self.width - 1 - past
        } else {
            past
        };
        let first = u32::from(byte) * 8;
        format!("((_ extract {} {first}) {})", first + 7, self.value)
    }
}

/// What a change of memory may write, the offsets from where both sides' stack pointers
/// were on entry, which is one place. Only an address from a frame base plus a constant
/// has an offset; a pointer from elsewhere may reach the callers' frames, which a callee
/// may write.
pub(super) enum Writes {
    /// The bytes from the first offset to the second: a store through a frame base. In a
    /// frame only its bases reach, a store below the entry stack pointer writes no byte
    /// that an address outside the frame reaches.
    Frame(i64, i64),
    /// The `width` bytes `offset` past a base term.
    Span {
        base: String,
        offset: u64,
        width: u8,
    },
    /// Every byte but those `kept` keeps past each side's `stack`, offset `origin` from
    /// the entry where known: a call, an atomic, a barrier, or a store through an
    /// address outside a frame only its bases reach.
    Keeps {
        /// The stack pointer and the pointer width: a 32-bit architecture may follow its
        /// stack pointer at 64 bits.
        sp: (u16, u8),
        stack: (String, String),
        origin: [Option<i64>; 2],
        kept: Kept,
    },
}

#[derive(Clone, Copy)]
pub(super) enum Kept {
    /// At `bound` bytes or more past it, or from `gap.0` to `gap.1` past it: a call
    /// leaves the frame past the arguments it may write, and what its convention keeps
    /// below them.
    Past { bound: i64, gap: (i64, i64) },
    /// Below it.
    Below,
}

impl Kept {
    fn holds(self, offset: i64) -> bool {
        match self {
            Kept::Past { bound, gap } => offset >= bound || (gap.0 <= offset && offset < gap.1),
            Kept::Below => offset < 0,
        }
    }

    fn term(self, at: &str, stack: &str, pointer_bits: u32) -> String {
        let mut past = format!("(bvsub {at} {stack})");
        if pointer_bits < 64 {
            past = signed(&wrapped(&past, pointer_bits), pointer_bits);
        }
        match self {
            Kept::Past { bound, gap } => {
                let kept = format!("(bvsge {past} {})", constant(bound as u64));
                if gap.0 < gap.1 {
                    format!(
                        "(or {kept} (and (bvsge {past} {}) (bvslt {past} {})))",
                        constant(gap.0 as u64),
                        constant(gap.1 as u64)
                    )
                } else {
                    kept
                }
            }
            Kept::Below => format!("(bvslt {past} {})", constant(0)),
        }
    }
}

impl Side {
    pub(super) fn new(
        entry: &'static str,
        shared: &Rc<BTreeMap<u16, String>>,
        memory: &str,
        (pointer_bits, big_endian): (u32, bool),
        layers: &Rc<RefCell<Vec<Layer>>>,
    ) -> Self {
        Self {
            entry,
            shared: Rc::clone(shared),
            registers: BTreeMap::new(),
            memory: memory.to_owned(),
            pointer_bits,
            big_endian,
            defined: "true".to_owned(),
            layers: Rc::clone(layers),
            frame: None,
            stacks: None,
            arguments: Rc::default(),
        }
    }

    /// The value of `expr`, each load read through the changes of memory before it.
    pub(super) fn value(
        &self,
        script: &mut Script,
        expr: &Expr,
        resolved: &[(&Expr, &str)],
    ) -> Value {
        let mut read = |addr: &Expr, address: &str, width: u8| {
            let place = self.place(script, addr, address, width);
            self.loaded(script, &place)
        };
        let value = memory_value_read(expr, &self.registers, &mut read, resolved);
        script.normal_value(value)
    }

    /// The `width` bytes at `addr`, whose value is `address`.
    pub(super) fn place(
        &self,
        script: &mut Script,
        addr: &Expr,
        address: &str,
        width: u8,
    ) -> Place {
        let address = script.define(BITS, wrapped(address, self.pointer_bits));
        let (base, offset) = script.offset(&address, self.pointer_bits);
        let base = base.to_owned();
        let frame = self.frame.as_ref();
        let through = match vlk_ir::ir::memory::split_offset(addr).0 {
            &Expr::Reg { index, width } => Some((index, width)),
            _ => None,
        };
        Place {
            constant: match addr {
                Expr::Const(at, _) => Some(*at),
                _ => None,
            },
            base: script.define(BITS, base),
            offset,
            frame: frame.and_then(|frame| frame.offset(addr)),
            outside: frame.is_some_and(|frame| frame.outside(addr)),
            through,
            based: through.is_some_and(|(index, width)| {
                frame.is_some_and(|frame| frame.offset(&Expr::reg(index, width)).is_some())
            }),
            address,
            width,
        }
    }

    /// What memory holds at `place`, read through the changes of memory so far.
    pub(super) fn loaded(&self, script: &mut Script, place: &Place) -> String {
        let layers = self.layers.borrow();
        let mut found = Vec::new();
        let mut pending = Vec::new();
        for byte in 0..place.width {
            let held = place.constant.and_then(|at| {
                let at = at.wrapping_add(u64::from(byte)) & mask(self.pointer_bits);
                crate::constants::byte(at)
            });
            match held {
                Some(value) => found.push((byte, format!("#x{value:02x}"))),
                None => pending.push(byte),
            }
        }
        let walk = |script: &mut Script, budget: &mut Option<usize>| {
            (!pending.is_empty()).then(|| {
                self.held(
                    script,
                    &layers,
                    place,
                    (&self.memory, layers.len()),
                    pending.clone(),
                    budget,
                )
            })
        };
        let mut budget = Some(COMPARED);
        let mut held = walk(script, &mut budget);
        let compared = match budget {
            Some(left) => COMPARED - left,
            None => {
                held = walk(script, &mut Some(0));
                0
            }
        };
        let value = self.assemble(script, place, &found, held);
        let name = script.define(BITS, value);
        if compared > 0 {
            let read = self.selected(script, place, &self.memory, &pending);
            let read = self.assemble(script, place, &found, Some(read));
            script.horn_body(&name, read);
        }
        name
    }

    /// The bytes `pending` of `load` as memory holds them at the load, the others zero, read
    /// through the changes from `memory`, the result of those before `end`, down to the last
    /// that keeps them. A store whose address is one term plus a constant with the load's, or
    /// whose frame bytes are known as the load's are, gives the bytes it wrote and is passed
    /// by for the others while the query is built. Past any other store the query compares
    /// the distance between the two addresses with the offsets where the bytes would meet,
    /// and past a change that may write the bytes it tests whether they are kept, taking one
    /// of the comparisons left in `budget` for each such store or change. Where none is left,
    /// it reads the memory there, and `budget` becomes none.
    fn held(
        &self,
        script: &mut Script,
        layers: &[Layer],
        load: &Place,
        (mut memory, mut end): (&str, usize),
        mut pending: Vec<u8>,
        budget: &mut Option<usize>,
    ) -> String {
        let mut found: Vec<(u8, String)> = Vec::new();
        let rest = loop {
            let Some(position) = layers[..end]
                .iter()
                .rposition(|layer| layer.memory == memory)
            else {
                break Some(self.selected(script, load, memory, &pending));
            };
            let layer = &layers[position];
            let below = (layer.inner.as_str(), position);
            if let Some(stored) = &layer.stored {
                let mut undecided = false;
                let mut left = Vec::new();
                for &byte in &pending {
                    match self.placed(load, stored, layer.writes.as_ref(), byte) {
                        Some(Some(written)) => {
                            let value = stored.byte(written, self.big_endian);
                            let value = match &stored.within[usize::from(written)] {
                                Some(within) => format!(
                                    "(ite {within} {} {value})",
                                    self.select(&layer.memory, load, byte)
                                ),
                                None => value,
                            };
                            found.push((byte, value));
                        }
                        Some(None) => left.push(byte),
                        None => {
                            undecided = true;
                            left.push(byte);
                        }
                    }
                }
                pending = left;
                if pending.is_empty() {
                    break None;
                }
                if undecided {
                    if !compare(budget) {
                        break Some(self.selected(script, load, memory, &pending));
                    }
                    let before = self.held(script, layers, load, below, pending.clone(), budget);
                    break Some(self.compared(script, load, stored, &pending, before));
                }
            } else if let Some(writes) = &layer.writes {
                let mut left = Vec::new();
                let mut tests = Vec::new();
                for &byte in &pending {
                    let at = self.byte_address(&load.address, byte, load.width);
                    match self.keeps(writes, load, byte, &at).as_str() {
                        "true" => left.push(byte),
                        "false" => found.push((byte, self.select(&layer.memory, load, byte))),
                        kept => {
                            left.push(byte);
                            tests.push(kept.to_owned());
                        }
                    }
                }
                pending = left;
                if pending.is_empty() {
                    break None;
                }
                if !tests.is_empty() {
                    if !compare(budget) {
                        break Some(self.selected(script, load, memory, &pending));
                    }
                    let before = self.held(script, layers, load, below, pending.clone(), budget);
                    let here = self.selected(script, load, memory, &pending);
                    break Some(format!("(ite (and {}) {before} {here})", tests.join(" ")));
                }
            }
            (memory, end) = below;
        };
        self.assemble(script, load, &found, rest)
    }

    /// Where a store writes byte `byte` of `load`: the byte of the store, none, or unknown
    /// while the query is built. Addresses of one term plus constants are equal exactly when
    /// the constants are, modulo the pointers' range; frame bytes are where the offsets from
    /// the entry stack pointer place them.
    fn placed(
        &self,
        load: &Place,
        stored: &Stored,
        writes: Option<&Writes>,
        byte: u8,
    ) -> Option<Option<u8>> {
        let within = |past: u64| {
            let past = past & mask(self.pointer_bits);
            (past < u64::from(stored.width)).then_some(past as u8)
        };
        if stored.base == load.base {
            return Some(within(
                load.offset
                    .wrapping_add(u64::from(byte))
                    .wrapping_sub(stored.offset),
            ));
        }
        match (writes?, load.frame) {
            (Writes::Frame(start, _), Some(offset)) => Some(within(
                (offset + i64::from(byte)).wrapping_sub(*start) as u64,
            )),
            (writes, _) => (self.keeps(
                writes,
                load,
                byte,
                &self.byte_address(&load.address, byte, load.width),
            ) == "true")
                .then_some(None),
        }
    }

    /// The bytes `pending` of `load` past a store whose address the query compares with the
    /// load's: each the stored byte whose address is the load's byte's, where the store wrote
    /// it, and otherwise the byte memory held before the store, in `before`. The query names
    /// the distance from the store's base to the load's whole address, which stores at other
    /// constants from that base share, and compares it with constants: a load at an address
    /// both sides hold so compares alike however each side splits the address.
    fn compared(
        &self,
        script: &mut Script,
        load: &Place,
        stored: &Stored,
        pending: &[u8],
        before: String,
    ) -> String {
        let distance = distance(script, &load.address, &stored.base, self.pointer_bits);
        let before = script.define(BITS, before);
        let bytes: Vec<(u8, String)> = pending
            .iter()
            .map(|&byte| {
                let place = u32::from(if self.big_endian {
                    load.width - 1 - byte
                } else {
                    byte
                });
                let mut held = format!("((_ extract {} {}) {before})", place * 8 + 7, place * 8);
                // The load's byte is the store's `past` exactly when the load's address is
                // `past - byte` past the store's, modulo the pointers' range, so
                // `offset + past - byte` past the store's base.
                for past in 0..stored.width {
                    let past_base = stored
                        .offset
                        .wrapping_add(u64::from(past))
                        .wrapping_sub(u64::from(byte));
                    let at = distant(&distance, past_base, self.pointer_bits);
                    let at = match &stored.within[usize::from(past)] {
                        Some(within) => format!("(and {at} (not {within}))"),
                        None => at,
                    };
                    held = format!("(ite {at} {} {held})", stored.byte(past, self.big_endian));
                }
                (byte, held)
            })
            .collect();
        self.assemble(script, load, &bytes, None)
    }

    /// The bytes `pending` of `load` as `memory` holds them, the others zero.
    fn selected(&self, script: &mut Script, load: &Place, memory: &str, pending: &[u8]) -> String {
        let bytes: Vec<(u8, String)> = pending
            .iter()
            .map(|&byte| (byte, self.select(memory, load, byte)))
            .collect();
        self.assemble(script, load, &bytes, None)
    }

    /// The value of `load` holding the bytes `found` where they go and the others from `rest`,
    /// or zero, as 64 bits. Each byte is widened and shifted to its place, so every operand
    /// has one width, which the integer translation of the queries needs. Bytes that are
    /// each in its place of one term are that term's low bits, as the solver need not join
    /// a value stored and loaded again, which the integer translation cannot do cheaply.
    fn assemble(
        &self,
        script: &mut Script,
        load: &Place,
        found: &[(u8, String)],
        rest: Option<String>,
    ) -> String {
        if found.is_empty()
            && let Some(rest) = rest
        {
            return rest;
        }
        let rest = rest.map(|rest| script.define(BITS, rest));
        let mut places: Vec<Option<String>> = (0..u32::from(load.width))
            .map(|place| {
                rest.as_ref()
                    .map(|rest| format!("((_ extract {} {}) {rest})", place * 8 + 7, place * 8))
            })
            .collect();
        for (byte, value) in found {
            let place = if self.big_endian {
                load.width - 1 - byte
            } else {
                *byte
            };
            places[usize::from(place)] = Some(value.clone());
        }
        if let Some(whole) = whole(&places) {
            return low(whole, u32::from(load.width) * 8);
        }
        let mut value = constant(0);
        for (place, byte) in places.into_iter().enumerate() {
            if let Some(byte) = byte {
                value = format!(
                    "(bvor {value} (bvshl ((_ zero_extend 56) {byte}) {}))",
                    constant(place as u64 * 8)
                );
            }
        }
        value
    }

    /// The byte `byte` past `address`, which is one the target has, of an access of `width`
    /// bytes. Only an access at the end of the address space wraps; elsewhere its bytes are
    /// written from its whole address, so that they are equal on both sides once that is.
    fn byte_address(&self, address: &str, byte: u8, width: u8) -> String {
        if byte == 0 {
            return address.to_owned();
        }
        let at = format!("(bvadd {address} {})", constant(u64::from(byte)));
        if self.pointer_bits == 64 {
            return at;
        }
        let last = (1 << self.pointer_bits) - u64::from(width);
        let turned = wrapped(&at, self.pointer_bits);
        format!("(ite (bvule {address} {}) {at} {turned})", constant(last))
    }

    fn select(&self, memory: &str, load: &Place, byte: u8) -> String {
        let at = self.byte_address(&load.address, byte, load.width);
        format!("(select {memory} {at})")
    }

    /// Whether a change of memory that `writes` keeps the byte `byte` of `load`, at `at`.
    fn keeps(&self, writes: &Writes, load: &Place, byte: u8, at: &str) -> String {
        let offset = load.frame.map(|offset| offset + i64::from(byte));
        let kept = match (writes, offset) {
            (Writes::Frame(start, end), Some(offset)) => offset < *start || offset >= *end,
            (Writes::Frame(_, end), None) => *end <= 0 && load.outside,
            (
                Writes::Span {
                    base,
                    offset,
                    width,
                },
                _,
            ) => {
                let past = load
                    .offset
                    .wrapping_add(u64::from(byte))
                    .wrapping_sub(*offset);
                load.base == *base && past & mask(self.pointer_bits) >= u64::from(*width)
            }
            (
                Writes::Keeps {
                    origin: [Some(old), Some(new)],
                    kept,
                    ..
                },
                Some(offset),
            ) => kept.holds(offset - old) && kept.holds(offset - new),
            (
                Writes::Keeps {
                    sp, stack, kept, ..
                },
                _,
            ) => {
                let through_frame = load.based
                    || load
                        .through
                        .is_some_and(|(index, width)| index == sp.0 && width >= sp.1);
                if !through_frame {
                    return "false".to_owned();
                }
                return format!(
                    "(and {} {})",
                    kept.term(at, &stack.0, self.pointer_bits),
                    kept.term(at, &stack.1, self.pointer_bits)
                );
            }
        };
        kept.to_string()
    }

    pub(super) fn term(&mut self, script: &mut Script, index: u16) -> String {
        if let Some(term) = self.registers.get(&index) {
            return term.clone();
        }
        let name = match self.shared.get(&index) {
            Some(name) => name.clone(),
            None if super::poison::is(index) => format!("s{index}"),
            None => format!("{}{index}", self.entry),
        };
        script.declare(&name, BITS);
        self.registers.insert(index, name.clone());
        name
    }

    pub(super) fn read(&mut self, script: &mut Script, expr: &Expr) -> Value {
        // Most candidates equate registers, whose values need no translation.
        if let Expr::Reg { index, width } = expr {
            let term = low(&self.term(script, *index), u32::from(*width));
            return Value {
                term: script.normalized(term),
                defined: "(and true )".to_owned(),
            };
        }
        self.evaluate(script, expr, &[])
    }

    pub(super) fn assume(&mut self, script: &mut Script, defined: &str) {
        if defined != "(and true )" && defined != "true" {
            self.defined = script.define("Bool", format!("(and {} {defined})", self.defined));
        }
    }

    pub(super) fn set(&mut self, dest: RegRef, term: &str) {
        self.registers
            .insert(dest.index, low(term, u32::from(dest.width)));
    }

    /// Assigns `value` to `dest`, its undefined values being `undefined` in
    /// order, as many as given, and any values after them.
    pub(super) fn assign(
        &mut self,
        script: &mut Script,
        dest: RegRef,
        value: &Expr,
        undefined: &[String],
    ) {
        let evaluated = self.evaluate(script, value, undefined);
        self.assume(script, &evaluated.defined);
        let term = script.define(BITS, evaluated.term);
        self.set(dest, &term);
        if let Some(frame) = &mut self.frame {
            frame.assign(dest, value);
        }
    }

    /// That the variable argument `dest = value` loads, if it loads one, shares no byte with
    /// the list.
    pub(super) fn apart(&mut self, script: &mut Script, dest: RegRef, value: &Expr) -> Vec<String> {
        let mut pairs = Vec::new();
        if self.arguments.contains(&dest.index) {
            through_lists(value, &mut pairs);
        }
        let mut found = Vec::new();
        for [(argument, width), (list, list_width)] in pairs {
            let [argument, list] = [argument, list].map(|addr| {
                let address = self.evaluate(script, addr, &[]);
                script.define(BITS, address.term)
            });
            let clear = |from: &str, to: &str, width: u8| {
                let distance = wrapped(&format!("(bvsub {to} {from})"), self.pointer_bits);
                format!("(bvuge {distance} {})", constant(width.into()))
            };
            found.push(format!(
                "(and {} {})",
                clear(&argument, &list, width),
                clear(&list, &argument, list_width)
            ));
        }
        found
    }

    /// Follows the frame addresses past a statement other than an assignment.
    pub(super) fn follow_frame(&mut self, stmt: &Stmt, sp: u16) {
        if let Some(frame) = &mut self.frame
            && frame.step(stmt, sp).is_none()
        {
            self.frame = None;
        }
    }

    /// The value of `expr`, its undefined values being `undefined` in order,
    /// as many as given, and any values after them; its definedness that of
    /// every operation it applies, which this leaves to the caller to assume.
    pub(super) fn evaluate(
        &mut self,
        script: &mut Script,
        expr: &Expr,
        undefined: &[String],
    ) -> Value {
        let mut read = BTreeSet::new();
        registers_read(expr, &mut read);
        for index in read {
            self.term(script, index);
        }
        // Each undefined value is any value, independently unless given; an
        // operation the solver does not model is one function of its
        // arguments on both sides.
        let mut unmodeled = Vec::new();
        opaque(expr, &mut unmodeled);
        let mut operands: Vec<(&Expr, String)> = Vec::new();
        let mut defined = Vec::new();
        let mut given = undefined.iter();
        for node in unmodeled {
            let Expr::Apply { op, args } = node else {
                unreachable!("an unmodeled operation is an application");
            };
            let term = if *op == vlk_ir::ir::Operation::Undefined {
                given.next().cloned().unwrap_or_else(|| script.havoc(BITS))
            } else {
                let terms: Vec<String> = args
                    .iter()
                    .enumerate()
                    .map(|(position, arg)| {
                        let resolved: Vec<(&Expr, &str)> = operands
                            .iter()
                            .map(|(node, term)| (*node, term.as_str()))
                            .collect();
                        let arg = self.value(script, arg, &resolved);
                        defined.push(arg.defined);
                        low(&arg.term, bits_read(*op, position))
                    })
                    .collect();
                let applied = script.function(*op, &terms);
                match narrow_division(*op, &terms) {
                    Some((narrow, quotient, divides)) => {
                        defined.push(divides);
                        script.define(BITS, format!("(ite {narrow} {quotient} {applied})"))
                    }
                    None => applied,
                }
            };
            operands.push((node, term));
        }
        let resolved: Vec<(&Expr, &str)> = operands
            .iter()
            .map(|(node, term)| (*node, term.as_str()))
            .collect();
        let value = self.value(script, expr, &resolved);
        defined.push(value.defined);
        Value {
            term: value.term,
            defined: format!("(and true {})", defined.join(" ")),
        }
    }

    /// Stores `value` at `place` and adds the store to the layers.
    pub(super) fn store(&mut self, script: &mut Script, place: &Place, value: &str) {
        let (address, width) = (&place.address, place.width);
        let stored = script.define(BITS, value.to_owned());
        let inner = self.memory.clone();
        let mut memory = self.memory.clone();
        let mut within = vec![None; usize::from(width)];
        for byte in 0..width {
            let first = u32::from(byte) * 8;
            let nth = if self.big_endian {
                width - 1 - byte
            } else {
                byte
            };
            // Written as the loads' addresses are.
            let at = if self.pointer_bits == 64 {
                format!("(bvadd {address} {})", constant(u64::from(nth)))
            } else {
                self.byte_address(address, nth, width)
            };
            let at = script.normalized(at);
            let value = format!("((_ extract {} {first}) {stored})", first + 7);
            memory = match crate::constants::within("at") {
                Some(inside) => {
                    within[usize::from(nth)] =
                        crate::constants::within(&at).map(|inside| script.define("Bool", inside));
                    let before = script.define(MEMORY, memory);
                    format!("(let ((at {at})) (ite {inside} {before} (store {before} at {value})))")
                }
                None => format!("(store {memory} {at} {value})"),
            };
        }
        self.memory = script.define(MEMORY, memory);
        self.layers.borrow_mut().push(Layer {
            memory: self.memory.clone(),
            inner,
            writes: self.writes(place),
            stored: Some(Stored {
                base: place.base.clone(),
                offset: place.offset,
                value: stored,
                width,
                within,
            }),
        });
    }

    /// Goes on with `memory`, which differs from what was held only in bytes of `place`.
    pub(super) fn change(&mut self, place: &Place, memory: String) {
        let span = Writes::Span {
            base: place.base.clone(),
            offset: place.offset,
            width: place.width,
        };
        let writes = self.writes(place).unwrap_or(span);
        self.layers.borrow_mut().push(Layer {
            memory: memory.clone(),
            inner: std::mem::replace(&mut self.memory, memory),
            writes: Some(writes),
            stored: None,
        });
    }

    /// The bytes a write of `place` may change, told from others in a frame only its bases
    /// reach.
    fn writes(&self, place: &Place) -> Option<Writes> {
        match (&self.stacks, place.frame) {
            (Some(_), Some(start)) => Some(Writes::Frame(start, start + i64::from(place.width))),
            (Some((sp, stack)), None) if place.outside => Some(Writes::Keeps {
                sp: *sp,
                stack: stack.clone(),
                origin: [Some(0); 2],
                kept: Kept::Below,
            }),
            _ => None,
        }
    }
}

/// The bytes an access reaches: its address, as a whole and as a base term plus a
/// constant, its width, and what the side it is made on knows of where it lies.
pub(super) struct Place {
    address: String,
    base: String,
    offset: u64,
    width: u8,
    constant: Option<u64>,
    /// How far past the entry stack pointer it lies, where frame addresses are followed.
    frame: Option<i64>,
    /// Whether it is known to lie outside the frame.
    outside: bool,
    /// The register the address is a constant from, and whether that holds a frame address.
    through: Option<(u16, u8)>,
    based: bool,
}

impl Place {
    pub(super) fn span(&self) -> (&str, u8) {
        (&self.address, self.width)
    }

    /// Whether the two places start a known distance other than zero from each other.
    pub(super) fn apart(&self, other: &Self) -> bool {
        self.base == other.base && self.offset != other.offset
    }

    /// That the two places share no byte, in the comparisons a load at this one makes with a
    /// store at `other`, so that the solver need not relate two forms of one distance.
    pub(super) fn disjoint(&self, script: &mut Script, other: &Self, pointer_bits: u32) -> String {
        let distance = distance(script, &self.address, &other.base, pointer_bits);
        let [width, stored] = [self.width, other.width].map(i64::from);
        let meeting: Vec<String> = (1 - width..stored)
            .map(|past| {
                distant(
                    &distance,
                    other.offset.wrapping_add_signed(past),
                    pointer_bits,
                )
            })
            .collect();
        format!("(not (or {}))", meeting.join(" "))
    }
}

/// How far `address` is past `base`.
fn distance(script: &mut Script, address: &str, base: &str, pointer_bits: u32) -> String {
    // Of two whole addresses, as the solver looks through the low bits of a difference and
    // the two sides' would no longer be of one address.
    let base = if pointer_bits < 64 {
        script.define(BITS, wrapped(base, pointer_bits))
    } else {
        base.to_owned()
    };
    script.define(BITS, format!("(bvsub {address} {base})"))
}

/// That `distance` is `past`, modulo the pointers' range.
fn distant(distance: &str, past: u64, pointer_bits: u32) -> String {
    let past = past & mask(pointer_bits);
    let at = format!("(= {distance} {})", constant(past));
    if pointer_bits == 64 {
        return at;
    }
    // Or a turn less, where the address is below the base.
    let below = past.wrapping_sub(1 << pointer_bits);
    format!("(or {at} (= {distance} {}))", constant(below))
}

/// How many low bits of its argument at `position` an operation the solver does not model
/// reads.
fn bits_read(op: vlk_ir::ir::Operation, position: usize) -> u32 {
    match op {
        vlk_ir::ir::Operation::Crc32 { .. } if position == 0 => 32,
        vlk_ir::ir::Operation::Crc32 { bits, .. }
        | vlk_ir::ir::Operation::WideDivide { bits, .. } => u32::from(bits),
        _ => 64,
    }
}

/// Of a wide division, when the high half of its dividend only extends the low one, what it
/// then gives, and that it does not divide by zero.
fn narrow_division(op: vlk_ir::ir::Operation, args: &[String]) -> Option<(String, String, String)> {
    let vlk_ir::ir::Operation::WideDivide {
        signed: signs,
        remainder,
        bits,
    } = op
    else {
        return None;
    };
    let bits = u32::from(bits);
    let [high, dividend, divisor] = args else {
        return None;
    };
    let (extension, dividend, divisor) = if signs {
        let dividend = signed(dividend, bits);
        (
            low(&format!("(bvashr {dividend} {})", constant(63)), bits),
            dividend,
            signed(divisor, bits),
        )
    } else {
        (constant(0), low(dividend, bits), low(divisor, bits))
    };
    let divided = match (signs, remainder) {
        (true, false) => "bvsdiv",
        (true, true) => "bvsrem",
        (false, false) => "bvudiv",
        (false, true) => "bvurem",
    };
    // A narrow quotient without a sign fits as it is, and the query of the narrow division
    // names it without a mask.
    let whole = format!("({divided} {dividend} {divisor})");
    let quotient = if signs { low(&whole, bits) } else { whole };
    Some((
        format!("(= {} {extension})", low(high, bits)),
        quotient,
        format!("(not (= {divisor} {}))", constant(0)),
    ))
}

/// Takes one of the comparisons left in `budget`, or, when none is left, marks it passed.
fn compare(budget: &mut Option<usize>) -> bool {
    match budget {
        Some(count) if *count > 0 => {
            *count -= 1;
            true
        }
        _ => {
            *budget = None;
            false
        }
    }
}

/// The term whose bytes `places` are, each in its own place, if they are one term's.
fn whole(places: &[Option<String>]) -> Option<&str> {
    let first = places.first()?.as_deref()?;
    let term = first.strip_prefix("((_ extract 7 0) ")?.strip_suffix(')')?;
    places
        .iter()
        .enumerate()
        .all(|(place, byte)| {
            byte.as_deref()
                == Some(&format!(
                    "((_ extract {} {}) {term})",
                    place * 8 + 7,
                    place * 8
                ))
        })
        .then_some(term)
}

pub(super) fn opaque<'a>(expr: &'a Expr, found: &mut Vec<&'a Expr>) {
    for child in vlk_ir::ir::visit::children(expr) {
        opaque(child, found);
    }
    if let Expr::Apply { op, .. } = expr
        && !modeled(*op)
    {
        found.push(expr);
    }
}

pub(super) fn undefined_count(expr: &Expr) -> usize {
    let mut found = Vec::new();
    opaque(expr, &mut found);
    found
        .iter()
        .filter(
            |node| matches!(node, Expr::Apply { op, .. } if *op == vlk_ir::ir::Operation::Undefined),
        )
        .count()
}
