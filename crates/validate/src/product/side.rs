use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;
use vlk_arch::arch::RegisterIndex;

use super::Assumption;
use super::frame::FrameAddresses;
use crate::{BITS, Script, modeled, registers_read};
use vlk_ir::ir::semantics::mask;
use vlk_ir::ir::{Expr, RegRef, Stmt};
use vlk_smt::smt::term::{Term, Terms};
use vlk_smt::smt::{Meaning, read_meaning};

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
    pub(super) shared: Rc<BTreeMap<RegisterIndex, String>>,
    pub(super) registers: BTreeMap<RegisterIndex, Term>,
    pub(super) memory: Term,
    pub(super) pointer_bits: u32,
    pub(super) big_endian: bool,
    pub(super) defined: Term,
    /// The changes of memory so far in the block, which both sides share.
    pub(super) layers: Rc<RefCell<Vec<Layer>>>,
    /// What the registers and memory hold of the frame, where the side's
    /// frame addresses are followed.
    pub(super) frame: Option<FrameAddresses>,
    /// The stack pointer with the pointers' width, and what each side's was on entry to the
    /// function, where both are known.
    pub(super) stacks: Option<((RegisterIndex, u8), [Term; 2])>,
    /// Where past the stack pointer on entry the caller leaves the function room.
    pub(super) spills: Option<(i64, i64)>,
    /// The registers that take variable arguments, which lie apart from the list they are
    /// read through.
    pub(super) arguments: Rc<BTreeSet<RegisterIndex>>,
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
    pub(super) memory: Term,
    pub(super) inner: Term,
    pub(super) writes: Option<Writes>,
    pub(super) stored: Option<Stored>,
}

/// A store of the `width` low bytes of `value` at `base` plus `offset`.
pub(super) struct Stored {
    base: Term,
    offset: u64,
    value: Term,
    width: u8,
    /// For each byte it writes, whether its address lies in constant data, which the store
    /// leaves as it was, when the binary has constant data.
    within: Vec<Option<Term>>,
}

impl Stored {
    /// The byte the store wrote `past` bytes from its address.
    fn byte(&self, t: &Terms, past: u8, big_endian: bool) -> Term {
        let byte = if big_endian {
            self.width - 1 - past
        } else {
            past
        };
        let first = u32::from(byte) * 8;
        t.extract(self.value, first + 7, first)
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
    Span { base: Term, offset: u64, width: u8 },
    /// Every byte but those `kept` keeps past each side's `stack`, offset `origin` from
    /// the entry where known: a call, an atomic, a barrier, or a store through an
    /// address outside a frame only its bases reach.
    Keeps {
        /// The stack pointer and the pointer width: a 32-bit architecture may follow its
        /// stack pointer at 64 bits.
        sp: (RegisterIndex, u8),
        stack: [Term; 2],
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

    fn term(self, t: &Terms, at: Term, stack: Term, pointer_bits: u32) -> Term {
        let past = t.low(t.apply("bvsub", &[at, stack]), pointer_bits);
        let past = t.signed(past, pointer_bits);
        let from = |bound: i64| t.test("bvsge", &[past, t.constant(bound as u64)]);
        let below = |bound: i64| t.test("bvslt", &[past, t.constant(bound as u64)]);
        match self {
            Kept::Past { bound, gap } if gap.0 < gap.1 => {
                let within = t.test("and", &[from(gap.0), below(gap.1)]);
                t.test("or", &[from(bound), within])
            }
            Kept::Past { bound, .. } => from(bound),
            Kept::Below => below(0),
        }
    }
}

impl Side {
    pub(super) fn new(
        t: &Terms,
        entry: &'static str,
        shared: &Rc<BTreeMap<RegisterIndex, String>>,
        memory: Term,
        (pointer_bits, big_endian): (u32, bool),
        layers: &Rc<RefCell<Vec<Layer>>>,
    ) -> Self {
        Self {
            entry,
            shared: Rc::clone(shared),
            registers: BTreeMap::new(),
            memory,
            pointer_bits,
            big_endian,
            defined: t.boolean(true),
            layers: Rc::clone(layers),
            frame: None,
            stacks: None,
            spills: None,
            arguments: Rc::default(),
        }
    }

    /// The value of `expr`, each load read through the changes of memory before it.
    pub(super) fn value(
        &self,
        script: &mut Script,
        expr: &Expr,
        resolved: &[(&Expr, Term)],
    ) -> Meaning {
        let t = Rc::clone(&script.terms);
        let mut read = |addr: &Expr, address: Term, width: u8| {
            let place = self.place(script, addr, address, width);
            self.loaded(script, &place)
        };
        let meaning = read_meaning(&t, expr, &self.registers, &mut read, resolved);
        script.normal_meaning(meaning)
    }

    /// The `width` bytes at `addr`, whose value is `address`.
    pub(super) fn place(
        &self,
        script: &mut Script,
        addr: &Expr,
        address: Term,
        width: u8,
    ) -> Place {
        let address = script.define(script.terms.low(address, self.pointer_bits));
        let (base, offset) = script.offset(address, self.pointer_bits);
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
            base: script.define(base),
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
    pub(super) fn loaded(&self, script: &mut Script, place: &Place) -> Term {
        let layers = self.layers.borrow();
        let mut found = Vec::new();
        let mut pending = Vec::new();
        for byte in 0..place.width {
            let held = place.constant.and_then(|at| {
                let at = at.wrapping_add(u64::from(byte)) & mask(self.pointer_bits);
                crate::constants::byte(at)
            });
            match held {
                Some(value) => found.push((byte, script.terms.number(value.into(), 8))),
                None => pending.push(byte),
            }
        }
        let walk = |script: &mut Script, budget: &mut Option<usize>| {
            (!pending.is_empty()).then(|| {
                self.held(
                    script,
                    &layers,
                    place,
                    (self.memory, layers.len()),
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
        let name = script.define(value);
        if compared > 0 {
            let read = self.selected(script, place, self.memory, &pending);
            let read = self.assemble(script, place, &found, Some(read));
            script.horn_body(name, read);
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
        (mut memory, mut end): (Term, usize),
        mut pending: Vec<u8>,
        budget: &mut Option<usize>,
    ) -> Term {
        let t = Rc::clone(&script.terms);
        let mut found: Vec<(u8, Term)> = Vec::new();
        let rest = loop {
            let Some(position) = layers[..end]
                .iter()
                .rposition(|layer| layer.memory == memory)
            else {
                break Some(self.selected(script, load, memory, &pending));
            };
            let layer = &layers[position];
            let below = (layer.inner, position);
            if let Some(stored) = &layer.stored {
                let mut undecided = false;
                let mut left = Vec::new();
                for &byte in &pending {
                    match self.placed(&t, load, stored, layer.writes.as_ref(), byte) {
                        Some(Some(written)) => {
                            let value = stored.byte(&t, written, self.big_endian);
                            let value = match stored.within[usize::from(written)] {
                                Some(within) => {
                                    let kept = self.select(&t, layer.memory, load, byte);
                                    t.choose(within, kept, value)
                                }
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
                    let at = self.byte_address(&t, load.address, byte, load.width);
                    let kept = self.keeps(&t, writes, load, byte, at);
                    if kept == t.boolean(false) {
                        found.push((byte, self.select(&t, layer.memory, load, byte)));
                        continue;
                    }
                    left.push(byte);
                    if kept != t.boolean(true) {
                        tests.push(kept);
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
                    break Some(t.choose(t.test("and", &tests), before, here));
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
        t: &Terms,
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
            (writes, _) => {
                let at = self.byte_address(t, load.address, byte, load.width);
                (self.keeps(t, writes, load, byte, at) == t.boolean(true)).then_some(None)
            }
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
        before: Term,
    ) -> Term {
        let t = Rc::clone(&script.terms);
        let distance = distance(script, load.address, stored.base, self.pointer_bits);
        let before = script.define(before);
        let bytes: Vec<(u8, Term)> = pending
            .iter()
            .map(|&byte| {
                let place = u32::from(if self.big_endian {
                    load.width - 1 - byte
                } else {
                    byte
                });
                let mut held = t.extract(before, place * 8 + 7, place * 8);
                // The load's byte is the store's `past` exactly when the load's address is
                // `past - byte` past the store's, modulo the pointers' range, so
                // `offset + past - byte` past the store's base.
                for past in 0..stored.width {
                    let past_base = stored
                        .offset
                        .wrapping_add(u64::from(past))
                        .wrapping_sub(u64::from(byte));
                    let mut at = distant(&t, distance, past_base, self.pointer_bits);
                    if let Some(within) = stored.within[usize::from(past)] {
                        at = t.test("and", &[at, t.not(within)]);
                    }
                    held = t.choose(at, stored.byte(&t, past, self.big_endian), held);
                }
                (byte, held)
            })
            .collect();
        self.assemble(script, load, &bytes, None)
    }

    /// The bytes `pending` of `load` as `memory` holds them, the others zero.
    fn selected(&self, script: &mut Script, load: &Place, memory: Term, pending: &[u8]) -> Term {
        let bytes: Vec<(u8, Term)> = pending
            .iter()
            .map(|&byte| (byte, self.select(&script.terms, memory, load, byte)))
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
        found: &[(u8, Term)],
        rest: Option<Term>,
    ) -> Term {
        if found.is_empty()
            && let Some(rest) = rest
        {
            return rest;
        }
        let t = Rc::clone(&script.terms);
        let rest = rest.map(|rest| script.define(rest));
        let mut places: Vec<Option<Term>> = (0..u32::from(load.width))
            .map(|place| rest.map(|rest| t.extract(rest, place * 8 + 7, place * 8)))
            .collect();
        for &(byte, value) in found {
            let place = if self.big_endian {
                load.width - 1 - byte
            } else {
                byte
            };
            places[usize::from(place)] = Some(value);
        }
        if let Some(whole) = whole(&t, &places) {
            return t.low(whole, u32::from(load.width) * 8);
        }
        (0..)
            .step_by(8)
            .zip(places)
            .fold(t.constant(0), |value, (first, byte)| {
                let Some(byte) = byte else {
                    return value;
                };
                let byte = t.apply("bvshl", &[t.zero_extend(byte, 56), t.constant(first)]);
                t.apply("bvor", &[value, byte])
            })
    }

    /// The byte `byte` past `address`, which is one the target has, of an access of `width`
    /// bytes. Only an access at the end of the address space wraps; elsewhere its bytes are
    /// written from its whole address, so that they are equal on both sides once that is.
    fn byte_address(&self, t: &Terms, address: Term, byte: u8, width: u8) -> Term {
        if byte == 0 {
            return address;
        }
        let at = t.apply("bvadd", &[address, t.constant(byte.into())]);
        if self.pointer_bits == 64 {
            return at;
        }
        let last = (1 << self.pointer_bits) - u64::from(width);
        let turned = t.low(at, self.pointer_bits);
        t.choose(t.test("bvule", &[address, t.constant(last)]), at, turned)
    }

    fn select(&self, t: &Terms, memory: Term, load: &Place, byte: u8) -> Term {
        t.select(memory, self.byte_address(t, load.address, byte, load.width))
    }

    /// Whether a change of memory that `writes` keeps the byte `byte` of `load`, at `at`.
    fn keeps(&self, t: &Terms, writes: &Writes, load: &Place, byte: u8, at: Term) -> Term {
        let offset = load.frame.map(|offset| offset + i64::from(byte));
        let kept = match (writes, offset) {
            (Writes::Frame(start, end), Some(offset)) => offset < *start || offset >= *end,
            (Writes::Frame(start, end), None) => {
                load.outside && (*end <= 0 || self.own_room(*start, *end))
            }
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
                    return t.boolean(false);
                }
                let kept = stack.map(|stack| kept.term(t, at, stack, self.pointer_bits));
                return t.test("and", &kept);
            }
        };
        t.boolean(kept)
    }

    pub(super) fn term(&mut self, script: &mut Script, index: RegisterIndex) -> Term {
        *self.registers.entry(index).or_insert_with(|| {
            let name = match self.shared.get(&index) {
                Some(name) => name.clone(),
                None if super::poison::is(index) => format!("s{index}"),
                None => format!("{}{index}", self.entry),
            };
            script.declare(&name, BITS)
        })
    }

    pub(super) fn read(&mut self, script: &mut Script, expr: &Expr) -> Meaning {
        // Most candidates equate registers, whose values need no translation.
        if let Expr::Reg { index, width } = expr {
            let term = self.term(script, *index);
            let term = script.terms.low(term, u32::from(*width));
            return Meaning {
                term: script.normalized(term),
                defined: script.terms.every(&[]),
            };
        }
        self.evaluate(script, expr, &[])
    }

    pub(super) fn assume(&mut self, script: &mut Script, defined: Term) {
        let t = &script.terms;
        if defined != t.every(&[]) && defined != t.boolean(true) {
            self.defined = script.define(t.test("and", &[self.defined, defined]));
        }
    }

    pub(super) fn set(&mut self, t: &Terms, dest: RegRef, term: Term) {
        self.registers
            .insert(dest.index, t.low(term, u32::from(dest.width)));
    }

    /// Assigns `value` to `dest`, its undefined values being `undefined` in
    /// order, as many as given, and any values after them.
    pub(super) fn assign(
        &mut self,
        script: &mut Script,
        dest: RegRef,
        value: &Expr,
        undefined: &[Term],
    ) {
        let evaluated = self.evaluate(script, value, undefined);
        self.assume(script, evaluated.defined);
        let term = script.define(evaluated.term);
        self.set(&script.terms, dest, term);
        if let Some(frame) = &mut self.frame {
            frame.assign(dest, value);
        }
    }

    /// That the variable argument `dest = value` loads, if it loads one, shares no byte with
    /// the list.
    pub(super) fn apart(&mut self, script: &mut Script, dest: RegRef, value: &Expr) -> Vec<Term> {
        let t = Rc::clone(&script.terms);
        let mut pairs = Vec::new();
        if self.arguments.contains(&dest.index) {
            through_lists(value, &mut pairs);
        }
        let mut found = Vec::new();
        for [(argument, width), (list, list_width)] in pairs {
            let [argument, list] = [argument, list].map(|addr| {
                let address = self.evaluate(script, addr, &[]);
                script.define(address.term)
            });
            let clear = |from: Term, to: Term, width: u8| {
                let distance = t.low(t.apply("bvsub", &[to, from]), self.pointer_bits);
                t.test("bvuge", &[distance, t.constant(width.into())])
            };
            let clear = [
                clear(argument, list, width),
                clear(list, argument, list_width),
            ];
            found.push(t.test("and", &clear));
        }
        found
    }

    /// Follows the frame addresses past a statement other than an assignment.
    pub(super) fn follow_frame(&mut self, stmt: &Stmt, sp: RegisterIndex) {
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
        undefined: &[Term],
    ) -> Meaning {
        let t = Rc::clone(&script.terms);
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
        let mut operands: Vec<(&Expr, Term)> = Vec::new();
        let mut defined = Vec::new();
        let mut given = undefined.iter();
        for node in unmodeled {
            let Expr::Apply { op, args } = node else {
                unreachable!("an unmodeled operation is an application");
            };
            let term = if *op == vlk_ir::ir::Operation::Undefined {
                given.next().copied().unwrap_or_else(|| script.havoc(BITS))
            } else {
                let args: Vec<Term> = args
                    .iter()
                    .enumerate()
                    .map(|(position, arg)| {
                        let arg = self.value(script, arg, &operands);
                        defined.push(arg.defined);
                        t.low(arg.term, bits_read(*op, position))
                    })
                    .collect();
                let applied = script.function(*op, &args);
                match narrow_division(&t, *op, &args) {
                    Some([narrow, quotient, divides]) => {
                        defined.push(divides);
                        script.define(t.choose(narrow, quotient, applied))
                    }
                    None => applied,
                }
            };
            operands.push((node, term));
        }
        let value = self.value(script, expr, &operands);
        defined.push(value.defined);
        Meaning {
            term: value.term,
            defined: t.every(&defined),
        }
    }

    /// Stores `value` at `place` and adds the store to the layers.
    pub(super) fn store(&mut self, script: &mut Script, place: &Place, value: Term) {
        let t = Rc::clone(&script.terms);
        let (address, width) = (place.address, place.width);
        let stored = script.define(value);
        let inner = self.memory;
        let mut memory = self.memory;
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
                t.apply("bvadd", &[address, t.constant(nth.into())])
            } else {
                self.byte_address(&t, address, nth, width)
            };
            let at = script.normalized(at);
            let value = t.extract(stored, first + 7, first);
            memory = match crate::constants::within(&t, at) {
                Some(inside) => {
                    let name = t.symbol("at", BITS);
                    let named = crate::constants::within(&t, name).expect("constant data");
                    within[usize::from(nth)] = Some(script.define(inside));
                    let before = script.define(memory);
                    let stored = t.apply("store", &[before, name, value]);
                    t.bound(&[(name, at)], t.choose(named, before, stored))
                }
                None => t.apply("store", &[memory, at, value]),
            };
        }
        self.memory = script.define(memory);
        let writes = self.writes(place);
        if let Some(Writes::Frame(start, end)) = writes
            && self.own_room(start, end)
        {
            script.trust(Assumption::OwnArguments);
        }
        self.layers.borrow_mut().push(Layer {
            memory: self.memory,
            inner,
            writes,
            stored: Some(Stored {
                base: place.base,
                offset: place.offset,
                value: stored,
                width,
                within,
            }),
        });
    }

    /// Goes on with `memory`, which differs from what was held only in bytes of `place`.
    pub(super) fn change(&mut self, place: &Place, memory: Term) {
        let span = Writes::Span {
            base: place.base,
            offset: place.offset,
            width: place.width,
        };
        let writes = self.writes(place).unwrap_or(span);
        self.layers.borrow_mut().push(Layer {
            memory,
            inner: std::mem::replace(&mut self.memory, memory),
            writes: Some(writes),
            stored: None,
        });
    }

    /// Whether the bytes from `start` to `end` past the stack pointer on entry lie in the room
    /// the caller leaves the function.
    fn own_room(&self, start: i64, end: i64) -> bool {
        self.spills
            .is_some_and(|(first, limit)| first <= start && end <= limit)
    }

    /// The bytes a write of `place` may change, told from others in a frame only its bases
    /// reach.
    fn writes(&self, place: &Place) -> Option<Writes> {
        match (&self.stacks, place.frame) {
            (Some(_), Some(start)) => Some(Writes::Frame(start, start + i64::from(place.width))),
            (Some((sp, stack)), None) if place.outside => Some(Writes::Keeps {
                sp: *sp,
                stack: *stack,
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
    address: Term,
    base: Term,
    offset: u64,
    width: u8,
    constant: Option<u64>,
    /// How far past the entry stack pointer it lies, where frame addresses are followed.
    frame: Option<i64>,
    /// Whether it is known to lie outside the frame.
    outside: bool,
    /// The register the address is a constant from, and whether that holds a frame address.
    through: Option<(RegisterIndex, u8)>,
    based: bool,
}

impl Place {
    pub(super) fn span(&self) -> (Term, u8) {
        (self.address, self.width)
    }

    /// Whether the two places start a known distance other than zero from each other.
    pub(super) fn apart(&self, other: &Self) -> bool {
        self.base == other.base && self.offset != other.offset
    }

    /// That the two places share no byte, in the comparisons a load at this one makes with a
    /// store at `other`, so that the solver need not relate two forms of one distance.
    pub(super) fn disjoint(&self, script: &mut Script, other: &Self, pointer_bits: u32) -> Term {
        let distance = distance(script, self.address, other.base, pointer_bits);
        let t = &script.terms;
        let [width, stored] = [self.width, other.width].map(i64::from);
        let meeting: Vec<Term> = (1 - width..stored)
            .map(|past| {
                distant(
                    t,
                    distance,
                    other.offset.wrapping_add_signed(past),
                    pointer_bits,
                )
            })
            .collect();
        t.not(t.test("or", &meeting))
    }
}

/// How far `address` is past `base`.
fn distance(script: &mut Script, address: Term, base: Term, pointer_bits: u32) -> Term {
    // Of two whole addresses, as the solver looks through the low bits of a difference and
    // the two sides' would no longer be of one address.
    let base = if pointer_bits < 64 {
        script.define(script.terms.low(base, pointer_bits))
    } else {
        base
    };
    script.define(script.terms.apply("bvsub", &[address, base]))
}

/// That `distance` is `past`, modulo the pointers' range.
fn distant(t: &Terms, distance: Term, past: u64, pointer_bits: u32) -> Term {
    let past = past & mask(pointer_bits);
    let at = t.equal(distance, t.constant(past));
    if pointer_bits == 64 {
        return at;
    }
    // Or a turn less, where the address is below the base.
    let below = past.wrapping_sub(1 << pointer_bits);
    t.test("or", &[at, t.equal(distance, t.constant(below))])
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
fn narrow_division(t: &Terms, op: vlk_ir::ir::Operation, args: &[Term]) -> Option<[Term; 3]> {
    let vlk_ir::ir::Operation::WideDivide {
        signed: signs,
        remainder,
        bits,
    } = op
    else {
        return None;
    };
    let bits = u32::from(bits);
    let &[high, dividend, divisor] = args else {
        return None;
    };
    let (extension, dividend, divisor) = if signs {
        let dividend = t.signed(dividend, bits);
        let sign = t.apply("bvashr", &[dividend, t.constant(63)]);
        (t.low(sign, bits), dividend, t.signed(divisor, bits))
    } else {
        (t.constant(0), t.low(dividend, bits), t.low(divisor, bits))
    };
    let divided = match (signs, remainder) {
        (true, false) => "bvsdiv",
        (true, true) => "bvsrem",
        (false, false) => "bvudiv",
        (false, true) => "bvurem",
    };
    // A narrow quotient without a sign fits as it is, and the query of the narrow division
    // names it without a mask.
    let whole = t.apply(divided, &[dividend, divisor]);
    let quotient = if signs { t.low(whole, bits) } else { whole };
    Some([
        t.equal(t.low(high, bits), extension),
        quotient,
        t.not(t.equal(divisor, t.constant(0))),
    ])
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
fn whole(t: &Terms, places: &[Option<Term>]) -> Option<Term> {
    let (_, term) = t.indexed("extract", (*places.first()?)?)?;
    (0..)
        .zip(places)
        .all(|(place, &byte)| byte == Some(t.extract(term, place * 8 + 7, place * 8)))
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
