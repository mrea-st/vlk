//! What a function copies or fills word by word: between data and its frame, and how far in
//! the data.

use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

use rustc_hash::FxHashMap;
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::visit::{for_each_write, sum_terms, unmasked};
use vlk_ir::ir::{Expr, FunctionIr, Stmt, StmtKind};

/// Bytes of the frame that one block copies from or to data without a gap, by their distance
/// from the stack pointer on entry.
pub(super) struct Copy {
    /// Where in the data the first of them is.
    pub(super) start: u64,
    pub(super) slots: Range<i64>,
}

/// What is read from an address, by the statement at a place in its block.
#[derive(Clone, Copy)]
struct Read<'s> {
    from: &'s Expr,
    bytes: u8,
    at: usize,
}

impl<'s> Read<'s> {
    fn of(value: &'s Expr, at: usize) -> Option<Self> {
        match value {
            Expr::Load { addr, width, .. } => Some(Self {
                from: addr,
                bytes: *width,
                at,
            }),
            _ => None,
        }
    }
}

/// Those of `ir`, where `data` gives the place in the data an address names, and `slot` the
/// one in the frame before a statement of a block.
pub(super) fn copies(
    ir: &FunctionIr,
    data: &dyn Fn(&Expr) -> Option<u64>,
    slot: &dyn Fn(&Expr, usize, usize) -> Option<i64>,
) -> Vec<Copy> {
    let mut copies = Vec::new();
    for (block, body) in ir.code.blocks.iter().enumerate() {
        // What the registers hold that was read in this block.
        let mut held: FxHashMap<RegisterIndex, Read<'_>> = FxHashMap::default();
        // Where the first byte of the frame would be, the place there and how many bytes.
        let mut words: Vec<(u64, i64, u8)> = Vec::new();
        for (at, stmt) in body.stmts.iter().enumerate() {
            if let StmtKind::Store { addr, value, width } = &stmt.kind {
                let read = match unmasked(value, u32::from(*width) * 8) {
                    Expr::Reg { index, .. } => held.get(index).copied(),
                    value => Read::of(value, at),
                };
                let Some(read) = read.filter(|read| *width <= read.bytes) else {
                    continue;
                };
                let place = match (data(read.from), data(addr)) {
                    (Some(place), None) => slot(addr, block, at).map(|slot| (place, slot)),
                    (None, Some(place)) => {
                        slot(read.from, block, read.at).map(|slot| (place, slot))
                    }
                    _ => None,
                };
                words.extend(
                    place.map(|(place, slot)| {
                        (place.wrapping_sub(slot.cast_unsigned()), slot, *width)
                    }),
                );
                continue;
            }
            for_each_write(stmt, |register| {
                held.remove(&register);
            });
            if let StmtKind::Assign { dest, value } = &stmt.kind
                && let Some(read) = Read::of(value, at)
            {
                held.insert(dest.index, read);
            }
        }
        words.sort_unstable();
        let mut last = None;
        for (zero, slot, bytes) in words {
            let end = slot.saturating_add(bytes.into());
            match copies.last_mut() {
                Some(Copy { slots, .. }) if last == Some(zero) && slot <= slots.end => {
                    slots.end = end.max(slots.end);
                }
                _ => copies.push(Copy {
                    start: zero.wrapping_add_signed(slot),
                    slots: slot..end,
                }),
            }
            last = Some(zero);
        }
    }
    copies
}

/// What the statements of a function copy or fill of the data several at a time.
#[derive(Default, serde::Serialize, serde::Deserialize)]
pub(super) struct Reaches {
    /// Where each copy starts and how many bytes it is.
    pub(super) copied: Vec<(u64, u64)>,
    /// The stores of one byte repeated that follow each other, in their order, each with its
    /// width. They may as well fill several data next to each other.
    pub(super) filled: Vec<Vec<(u64, u8)>>,
}

/// The bytes the stores of `fill` write without a gap, where several do: from where to where. A
/// fill ends where one of `starts` shows other data.
pub(super) fn filled(fill: &[(u64, u8)], starts: &[u64]) -> Vec<(u64, u64)> {
    let begins = |address: &u64| starts.binary_search(address).is_ok();
    let mut ranges: Vec<(u64, u64, usize)> = Vec::new();
    for (start, width) in fill {
        let end = start.saturating_add((*width).into());
        match ranges.last_mut() {
            Some((from, to, stores))
                if start <= to
                    && end >= *from
                    && !(start < from && begins(from))
                    && !(start == to && begins(start)) =>
            {
                (*from, *to) = ((*from).min(*start), (*to).max(end));
                *stores += 1;
            }
            _ => ranges.push((*start, end, 1)),
        }
    }
    let several = ranges.into_iter().filter(|(.., stores)| *stores > 1);
    several.map(|(from, to, _)| (from, to)).collect()
}

/// Those of `ir`, where `data` gives the place in the data an address names, and the stores that
/// write parts of a text, each by its block and its place there, with whether its start is one.
pub(super) fn reaches(
    ir: &FunctionIr,
    data: &dyn Fn(&Expr) -> Option<u64>,
) -> (Reaches, FxHashMap<(usize, usize), bool>) {
    let mut reaches = Reaches::default();
    let mut texts = FxHashMap::default();
    for (number, block) in ir.code.blocks.iter().enumerate() {
        moved(&block.stmts, data, &mut reaches.copied);
        let written = stored(&block.stmts, ir.big_endian, data, &mut reaches);
        let written = written.into_iter();
        texts.extend(written.map(|(at, starts)| ((number, at), starts)));
    }
    (reaches, texts)
}

/// An address as a sum: what is no constant, and the constant.
#[derive(PartialEq)]
struct Place {
    base: Vec<(Expr, bool)>,
    offset: u64,
}

impl Place {
    fn of(address: &Expr, data: &dyn Fn(&Expr) -> Option<u64>) -> Self {
        if let Some(offset) = data(address) {
            return Self {
                base: Vec::new(),
                offset,
            };
        }
        let mut terms = Vec::new();
        sum_terms(address, false, &mut terms);
        let mut place = Self {
            base: Vec::new(),
            offset: 0,
        };
        for (term, negative) in terms {
            match term {
                Expr::Const(value, _) if negative => {
                    place.offset = place.offset.wrapping_sub(*value);
                }
                Expr::Const(value, _) => place.offset = place.offset.wrapping_add(*value),
                _ => place.base.push((term.clone(), negative)),
            }
        }
        place
    }
}

/// A word of the data that is copied.
#[derive(PartialEq)]
struct Word {
    start: u64,
    is_read: bool,
    /// The other side of the copy, from `start`: the same for all words of one copy.
    beside: Place,
}

/// The words that statements read one after another and then write in the same order of their
/// addresses.
fn moved(stmts: &[Stmt], data: &dyn Fn(&Expr) -> Option<u64>, copied: &mut Vec<(u64, u64)>) {
    fn word(value: &Expr) -> Option<&Expr> {
        match value {
            Expr::Load { addr, width: 8, .. } => Some(addr),
            _ => None,
        }
    }
    fn is_store(stmt: &Stmt) -> bool {
        matches!(stmt.kind, StmtKind::Store { .. })
    }
    let mut read: FxHashMap<RegisterIndex, &Expr> = FxHashMap::default();
    let mut rest = stmts;
    while let Some(stmt) = rest.first() {
        if !is_store(stmt) {
            for_each_write(stmt, |register| {
                read.remove(&register);
            });
            match &stmt.kind {
                StmtKind::Assign { dest, value } => {
                    if let Some(from) = word(value) {
                        read.insert(dest.index, from);
                    }
                }
                _ => read.clear(),
            }
            rest = &rest[1..];
            continue;
        }
        let stores = rest.iter().take_while(|stmt| is_store(stmt)).count();
        let (stores, others) = rest.split_at(stores);
        rest = others;
        let mut words: Vec<Word> = Vec::new();
        for (at, stmt) in stores.iter().enumerate() {
            let StmtKind::Store {
                addr,
                value,
                width: 8,
            } = &stmt.kind
            else {
                break;
            };
            let from = match value {
                Expr::Reg { index, .. } => read.get(index).copied(),
                _ => word(value).filter(|_| at == 0),
            };
            let Some(from) = from else { break };
            if data(from).is_none() && data(addr).is_none() {
                break;
            }
            for (is_read, address, other) in [(true, from, addr), (false, addr, from)] {
                if let Some(start) = data(address) {
                    let mut beside = Place::of(other, data);
                    beside.offset = beside.offset.wrapping_sub(start);
                    words.push(Word {
                        start,
                        is_read,
                        beside,
                    });
                }
            }
        }
        read.clear();
        for (at, word) in words.iter().enumerate() {
            let next = |bytes: u64| {
                let start = word.start.wrapping_add(bytes);
                words.iter().any(|other| {
                    (other.start, other.is_read) == (start, word.is_read)
                        && other.beside == word.beside
                })
            };
            let is_first = !next(8_u64.wrapping_neg()) && !words[..at].contains(word);
            let count = (1..).take_while(|count| next(count * 8)).count() as u64 + 1;
            if is_first && count > 1 {
                copied.push((word.start, count * 8));
            }
        }
    }
}

/// The constants that statements store one after another, where they are one byte repeated or
/// text to its end. Gives which of `stmts` store text, and whether its start.
fn stored(
    stmts: &[Stmt],
    big_endian: bool,
    data: &dyn Fn(&Expr) -> Option<u64>,
    reaches: &mut Reaches,
) -> BTreeMap<usize, bool> {
    let mut texts = BTreeMap::new();
    let mut text = Run::default();
    let mut filling = None;
    for (at, stmt) in stmts.iter().enumerate() {
        let constant = match &stmt.kind {
            StmtKind::Store {
                addr,
                value: Expr::Const(value, _),
                width: width @ 1..=8,
            } => data(addr).map(|start| (start, *value, *width)),
            _ => None,
        };
        let Some((start, value, width)) = constant else {
            text = Run::default();
            filling = None;
            continue;
        };
        let mut bytes = value.to_le_bytes()[..width.into()].to_vec();
        if big_endian {
            bytes.reverse();
        }
        let byte = Some(bytes[0]).filter(|first| bytes.iter().all(|byte| byte == first));
        match reaches.filled.last_mut() {
            Some(fill) if byte.is_some() && byte == filling => fill.push((start, width)),
            _ if byte.is_some() => reaches.filled.push(vec![(start, width)]),
            _ => {}
        }
        filling = byte;
        let bytes = bytes.into_iter().map(|byte| (byte, at));
        text.0.extend((start..).zip(bytes));
        if let Some((reach, stores)) = text.text(start) {
            reaches.copied.push(reach);
            let (_, first) = text.0[&reach.0];
            texts.extend(stores.into_iter().map(|store| (store, store == first)));
        }
    }
    reaches.filled.retain(|fill| fill.len() > 1);
    texts
}

/// The bytes that stores one after another write, each with the last store of it.
#[derive(Default)]
struct Run(BTreeMap<u64, (u8, usize)>);

impl Run {
    /// Where the text is and how many bytes it takes that what is stored at `address` completes,
    /// and the stores of it, if several write it to its end and nothing right beside it.
    fn text(&self, address: u64) -> Option<((u64, u64), BTreeSet<usize>)> {
        let is_text = |byte: u8| matches!(byte, b'\t' | 0x20..0x7f);
        let after = (address..).zip(self.0.range(address..));
        let mut after = after.take_while(|(next, (at, _))| next == *at);
        let (end, _) = after.find(|(_, (_, (byte, _)))| !is_text(*byte))?;
        let mut stores = BTreeSet::new();
        let mut start = end;
        while let Some((byte, store)) = self.0.get(&start) {
            if !is_text(*byte) && (start != end || *byte != 0) {
                return None;
            }
            stores.insert(*store);
            start = start.checked_sub(1)?;
        }
        let bytes = end - start;
        let is_whole = stores.len() > 1 && bytes >= 4 && !self.0.contains_key(&(end + 1));
        is_whole.then_some(((start + 1, bytes), stores))
    }
}
