//! Decodes a function body and follows its operand stack and structured
//! control, so that each instruction knows the stack height it starts at
//! and where its branches go.

use std::collections::BTreeSet;

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_ir::ir::BinOp;
use vlk_loader::loader::discover::Reference;
use vlk_loader::loader::wasm::{FuncType, Module, Reader, ValType};

use super::super::machine::Decoded;
use super::opcodes::{self, Follows, Meaning, Row};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BlockType {
    Empty,
    Value(ValType),
    Type(u32),
}

#[derive(Debug)]
pub enum Op {
    /// Where the function begins: its locals, the parameters first.
    Entry {
        params: usize,
        locals: Vec<ValType>,
    },
    Unreachable,
    Nop,
    Block(BlockType),
    Loop(BlockType),
    If(BlockType),
    Else,
    End,
    Br(u32),
    BrIf(u32),
    BrTable(Vec<u32>, u32),
    Return,
    Call(u32),
    CallIndirect(u32, u32),
    ReturnCall(u32),
    ReturnCallIndirect(u32, u32),
    Drop,
    Select,
    LocalGet(u32),
    LocalSet(u32),
    LocalTee(u32),
    GlobalGet(u32),
    GlobalSet(u32),
    I32Const(i32),
    I64Const(i64),
    F32Const(u32),
    F64Const(u64),
    RefNull,
    RefFunc(u32),
    /// An instruction of the table, with its immediates: the offset of an
    /// access to memory, not its alignment.
    Plain(&'static Row, Vec<u32>),
    /// Where the code no longer decodes.
    Stop,
}

/// Where a branch goes, and the values it carries there.
#[derive(Debug, Clone, Copy)]
pub struct Target<'a> {
    /// None for a branch out of the function.
    pub address: Option<u64>,
    /// The types of the values, and the stack slots of the first of them
    /// before and after.
    carried: &'a [ValType],
    from: u32,
    to: u32,
}

impl Target<'_> {
    fn to(address: Option<u64>) -> Self {
        Self {
            address,
            carried: &[],
            from: 0,
            to: 0,
        }
    }

    /// Whether the values are where the target expects them.
    pub fn in_place(&self) -> bool {
        self.from == self.to || self.carried.is_empty()
    }

    /// The stack slot each value leaves, the one it goes to, and its type.
    pub fn moves(&self) -> impl Iterator<Item = (u32, u32, ValType)> {
        let Self { from, to, .. } = *self;
        let carried: &[ValType] = if self.in_place() { &[] } else { self.carried };
        (0..)
            .zip(carried)
            .map(move |(position, ty)| (from + position, to + position, *ty))
    }
}

#[derive(Debug)]
pub struct Instruction<'a> {
    pub op: Op,
    /// The operand stack height before the instruction.
    pub height: u32,
    /// Whether the instruction can run: code after a branch out, up to the
    /// end of its block, cannot. Nor is code past an error taken to.
    pub live: bool,
    /// Whether a branch lands on the instruction.
    pub label: bool,
    /// The width of the value a local, global or select moves.
    pub width: u8,
    /// Where `br`, `br_if`, `if` and `else` go; for `br_table`, one for each
    /// label in the order the cases and then the default first name them. The
    /// `end` of the body leaves the function.
    pub targets: Vec<Target<'a>>,
    /// The address of the next instruction.
    pub next: u64,
    /// How the instruction handles an address in the stack.
    pub whole: Whole,
}

/// The lifter keeps an address in the stack whole, as the stack pointer
/// is, so that the frame's slots are seen where the code reaches them; a
/// stack address never wraps.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum Whole {
    #[default]
    No,
    /// A local or global moves one, or a load or store takes one.
    Yes,
    /// An `i32.add` or `i32.sub` of one, the operand at `base`, and a
    /// constant.
    Offset { base: u32, offset: i64 },
}

fn block_type(reader: &mut Reader<'_>) -> Option<BlockType> {
    let at = reader.at;
    let byte = reader.byte()?;
    if byte == 0x40 {
        return Some(BlockType::Empty);
    }
    reader.at = at;
    if let Some(ty) = reader.val_type() {
        return Some(BlockType::Value(ty));
    }
    reader.at = at;
    let index = u32::try_from(reader.signed(33)?).ok()?;
    Some(BlockType::Type(index))
}

/// One instruction's opcode and immediates.
pub fn operation(reader: &mut Reader<'_>) -> Option<Op> {
    let opcode = reader.byte()?;
    Some(match opcode {
        0x00 => Op::Unreachable,
        0x01 => Op::Nop,
        0x02 => Op::Block(block_type(reader)?),
        0x03 => Op::Loop(block_type(reader)?),
        0x04 => Op::If(block_type(reader)?),
        0x05 => Op::Else,
        0x0b => Op::End,
        0x0c => Op::Br(reader.u32()?),
        0x0d => Op::BrIf(reader.u32()?),
        0x0e => {
            let count = reader.u32()?;
            let labels = (0..count).map(|_| reader.u32()).collect::<Option<_>>()?;
            Op::BrTable(labels, reader.u32()?)
        }
        0x0f => Op::Return,
        0x10 => Op::Call(reader.u32()?),
        0x11 => Op::CallIndirect(reader.u32()?, reader.u32()?),
        0x12 => Op::ReturnCall(reader.u32()?),
        0x13 => Op::ReturnCallIndirect(reader.u32()?, reader.u32()?),
        0x1a => Op::Drop,
        0x1b => Op::Select,
        0x1c => {
            // The types of a typed select: one, which the stack also shows.
            if reader.u32()? != 1 {
                return None;
            }
            reader.val_type()?;
            Op::Select
        }
        0x20 => Op::LocalGet(reader.u32()?),
        0x21 => Op::LocalSet(reader.u32()?),
        0x22 => Op::LocalTee(reader.u32()?),
        0x23 => Op::GlobalGet(reader.u32()?),
        0x24 => Op::GlobalSet(reader.u32()?),
        0x41 => Op::I32Const(i32::try_from(reader.signed(32)?).ok()?),
        0x42 => Op::I64Const(reader.signed(64)?),
        0x43 => Op::F32Const(word(reader)?),
        0x44 => Op::F64Const(u64::from_le_bytes(reader.take(8)?.try_into().ok()?)),
        0xd0 => {
            reader.byte()?;
            Op::RefNull
        }
        0xd2 => Op::RefFunc(reader.u32()?),
        _ => {
            let sub = if opcode >= 0xfc { reader.u32()? } else { 0 };
            let row = opcodes::find(opcode, sub)?;
            Op::Plain(row, immediates(row.follows, reader)?)
        }
    })
}

fn word(reader: &mut Reader<'_>) -> Option<u32> {
    Some(u32::from_le_bytes(reader.take(4)?.try_into().ok()?))
}

fn immediates(follows: Follows, reader: &mut Reader<'_>) -> Option<Vec<u32>> {
    match follows {
        Follows::Nothing => Some(Vec::new()),
        Follows::Access | Follows::AccessLane => {
            // A flag in the alignment names a memory other than the first.
            if reader.u32()? & 0x40 != 0 {
                return None;
            }
            let mut immediates = vec![reader.u32()?];
            if matches!(follows, Follows::AccessLane) {
                immediates.push(u32::from(reader.byte()?));
            }
            Some(immediates)
        }
        Follows::Lane => Some(vec![u32::from(reader.byte()?)]),
        Follows::Lanes => Some(reader.take(16)?.iter().copied().map(u32::from).collect()),
        Follows::Words => (0..4).map(|_| word(reader)).collect(),
        Follows::Indices { count, memories } => {
            let indices: Vec<u32> = (0..count).map(|_| reader.u32()).collect::<Option<_>>()?;
            // The loader maps the first memory alone.
            let first = indices[count - memories..]
                .iter()
                .all(|memory| *memory == 0);
            first.then_some(indices)
        }
        Follows::Zero => (reader.byte()? == 0).then(Vec::new),
    }
}

/// The operations of a body, each with its extent, and how they nest.
#[derive(Default)]
struct Parsed {
    ops: Vec<(Op, u64, u64)>,
    /// The `end` of each block, by the block's index.
    ends: FxHashMap<usize, usize>,
    elses: FxHashMap<usize, usize>,
    /// Why the operations stop before the body does.
    stop: Option<&'static str>,
}

fn parse(mut reader: Reader<'_>, addr: u64) -> Parsed {
    let mut parsed = Parsed::default();
    let mut open = Vec::new();
    let mut closed = false;
    loop {
        let at = addr + reader.at as u64;
        let op = match (closed, reader.done()) {
            (true, true) => return parsed,
            (true, false) => Err("code past the end of the body"),
            (false, true) => Err("a block without an end"),
            (false, false) => operation(&mut reader).ok_or("an instruction that does not decode"),
        };
        let op = match op {
            Ok(op) => op,
            Err(what) => {
                parsed.stop = Some(what);
                parsed.ops.push((Op::Stop, at, at));
                return parsed;
            }
        };
        let index = parsed.ops.len();
        match op {
            Op::Block(_) | Op::Loop(_) | Op::If(_) => open.push(index),
            Op::Else => {
                if let Some(start) = open.last() {
                    parsed.elses.insert(*start, index);
                }
            }
            Op::End => match open.pop() {
                Some(start) => {
                    parsed.ends.insert(start, index);
                }
                None => closed = true,
            },
            _ => {}
        }
        parsed.ops.push((op, at, addr + reader.at as u64));
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Function,
    Block,
    Loop,
    If,
}

struct Frame<'a> {
    kind: Kind,
    params: &'a [ValType],
    results: &'a [ValType],
    /// The stack height below the block's parameters.
    height: usize,
    /// Where a branch to the block goes: its `end`, or for a loop its start;
    /// for the function, out of it.
    target: Option<u64>,
    /// Whether the code that ends the block, or follows the `else`, can run.
    live: bool,
    /// Whether the code before the block began could run.
    outer_live: bool,
    /// Whether it is an `if` whose `else` has not come.
    open_if: bool,
}

impl<'a> Frame<'a> {
    fn label_types(&self) -> &'a [ValType] {
        if self.kind == Kind::Loop {
            self.params
        } else {
            self.results
        }
    }
}

/// Whether the transfer registers hold every parameter and result of `ty`.
fn transferable(ty: &FuncType) -> Result<(), String> {
    let registers = |types| ValType::in_registers(types).len();
    if registers(&ty.params).max(registers(&ty.results)) > vlk_arch::arch::wasm::TRANSFER as usize {
        return Err("more parameters or results than registers".to_owned());
    }
    Ok(())
}

/// The locals a body declares after its parameters.
fn locals(reader: &mut Reader<'_>, params: &[ValType]) -> Option<Vec<ValType>> {
    let mut locals = params.to_vec();
    for _ in 0..reader.u32()? {
        let count = reader.u32()?;
        let ty = reader.val_type()?;
        if locals.len() + count as usize > LOCAL_LIMIT {
            return None;
        }
        locals.extend(std::iter::repeat_n(ty, count as usize));
    }
    Some(locals)
}

/// How many locals and stack slots a function may have, together: each is
/// a register below the end of those a function may name.
const LOCAL_LIMIT: usize =
    (vlk_arch::arch::wasm::LOCAL_END - vlk_arch::arch::wasm::LOCAL0) as usize;

/// The types on the operand stack and the blocks open at an instruction, as
/// the specification's validation algorithm follows them.
struct Validator<'a, 'l> {
    module: &'a Module,
    locals: &'l [ValType],
    stack: Vec<ValType>,
    frames: Vec<Frame<'a>>,
    live: bool,
    labels: FxHashSet<u64>,
    /// Whether a local or the stack has held a vector.
    vectors: bool,
    /// The most locals and stack slots so far.
    most: usize,
}

impl<'a> Validator<'a, '_> {
    /// Where the top `count` values begin; those below the innermost block
    /// are not its own.
    fn top(&self, count: usize) -> Result<usize, String> {
        let floor = self.frames.last().map_or(0, |frame| frame.height);
        self.stack
            .len()
            .checked_sub(count)
            .filter(|from| *from >= floor)
            .ok_or_else(|| "an empty stack".to_owned())
    }

    fn apply(&mut self, takes: usize, gives: &[ValType]) -> Result<(), String> {
        self.stack.truncate(self.top(takes)?);
        self.stack.extend(gives);
        self.vectors |= gives.contains(&ValType::V128);
        Ok(())
    }

    /// Whether each local and stack slot has a register, and each vector two.
    fn fits(&mut self) -> bool {
        self.most = self.most.max(self.stack.len() + self.locals.len());
        if self.vectors {
            self.most < vlk_arch::arch::wasm::UPPER as usize
        } else {
            self.most <= LOCAL_LIMIT
        }
    }

    /// A block ends with its results on the stack and nothing else.
    fn closed(&self, frame: &Frame<'_>) -> Result<(), String> {
        if self.stack.len() == frame.height + frame.results.len() {
            Ok(())
        } else {
            Err("a block that does not leave its results".to_owned())
        }
    }

    /// Where a branch out of `depth` blocks goes, with the values on top of
    /// the stack.
    fn branch(&mut self, depth: u32) -> Result<Target<'a>, String> {
        let index = self
            .frames
            .len()
            .checked_sub(1 + depth as usize)
            .ok_or("a branch out of range")?;
        let frame = &self.frames[index];
        let carried = frame.label_types();
        let target = Target {
            address: frame.target,
            carried,
            from: self.top(carried.len())? as u32,
            to: frame.height as u32,
        };
        self.labels.extend(target.address);
        self.frames[index].live |= self.frames[index].kind != Kind::Loop;
        Ok(target)
    }

    /// The parameters and results of a block.
    fn signature(&self, ty: BlockType) -> Result<(&'a [ValType], &'a [ValType]), String> {
        Ok(match ty {
            BlockType::Empty => (&[], &[]),
            BlockType::Value(ty) => (&[], opcodes::alike(ty, 1)),
            BlockType::Type(index) => {
                let types = &self.module.types;
                let ty = types.get(index as usize).ok_or("an unknown block type")?;
                (&ty.params, &ty.results)
            }
        })
    }

    /// Opens a block at `at` that ends at `end`; an `if` whose condition
    /// fails goes to `skip`.
    fn open(
        &mut self,
        kind: Kind,
        ty: BlockType,
        (at, end, skip): (u64, u64, u64),
    ) -> Result<Vec<Target<'a>>, String> {
        let (params, results) = self.signature(ty)?;
        let conditional = kind == Kind::If && self.live;
        if conditional {
            self.apply(1, &[])?;
            self.labels.insert(skip);
        }
        let height = if self.live {
            self.top(params.len())?
        } else {
            self.stack.len()
        };
        self.frames.push(Frame {
            kind,
            params,
            results,
            height,
            target: Some(if kind == Kind::Loop { at } else { end }),
            live: false,
            outer_live: self.live,
            open_if: kind == Kind::If,
        });
        Ok(conditional
            .then(|| Target::to(Some(skip)))
            .into_iter()
            .collect())
    }

    fn alternative(&mut self) -> Result<Vec<Target<'a>>, String> {
        let live = self.live;
        let mut frame = self.frames.pop().ok_or("an else outside a block")?;
        if !std::mem::take(&mut frame.open_if) {
            return Err("an else without an if".to_owned());
        }
        if live {
            self.closed(&frame)?;
            frame.live = true;
            self.labels.extend(frame.target);
        }
        self.stack.truncate(frame.height);
        self.stack.extend(frame.params);
        self.live = frame.outer_live;
        let target = Target::to(frame.target);
        self.frames.push(frame);
        Ok(live.then_some(target).into_iter().collect())
    }

    fn close(&mut self) -> Result<Vec<Target<'a>>, String> {
        let frame = self.frames.pop().ok_or("an end outside a block")?;
        if self.live {
            self.closed(&frame)?;
        }
        // An `if` without `else` goes on past its `end` when not taken.
        let skipped = frame.open_if && frame.outer_live;
        if skipped && frame.params != frame.results {
            return Err("an if that needs an else".to_owned());
        }
        self.live |= frame.live || skipped;
        self.stack.truncate(frame.height);
        self.stack.extend(frame.results);
        let leaves = frame.kind == Kind::Function && self.live;
        Ok(leaves.then(|| Target::to(None)).into_iter().collect())
    }

    /// What `op`, which opens and closes no block, does where it can run: the
    /// width of the value it moves, and where it goes.
    fn step(&mut self, op: &Op) -> Result<(u8, Vec<Target<'a>>), String> {
        use ValType::{F32, F64, I32, I64, Ref};
        let mut width = 0;
        let mut targets = Vec::new();
        match op {
            Op::Br(depth) => {
                targets.push(self.branch(*depth)?);
                self.live = false;
            }
            Op::BrIf(depth) => {
                self.apply(1, &[])?;
                targets.push(self.branch(*depth)?);
            }
            Op::BrTable(cases, default) => {
                self.apply(1, &[])?;
                let mut named = FxHashSet::default();
                for depth in cases.iter().chain([default]) {
                    if named.insert(*depth) {
                        targets.push(self.branch(*depth)?);
                    }
                }
                self.live = false;
            }
            Op::Return => {
                self.top(self.frames.first().map_or(0, |frame| frame.results.len()))?;
                self.live = false;
            }
            Op::Unreachable => self.live = false,
            Op::Call(function) | Op::ReturnCall(function) => {
                let ty = self
                    .module
                    .function_type(*function)
                    .ok_or("a call of an unknown function")?;
                transferable(ty)?;
                self.apply(ty.params.len(), &ty.results)?;
                self.live = matches!(op, Op::Call(_));
            }
            Op::CallIndirect(ty, table) | Op::ReturnCallIndirect(ty, table) => {
                let ty = self
                    .module
                    .types
                    .get(*ty as usize)
                    .ok_or("an unknown type")?;
                if *table as usize >= self.module.tables {
                    return Err("an unknown table".to_owned());
                }
                transferable(ty)?;
                self.apply(ty.params.len() + 1, &ty.results)?;
                self.live = matches!(op, Op::CallIndirect(..));
            }
            Op::Drop => self.apply(1, &[])?,
            Op::Select => {
                let ty = self.stack[self.top(3)?];
                width = ty.bits();
                self.apply(3, &[ty])?;
            }
            Op::LocalGet(local) | Op::LocalSet(local) | Op::LocalTee(local) => {
                let ty = *self.locals.get(*local as usize).ok_or("an unknown local")?;
                width = ty.bits();
                match op {
                    Op::LocalGet(_) => self.apply(0, &[ty])?,
                    Op::LocalSet(_) => self.apply(1, &[])?,
                    _ => self.apply(1, &[ty])?,
                }
            }
            Op::GlobalGet(global) | Op::GlobalSet(global) => {
                let found = self
                    .module
                    .globals
                    .get(*global as usize)
                    .ok_or("an unknown global")?;
                width = found.ty.bits();
                if matches!(op, Op::GlobalGet(_)) {
                    self.apply(0, &[found.ty])?;
                } else {
                    self.apply(1, &[])?;
                }
            }
            Op::I32Const(_) => self.apply(0, &[I32])?,
            Op::I64Const(_) => self.apply(0, &[I64])?,
            Op::F32Const(_) => self.apply(0, &[F32])?,
            Op::F64Const(_) => self.apply(0, &[F64])?,
            Op::RefNull | Op::RefFunc(_) => self.apply(0, &[Ref])?,
            Op::Plain(row, _) => self.apply(row.takes.len(), row.gives.as_slice())?,
            Op::Entry { .. }
            | Op::Nop
            | Op::Block(_)
            | Op::Loop(_)
            | Op::If(_)
            | Op::Else
            | Op::End
            | Op::Stop => {}
        }
        Ok((width, targets))
    }
}

/// Adds the tables the function whose entry is `bytes` writes; none when it does not
/// decode.
pub(super) fn written_tables(bytes: &[u8], written: &mut BTreeSet<u32>) -> Option<()> {
    let mut reader = Reader::new(bytes, 0);
    let length = reader.u32()? as usize;
    let mut reader = Reader::new(bytes.get(..reader.at.checked_add(length)?)?, reader.at);
    locals(&mut reader, &[])?;
    while !reader.done() {
        if let Op::Plain(row, immediates) = operation(&mut reader)? {
            // The table comes last in `table.init` and first in the others.
            match row.name {
                "table.set" | "table.fill" | "table.copy" => written.insert(immediates[0]),
                "table.init" => written.insert(immediates[1]),
                _ => false,
            };
        }
    }
    Some(())
}

/// Gives `found` what the instructions of the function whose entry is `bytes` reach. A
/// constant may be an address in the memory as well as a number.
pub fn references(module: &Module, bytes: &[u8], found: &mut dyn FnMut(Reference)) {
    let mut reader = Reader::new(bytes, 0);
    if reader.u32().is_none() || locals(&mut reader, &[]).is_none() {
        return;
    }
    // The constant that the instruction before has put on the stack.
    let mut base = None;
    while !reader.done() {
        let Some(op) = operation(&mut reader) else {
            return;
        };
        let constant = base.take();
        if let Op::Plain(row, immediates) = &op
            && matches!(row.follows, Follows::Access | Follows::AccessLane)
        {
            let offset = u64::from(immediates[0]);
            found(Reference::Data(constant.unwrap_or(0) + offset));
            continue;
        }
        if let Some(constant) = constant {
            found(Reference::Data(constant));
        }
        match op {
            Op::I32Const(value) => base = Some(u64::from(value as u32)),
            Op::Call(function) | Op::ReturnCall(function) => {
                if let Some((_, address)) = module.functions.get(function as usize) {
                    found(Reference::Branch(*address));
                }
            }
            Op::RefFunc(function) => {
                if let Some((_, address)) = module.functions.get(function as usize) {
                    found(Reference::Data(*address));
                }
            }
            Op::GlobalGet(global) | Op::GlobalSet(global) => {
                found(Reference::Data(Module::global_address(global)));
            }
            _ => {}
        }
    }
}

/// The instructions of the function whose entry in the code section is at
/// `addr`, with the reason decoding stopped early, if it did: none of those
/// from there on is taken to run.
pub(in crate::lift) fn decode<'a>(
    module: &'a Module,
    bytes: &[u8],
    addr: u64,
) -> (Vec<Decoded<Instruction<'a>>>, Option<String>) {
    let Some(ty) = module.type_at(addr) else {
        return (Vec::new(), Some("no function type".to_owned()));
    };
    let mut reader = Reader::new(bytes, 0);
    let header = (|| {
        let length = reader.u32()? as usize;
        let body = bytes.get(..reader.at.checked_add(length)?)?;
        let mut reader = Reader::new(body, reader.at);
        Some((locals(&mut reader, &ty.params)?, reader))
    })();
    let Some((locals, reader)) = header else {
        return (Vec::new(), Some("a malformed body".to_owned()));
    };
    let start = addr + reader.at as u64;
    let parsed = parse(reader, addr);
    let mut decoded = Vec::with_capacity(parsed.ops.len() + 1);
    let mut failure = transferable(ty).err().map(|what| (what, addr));
    let mut push = |op, pc, next, height: usize, live, (width, targets)| {
        decoded.push(Decoded {
            pc,
            next,
            instruction: Instruction {
                op,
                height: height as u32,
                live,
                label: false,
                width,
                targets,
                next,
                whole: Whole::No,
            },
        });
    };
    let last = parsed.ops.last().map_or(start, |(_, at, _)| *at);
    let address = |index: usize| parsed.ops[index].1;
    let extents: Vec<(u64, u64, u64)> = parsed
        .ops
        .iter()
        .enumerate()
        .map(|(index, (_, at, _))| {
            let end = parsed.ends.get(&index).map_or(last, |end| address(*end));
            let skip = parsed
                .elses
                .get(&index)
                .map_or(end, |other| parsed.ops[*other].2);
            (*at, end, skip)
        })
        .collect();
    let mut validator = Validator {
        module,
        locals: &locals,
        stack: Vec::new(),
        frames: vec![Frame {
            kind: Kind::Function,
            params: &[],
            results: &ty.results,
            height: 0,
            target: None,
            live: false,
            outer_live: true,
            open_if: false,
        }],
        live: true,
        labels: FxHashSet::default(),
        vectors: locals.contains(&ValType::V128),
        most: 0,
    };
    push(
        Op::Entry {
            params: ty.params.len(),
            locals: locals.clone(),
        },
        addr,
        start,
        0,
        failure.is_none(),
        (0, Vec::new()),
    );
    for ((op, at, next), extent) in parsed.ops.into_iter().zip(extents) {
        let height = validator.stack.len();
        let live = validator.live && failure.is_none();
        let effect = match op {
            _ if failure.is_some() => Ok((0, Vec::new())),
            Op::Block(ty) => validator.open(Kind::Block, ty, extent).map(|to| (0, to)),
            Op::Loop(ty) => validator.open(Kind::Loop, ty, extent).map(|to| (0, to)),
            Op::If(ty) => validator.open(Kind::If, ty, extent).map(|to| (0, to)),
            Op::Else => validator.alternative().map(|to| (0, to)),
            Op::End => validator.close().map(|to| (0, to)),
            _ if live => validator.step(&op),
            _ => Ok((0, Vec::new())),
        }
        .and_then(|effect| {
            if !validator.fits() {
                return Err("more locals and stack slots than registers".to_owned());
            }
            Ok(effect)
        });
        let failed = effect.is_err();
        let effect = effect.unwrap_or_else(|what| {
            failure = Some((what, at));
            (0, Vec::new())
        });
        push(op, at, next, height, live && !failed, effect);
    }
    let mut labels = validator.labels;
    if failure.is_none() {
        failure = parsed.stop.map(|what| (what.to_owned(), last));
    }
    if let Some((_, at)) = failure {
        // What a branch past the error reaches is not known either.
        for target in decoded.iter_mut().flat_map(|d| &mut d.instruction.targets) {
            target.address = target.address.map(|address| address.min(at));
        }
        labels.insert(at);
    }
    for d in &mut decoded[1..] {
        d.instruction.label = labels.contains(&d.pc);
    }
    if let Some(global) = module.stack_pointer {
        stack_addresses(&mut decoded[1..], global, &locals, ty.params.len());
    }
    (
        decoded,
        failure.map(|(what, at)| format!("{what} at 0x{at:x}")),
    )
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Value {
    Other,
    /// An address in the stack, if the local it was read from holds one.
    Stack(Option<u32>),
    Constant(i64),
}

/// The values on the stack that are known, by height.
#[derive(Default)]
struct Slots(Vec<Value>);

impl Slots {
    fn at(&self, height: usize) -> Value {
        self.0.get(height).copied().unwrap_or(Value::Other)
    }

    fn set(&mut self, height: usize, value: Value) {
        self.0.resize(height, Value::Other);
        self.0.push(value);
    }
}

/// Finds the values that are addresses in the stack: the stack pointer,
/// a constant away from one, and the locals that only ever hold one.
fn stack_addresses(
    decoded: &mut [Decoded<Instruction<'_>>],
    global: u32,
    locals: &[ValType],
    params: usize,
) {
    let mut held: FxHashSet<u32> = (params..locals.len())
        .filter(|local| locals[*local] == ValType::I32)
        .map(|local| local as u32)
        .collect();
    // Which locals are written from each, and those written with anything else.
    let mut copies: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
    let mut lost = Vec::new();
    for (local, value) in follow_addresses(decoded, global, &held) {
        match value {
            Value::Stack(None) => {}
            Value::Stack(Some(source)) => copies.entry(source).or_default().push(local),
            Value::Other | Value::Constant(_) => lost.push(local),
        }
    }
    let known = held.len();
    while let Some(local) = lost.pop() {
        if held.remove(&local) {
            lost.extend(copies.remove(&local).unwrap_or_default());
        }
    }
    if held.len() != known {
        follow_addresses(decoded, global, &held);
    }
}

/// Marks how each instruction handles an address in the stack, where the
/// locals `held` hold one, and gives what is written to each local. Each
/// slot's value is followed only within straight-line code.
fn follow_addresses(
    decoded: &mut [Decoded<Instruction<'_>>],
    global: u32,
    held: &FxHashSet<u32>,
) -> Vec<(u32, Value)> {
    let mut written = Vec::new();
    let mut slots = Slots::default();
    for d in decoded {
        let instruction = &mut d.instruction;
        instruction.whole = Whole::No;
        let height = instruction.height as usize;
        if !instruction.live {
            slots.0.clear();
            continue;
        }
        match &instruction.op {
            Op::GlobalGet(read) if *read == global => {
                instruction.whole = Whole::Yes;
                slots.set(height, Value::Stack(None));
            }
            Op::LocalGet(local) if held.contains(local) => {
                instruction.whole = Whole::Yes;
                slots.set(height, Value::Stack(Some(*local)));
            }
            Op::GlobalSet(set) => {
                if *set == global && matches!(slots.at(height - 1), Value::Stack(_)) {
                    instruction.whole = Whole::Yes;
                }
                slots.0.truncate(height - 1);
            }
            Op::LocalSet(local) | Op::LocalTee(local) => {
                let value = slots.at(height - 1);
                if held.contains(local) && matches!(value, Value::Stack(_)) {
                    instruction.whole = Whole::Yes;
                }
                written.push((*local, value));
                if matches!(instruction.op, Op::LocalSet(_)) {
                    slots.0.truncate(height - 1);
                }
            }
            Op::I32Const(value) => slots.set(height, Value::Constant(i64::from(*value))),
            Op::Plain(row, _) => {
                let first = height - row.takes.len();
                if row.meaning.accesses() && matches!(slots.at(first), Value::Stack(_)) {
                    instruction.whole = Whole::Yes;
                }
                let moved = |base: usize, address, offset| {
                    let base = base as u32;
                    Some((Whole::Offset { base, offset }, address))
                };
                let sum = match row.meaning {
                    Meaning::Integer(op) if row.gives == Some(ValType::I32) => {
                        match (op, slots.at(first), slots.at(first + 1)) {
                            (BinOp::Add, address @ Value::Stack(_), Value::Constant(offset)) => {
                                moved(first, address, offset)
                            }
                            (BinOp::Add, Value::Constant(offset), address @ Value::Stack(_)) => {
                                moved(first + 1, address, offset)
                            }
                            (BinOp::Sub, address @ Value::Stack(_), Value::Constant(offset)) => {
                                moved(first, address, -offset)
                            }
                            _ => None,
                        }
                    }
                    _ => None,
                };
                slots.0.truncate(first);
                if let Some((whole, address)) = sum {
                    instruction.whole = whole;
                    slots.set(first, address);
                }
            }
            Op::Drop => slots.0.truncate(height - 1),
            Op::Select => slots.0.truncate(height - 3),
            Op::Nop
            | Op::LocalGet(_)
            | Op::GlobalGet(_)
            | Op::I64Const(_)
            | Op::F32Const(_)
            | Op::F64Const(_)
            | Op::RefNull
            | Op::RefFunc(_) => {}
            _ => slots.0.clear(),
        }
    }
    written
}
