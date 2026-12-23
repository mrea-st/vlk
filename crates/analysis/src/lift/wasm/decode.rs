//! Decodes a function body and follows its operand stack and structured
//! control, so that each instruction knows the stack height it starts at
//! and where its branches go.

use vlk_loader::loader::wasm::{FuncType, Module, Reader, ValType};

use super::super::machine::Decoded;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BlockType {
    Empty,
    Value(ValType),
    Type(u32),
}

/// The immediates of an access to linear memory: the alignment, as a power
/// of two, and the offset added to the address.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Memory {
    pub align: u32,
    pub offset: u64,
}

#[derive(Debug, Clone, PartialEq)]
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
    Load(u8, Memory),
    Store(u8, Memory),
    MemorySize,
    MemoryGrow,
    I32Const(i32),
    I64Const(i64),
    F32Const(u32),
    F64Const(u64),
    /// An operation of the opcodes 0x45 to 0xc4, none with an immediate.
    Numeric(u8),
    /// An operation after the 0xfc prefix, with its immediates.
    Prefixed(u32, Vec<u32>),
    RefNull,
    RefIsNull,
    RefFunc(u32),
}

/// Where a branch goes, and the values it carries there: from each stack
/// slot to another, with the value's width.
#[derive(Debug, Clone, PartialEq)]
pub struct Target {
    pub address: u64,
    pub moves: Vec<(u32, u32, u8)>,
}

#[derive(Debug, Clone)]
pub struct Instruction {
    pub op: Op,
    /// The operand stack height before the instruction.
    pub height: u32,
    /// Whether the instruction can run: code after a branch out, up to the
    /// end of its block, cannot.
    pub live: bool,
    /// Whether a branch lands on the instruction.
    pub label: bool,
    /// The width of the value a local, global or select moves.
    pub width: u8,
    /// Where `br`, `br_if`, `if` and `else` go; for `br_table`, each case
    /// and then the default. A branch out of the function, and the `end` of
    /// its body, go to `u64::MAX`.
    pub targets: Vec<Target>,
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

/// The binary operations among the numeric opcodes; the others take one
/// operand.
#[must_use]
pub fn binary(opcode: u8) -> bool {
    matches!(
        opcode,
        0x46..=0x4f | 0x51..=0x66 | 0x6a..=0x78 | 0x7c..=0x8a | 0x92..=0x98 | 0xa0..=0xa6
    )
}

/// The type a numeric operation gives.
fn numeric_result(opcode: u8) -> ValType {
    match opcode {
        0x45..=0x78 | 0xa7..=0xab | 0xbc | 0xc0 | 0xc1 => ValType::I32,
        0x79..=0x8a | 0xac..=0xb1 | 0xbd | 0xc2..=0xc4 => ValType::I64,
        0x8b..=0x98 | 0xb2..=0xb6 | 0xbe => ValType::F32,
        _ => ValType::F64,
    }
}

/// The type a load gives or a store takes.
#[must_use]
pub fn memory_type(opcode: u8) -> ValType {
    match opcode {
        0x28 | 0x2c..=0x2f | 0x36 | 0x3a | 0x3b => ValType::I32,
        0x2a | 0x38 => ValType::F32,
        0x2b | 0x39 => ValType::F64,
        _ => ValType::I64,
    }
}

fn memory(reader: &mut Reader<'_>) -> Option<Memory> {
    let align = reader.u32()?;
    // A flag in the alignment names a memory other than the first.
    if align & 0x40 != 0 {
        return None;
    }
    Some(Memory {
        align,
        offset: reader.unsigned(32)?,
    })
}

fn block_type(reader: &mut Reader<'_>) -> Option<BlockType> {
    let at = reader.at;
    match reader.byte()? {
        0x40 => Some(BlockType::Empty),
        byte => {
            reader.at = at;
            if let Some(ty) = reader.val_type() {
                return Some(BlockType::Value(ty));
            }
            reader.at = at;
            reader
                .signed(33)
                .and_then(|index| u32::try_from(index).ok())
                .map(BlockType::Type)
                .filter(|_| byte & 0x40 == 0)
        }
    }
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
            let mut labels = Vec::new();
            for _ in 0..count {
                labels.push(reader.u32()?);
            }
            Op::BrTable(labels, reader.u32()?)
        }
        0x0f => Op::Return,
        0x10 => Op::Call(reader.u32()?),
        0x11 => {
            let ty = reader.u32()?;
            Op::CallIndirect(ty, reader.u32()?)
        }
        0x12 => Op::ReturnCall(reader.u32()?),
        0x13 => {
            let ty = reader.u32()?;
            Op::ReturnCallIndirect(ty, reader.u32()?)
        }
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
        0x28..=0x35 => Op::Load(opcode, memory(reader)?),
        0x36..=0x3e => Op::Store(opcode, memory(reader)?),
        0x3f | 0x40 => {
            if reader.byte()? != 0 {
                return None;
            }
            if opcode == 0x3f {
                Op::MemorySize
            } else {
                Op::MemoryGrow
            }
        }
        0x41 => Op::I32Const(i32::try_from(reader.signed(32)?).ok()?),
        0x42 => Op::I64Const(reader.signed(64)?),
        0x43 => Op::F32Const(u32::from_le_bytes(reader.take(4)?.try_into().ok()?)),
        0x44 => Op::F64Const(u64::from_le_bytes(reader.take(8)?.try_into().ok()?)),
        0x45..=0xc4 => Op::Numeric(opcode),
        0xd0 => {
            reader.byte()?;
            Op::RefNull
        }
        0xd1 => Op::RefIsNull,
        0xd2 => Op::RefFunc(reader.u32()?),
        0xfc => {
            let sub = reader.u32()?;
            let count = match sub {
                0..=7 => 0,
                9 | 11 | 13 | 15..=17 => 1,
                8 | 10 | 12 | 14 => 2,
                _ => return None,
            };
            let mut immediates = Vec::new();
            for _ in 0..count {
                immediates.push(reader.u32()?);
            }
            let memories = match sub {
                8 => &immediates[1..],
                10 | 11 => &immediates[..],
                _ => &[],
            };
            if memories.iter().any(|memory| *memory != 0) {
                return None;
            }
            Op::Prefixed(sub, immediates)
        }
        _ => return None,
    })
}

/// The type of each value a prefixed operation pushes, and the count it pops.
fn prefixed_effect(sub: u32) -> (usize, Option<ValType>) {
    match sub {
        0..=7 => (1, Some(if sub < 4 { ValType::I32 } else { ValType::I64 })),
        8 | 10 | 11 | 12 | 14 | 17 => (3, None),
        9 | 13 => (0, None),
        15 => (2, Some(ValType::I32)),
        _ => (0, Some(ValType::I32)),
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Function,
    Block,
    Loop,
    If,
}

struct Frame {
    kind: Kind,
    params: Vec<ValType>,
    results: Vec<ValType>,
    /// The stack height below the block's parameters.
    height: usize,
    /// Where a branch to the block goes: its `end`, or for a loop its start.
    target: u64,
    /// Whether the code that ends the block, or follows the `else`, can run.
    live: bool,
    /// Whether the code before the block began could run.
    outer_live: bool,
    /// The `if`'s instruction, until its `else` or `end`.
    open_if: Option<usize>,
}

impl Frame {
    fn label_types(&self) -> &[ValType] {
        if self.kind == Kind::Loop {
            &self.params
        } else {
            &self.results
        }
    }
}

/// Whether the transfer registers hold every parameter and result of `ty`.
fn transferable(ty: &FuncType) -> Result<(), String> {
    if ty.params.len().max(ty.results.len()) > usize::from(vlk_arch::arch::wasm::TRANSFER) {
        return Err("more parameters or results than registers".to_owned());
    }
    if ty
        .params
        .iter()
        .chain(&ty.results)
        .any(|ty| *ty == ValType::V128)
    {
        return Err("vector values are not supported".to_owned());
    }
    Ok(())
}

fn signature(module: &Module, ty: BlockType) -> Option<(Vec<ValType>, Vec<ValType>)> {
    Some(match ty {
        BlockType::Empty => (Vec::new(), Vec::new()),
        BlockType::Value(ty) => (Vec::new(), vec![ty]),
        BlockType::Type(index) => {
            let ty = module.types.get(index as usize)?;
            (ty.params.clone(), ty.results.clone())
        }
    })
}

/// The locals a body declares after its parameters, and where its code
/// starts.
pub fn locals(reader: &mut Reader<'_>, params: &[ValType]) -> Option<Vec<ValType>> {
    let mut locals = params.to_vec();
    for _ in 0..reader.u32()? {
        let count = reader.u32()?;
        let ty = reader.val_type().filter(|ty| *ty != ValType::V128)?;
        if locals.len() + count as usize > usize::from(LOCAL_LIMIT) {
            return None;
        }
        locals.extend(std::iter::repeat_n(ty, count as usize));
    }
    Some(locals)
}

/// How many locals and stack slots a function may have, together: each is
/// a register below the end of those a function may name.
const LOCAL_LIMIT: u16 = vlk_arch::arch::wasm::LOCAL_END - vlk_arch::arch::wasm::LOCAL0;

/// The instructions of the function whose entry in the code section is at
/// `addr`, with the reason decoding stopped early, if it did.
pub(in crate::lift) fn decode(
    module: &Module,
    bytes: &[u8],
    addr: u64,
) -> (Vec<Decoded<Instruction>>, Option<String>) {
    let mut decoded = Vec::new();
    let stop = decode_into(module, bytes, addr, &mut decoded).err();
    (decoded, stop)
}

fn decode_into(
    module: &Module,
    bytes: &[u8],
    addr: u64,
    decoded: &mut Vec<Decoded<Instruction>>,
) -> Result<(), String> {
    let Some(ty) = module.type_at(addr) else {
        return Err("no function type".to_owned());
    };
    transferable(ty)?;
    let FuncType { params, results } = ty.clone();
    let mut reader = Reader::new(bytes, 0);
    let header = (|| {
        let length = reader.u32()? as usize;
        let end = reader.at.checked_add(length)?;
        let locals = locals(&mut reader, &params)?;
        Some((end, locals))
    })();
    let Some((end, locals)) = header else {
        return Err("malformed locals".to_owned());
    };
    if end > bytes.len() {
        return Err("a body past the code section".to_owned());
    }
    let reader_end = end;
    let mut reader = Reader::new(&bytes[..reader_end], reader.at);
    let pc = |at: usize| addr + at as u64;
    let local_types = locals.clone();
    decoded.push(Decoded {
        pc: addr,
        next: pc(reader.at),
        instruction: Instruction {
            op: Op::Entry {
                params: params.len(),
                locals,
            },
            height: 0,
            live: true,
            label: false,
            width: 0,
            targets: Vec::new(),
            next: pc(reader.at),
            whole: Whole::No,
        },
    });
    // The instructions first, then their stack heights and targets, as a
    // branch may go to an `end` further on.
    let mut ops = Vec::new();
    let mut ends = Vec::new();
    let mut open = Vec::new();
    let mut elses = rustc_hash::FxHashMap::default();
    while !reader.done() {
        let at = reader.at;
        let Some(op) = operation(&mut reader) else {
            return Err(format!("an instruction at 0x{:x} does not decode", pc(at)));
        };
        let index = ops.len();
        match op {
            Op::Block(_) | Op::Loop(_) | Op::If(_) => open.push(index),
            Op::Else => {
                if let Some(&start) = open.last() {
                    elses.insert(start, index);
                }
            }
            Op::End => match open.pop() {
                Some(start) => ends.push((start, index)),
                None => {
                    ops.push((at, reader.at, op));
                    break;
                }
            },
            _ => {}
        }
        ops.push((at, reader.at, op));
    }
    if !open.is_empty() || ops.last().is_none_or(|(.., op)| *op != Op::End) || !reader.done() {
        return Err("the blocks do not nest".to_owned());
    }
    let end_of: rustc_hash::FxHashMap<usize, usize> = ends.into_iter().collect();
    let address = |index: usize| pc(ops[index].0);

    let mut stack: Vec<ValType> = Vec::new();
    let mut frames = vec![Frame {
        kind: Kind::Function,
        params: Vec::new(),
        results,
        height: 0,
        target: address(ops.len() - 1),
        live: true,
        outer_live: true,
        open_if: None,
    }];
    let mut live = true;
    let first = decoded.len();
    let mut labels = rustc_hash::FxHashSet::default();
    let fail = |at: u64, what: &str| format!("{what} at 0x{at:x}");
    for (index, (at, next, op)) in ops.iter().enumerate() {
        let at_pc = pc(*at);
        let height = stack.len();
        let mut width = 0;
        let mut targets = Vec::new();
        let was_live = live;
        // The values below the innermost block are not its own.
        let floor = frames.last().map_or(0, |frame| frame.height);
        let top = |stack: &[ValType], count: usize| {
            stack
                .len()
                .checked_sub(count)
                .filter(|from| *from >= floor)
                .ok_or_else(|| fail(at_pc, "an empty stack"))
        };
        let pop = |stack: &mut Vec<ValType>, count: usize| -> Result<Vec<ValType>, String> {
            let from = top(stack, count)?;
            Ok(stack.split_off(from))
        };
        // A block ends with its results on the stack and nothing else.
        let closed = |frame: &Frame, stack: &[ValType]| {
            if stack.len() == frame.height + frame.results.len() {
                Ok(())
            } else {
                Err(fail(at_pc, "a block that does not leave its results"))
            }
        };
        // A branch's target, carrying the values on top of the stack.
        let branch = |frames: &[Frame], stack: &[ValType], depth: u32| -> Result<Target, String> {
            let frame = frames
                .len()
                .checked_sub(1 + depth as usize)
                .map(|index| &frames[index])
                .ok_or_else(|| fail(at_pc, "a branch out of range"))?;
            let carried = frame.label_types();
            let from = top(stack, carried.len())?;
            let moves = carried
                .iter()
                .enumerate()
                .filter(|(position, _)| from + position != frame.height + position)
                .map(|(position, ty)| {
                    (
                        (from + position) as u32,
                        (frame.height + position) as u32,
                        ty.bits(),
                    )
                })
                .collect();
            let address = if frame.kind == Kind::Function {
                u64::MAX
            } else {
                frame.target
            };
            Ok(Target { address, moves })
        };
        match op {
            Op::Block(ty) | Op::Loop(ty) | Op::If(ty) => {
                let Some((params, results)) = signature(module, *ty) else {
                    return Err(fail(at_pc, "an unknown block type"));
                };
                let kind = match op {
                    Op::Block(_) => Kind::Block,
                    Op::Loop(_) => Kind::Loop,
                    _ => Kind::If,
                };
                if live && kind == Kind::If {
                    pop(&mut stack, 1)?;
                }
                let below = if live {
                    top(&stack, params.len())?
                } else {
                    stack.len()
                };
                let end = end_of[&index];
                let target = if kind == Kind::Loop {
                    at_pc
                } else {
                    address(end)
                };
                if kind == Kind::If && live {
                    // Not taken, the `if` goes past its `else`, or to its
                    // `end`.
                    let skip = elses.get(&index).map_or(address(end), |at| pc(ops[*at].1));
                    labels.insert(skip);
                    targets.push(Target {
                        address: skip,
                        moves: Vec::new(),
                    });
                }
                frames.push(Frame {
                    kind,
                    params,
                    results,
                    height: below,
                    target,
                    live: false,
                    outer_live: live,
                    open_if: (kind == Kind::If).then_some(decoded.len()),
                });
            }
            Op::Else => {
                let Some(frame) = frames.last_mut() else {
                    return Err(fail(at_pc, "an else outside a block"));
                };
                if live {
                    closed(frame, &stack)?;
                    frame.live = true;
                    targets.push(Target {
                        address: frame.target,
                        moves: Vec::new(),
                    });
                    labels.insert(frame.target);
                }
                frame.open_if = None;
                stack.truncate(frame.height);
                stack.extend(&frame.params);
                live = frame.outer_live;
            }
            Op::End => {
                let Some(frame) = frames.pop() else {
                    return Err(fail(at_pc, "an end outside a block"));
                };
                // An `if` without `else` goes on past its `end` when not
                // taken.
                if live {
                    closed(&frame, &stack)?;
                }
                let skipped = frame.open_if.is_some() && frame.outer_live;
                if skipped && frame.params != frame.results {
                    return Err(fail(at_pc, "an if that needs an else"));
                }
                let reached = live || frame.live || skipped;
                stack.truncate(frame.height);
                stack.extend(&frame.results);
                if frame.kind == Kind::Function && reached {
                    targets.push(Target {
                        address: u64::MAX,
                        moves: Vec::new(),
                    });
                }
                live = reached;
            }
            Op::Br(depth) | Op::BrIf(depth) if live => {
                if matches!(op, Op::BrIf(_)) {
                    pop(&mut stack, 1)?;
                }
                let target = branch(&frames, &stack, *depth)?;
                reach(&mut frames, *depth, &mut labels, &target);
                targets.push(target);
                if matches!(op, Op::Br(_)) {
                    live = false;
                }
            }
            Op::BrTable(cases, default) if live => {
                pop(&mut stack, 1)?;
                for depth in cases.iter().chain([default]) {
                    let target = branch(&frames, &stack, *depth)?;
                    reach(&mut frames, *depth, &mut labels, &target);
                    targets.push(target);
                }
                live = false;
            }
            Op::Return if live => {
                top(&stack, frames[0].results.len())?;
                live = false;
            }
            Op::Unreachable if live => live = false,
            Op::Call(function) | Op::ReturnCall(function) if live => {
                let Some(ty) = module.function_type(*function) else {
                    return Err(fail(at_pc, "a call of an unknown function"));
                };
                transferable(ty).map_err(|what| fail(at_pc, &what))?;
                pop(&mut stack, ty.params.len())?;
                stack.extend(&ty.results);
                if matches!(op, Op::ReturnCall(_)) {
                    live = false;
                }
            }
            Op::CallIndirect(ty, table) | Op::ReturnCallIndirect(ty, table) if live => {
                let Some(ty) = module.types.get(*ty as usize) else {
                    return Err(fail(at_pc, "an unknown type"));
                };
                if *table as usize >= module.tables {
                    return Err(fail(at_pc, "an unknown table"));
                }
                transferable(ty).map_err(|what| fail(at_pc, &what))?;
                pop(&mut stack, ty.params.len() + 1)?;
                stack.extend(&ty.results);
                if matches!(op, Op::ReturnCallIndirect(..)) {
                    live = false;
                }
            }
            Op::Drop if live => {
                pop(&mut stack, 1)?;
            }
            Op::Select if live => {
                let operands = pop(&mut stack, 3)?;
                width = operands[0].bits();
                stack.push(operands[0]);
            }
            Op::LocalGet(local) | Op::LocalSet(local) | Op::LocalTee(local) if live => {
                let Some(ty) = local_types.get(*local as usize) else {
                    return Err(fail(at_pc, "an unknown local"));
                };
                width = ty.bits();
                if !matches!(op, Op::LocalGet(_)) {
                    pop(&mut stack, 1)?;
                }
                if !matches!(op, Op::LocalSet(_)) {
                    stack.push(*ty);
                }
            }
            Op::GlobalGet(global) | Op::GlobalSet(global) if live => {
                let Some(found) = module.globals.get(*global as usize) else {
                    return Err(fail(at_pc, "an unknown global"));
                };
                width = found.ty.bits();
                if matches!(op, Op::GlobalGet(_)) {
                    stack.push(found.ty);
                } else {
                    pop(&mut stack, 1)?;
                }
            }
            Op::Load(opcode, _) if live => {
                pop(&mut stack, 1)?;
                stack.push(memory_type(*opcode));
            }
            Op::Store(..) if live => {
                pop(&mut stack, 2)?;
            }
            Op::MemorySize if live => stack.push(ValType::I32),
            Op::MemoryGrow | Op::RefIsNull if live => {
                pop(&mut stack, 1)?;
                stack.push(ValType::I32);
            }
            Op::I32Const(_) if live => stack.push(ValType::I32),
            Op::I64Const(_) if live => stack.push(ValType::I64),
            Op::F32Const(_) if live => stack.push(ValType::F32),
            Op::F64Const(_) if live => stack.push(ValType::F64),
            Op::RefNull | Op::RefFunc(_) if live => stack.push(ValType::Ref),
            Op::Numeric(opcode) if live => {
                let count = if binary(*opcode) { 2 } else { 1 };
                pop(&mut stack, count)?;
                stack.push(numeric_result(*opcode));
            }
            Op::Prefixed(sub, _) if live => {
                let (count, result) = prefixed_effect(*sub);
                pop(&mut stack, count)?;
                stack.extend(result);
            }
            _ => {}
        }
        if stack.len() + local_types.len() > usize::from(LOCAL_LIMIT) {
            return Err(fail(at_pc, "more locals and stack slots than registers"));
        }
        decoded.push(Decoded {
            pc: at_pc,
            next: pc(*next),
            instruction: Instruction {
                op: op.clone(),
                height: height as u32,
                live: was_live,
                label: false,
                width,
                targets,
                next: pc(*next),
                whole: Whole::No,
            },
        });
    }
    for instruction in &mut decoded[first..] {
        instruction.instruction.label = labels.contains(&instruction.pc);
    }
    if let Some(global) = module.stack_pointer {
        stack_addresses(&mut decoded[first..], global, &local_types, params.len());
    }
    Ok(())
}

/// Whether `op` leaves a value on the stack; a call is left out.
fn pushes(op: &Op) -> bool {
    match op {
        Op::Drop
        | Op::LocalSet(_)
        | Op::GlobalSet(_)
        | Op::Store(..)
        | Op::Nop
        | Op::Unreachable
        | Op::Return
        | Op::Entry { .. } => false,
        Op::Prefixed(sub, _) => *sub < 8 || matches!(sub, 15 | 16),
        _ => true,
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Value {
    Other,
    Stack,
    Constant(i64),
}

/// Finds the values that are addresses in the stack: the stack pointer,
/// a constant away from one, and the locals that only ever hold one. Each
/// slot's value is followed only within straight-line code.
fn stack_addresses(
    decoded: &mut [Decoded<Instruction>],
    global: u32,
    locals: &[ValType],
    params: usize,
) {
    let mut held: rustc_hash::FxHashSet<u32> = (params..locals.len())
        .filter(|local| locals[*local] == ValType::I32)
        .map(|local| local as u32)
        .collect();
    loop {
        let mut slots: Vec<Value> = Vec::new();
        let mut dropped = false;
        for index in 0..decoded.len() {
            let after = decoded
                .get(index + 1)
                .map_or(0, |next| next.instruction.height as usize);
            let instruction = &mut decoded[index].instruction;
            instruction.whole = Whole::No;
            let h = instruction.height as usize;
            if !instruction.live {
                slots.clear();
                continue;
            }
            let at =
                |slots: &[Value], height: usize| slots.get(height).copied().unwrap_or(Value::Other);
            let mut result = Value::Other;
            match instruction.op {
                Op::GlobalGet(read) if read == global => {
                    instruction.whole = Whole::Yes;
                    result = Value::Stack;
                }
                Op::LocalGet(local) if held.contains(&local) => {
                    instruction.whole = Whole::Yes;
                    result = Value::Stack;
                }
                Op::GlobalSet(written)
                    if written == global && at(&slots, h - 1) == Value::Stack =>
                {
                    instruction.whole = Whole::Yes;
                }
                Op::LocalSet(local) | Op::LocalTee(local) if held.contains(&local) => {
                    if at(&slots, h - 1) == Value::Stack {
                        instruction.whole = Whole::Yes;
                    } else {
                        held.remove(&local);
                        dropped = true;
                    }
                    if matches!(instruction.op, Op::LocalTee(_)) {
                        result = at(&slots, h - 1);
                    }
                }
                Op::I32Const(value) => result = Value::Constant(i64::from(value)),
                Op::Numeric(opcode @ (0x6a | 0x6b)) => {
                    let base = h as u32 - 2;
                    match (at(&slots, h - 2), at(&slots, h - 1), opcode) {
                        (Value::Stack, Value::Constant(offset), _) => {
                            instruction.whole = Whole::Offset {
                                base,
                                offset: if opcode == 0x6a { offset } else { -offset },
                            };
                            result = Value::Stack;
                        }
                        (Value::Constant(offset), Value::Stack, 0x6a) => {
                            instruction.whole = Whole::Offset {
                                base: base + 1,
                                offset,
                            };
                            result = Value::Stack;
                        }
                        _ => {}
                    }
                }
                Op::Load(..) if at(&slots, h - 1) == Value::Stack => instruction.whole = Whole::Yes,
                Op::Store(..) if at(&slots, h - 2) == Value::Stack => {
                    instruction.whole = Whole::Yes
                }
                _ => {}
            }
            let control = matches!(
                instruction.op,
                Op::Block(_)
                    | Op::Loop(_)
                    | Op::If(_)
                    | Op::Else
                    | Op::End
                    | Op::Br(_)
                    | Op::BrIf(_)
                    | Op::BrTable(..)
            );
            if control {
                slots.clear();
                continue;
            }
            if matches!(instruction.op, Op::Call(_) | Op::CallIndirect(..)) {
                slots.clear();
            }
            slots.resize(after, Value::Other);
            slots.truncate(after);
            if pushes(&instruction.op)
                && let Some(top) = slots.last_mut()
            {
                *top = result;
            }
        }
        if !dropped {
            return;
        }
    }
}

/// Marks the block a branch leaves as reached at its end, and its target
/// as a label.
fn reach(
    frames: &mut [Frame],
    depth: u32,
    labels: &mut rustc_hash::FxHashSet<u64>,
    target: &Target,
) {
    let Some(index) = frames.len().checked_sub(1 + depth as usize) else {
        return;
    };
    let frame = &mut frames[index];
    if frame.kind != Kind::Loop {
        frame.live = true;
    }
    if frame.kind != Kind::Function {
        labels.insert(target.address);
    }
}
