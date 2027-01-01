//! The messages whose methods the program declares.

use std::sync::Arc;

use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::cfg::Cfg;
use vlk_ir::ir::visit::{for_each_expr_read, statement_writes_register};
use vlk_ir::ir::{Call, Expr, FunctionIr, Message, Stmt, StmtKind};
use vlk_loader::loader::Image;
use vlk_types::types::{
    AbiLocation, AbiPiece, CType, Convention, DeclaredSignature, Passing, RegisterClass,
    SignatureAbi, Structure, ValueAbi,
};

use super::Analysis;
use super::call_arguments::DeclaredCall;
use crate::observer::PointerArguments;

/// The messages that pass and return what the methods of the program with their selector
/// declare. The receiver may have another method: one whose call does not fit the declaration
/// is left out, and so is one that takes and returns only integers and pointers in registers,
/// for which the selector tells enough.
pub(super) fn declared(ir: &FunctionIr, image: &Image) -> Vec<DeclaredCall> {
    let mut found = Vec::new();
    for (block, body) in ir.code.blocks.iter().enumerate() {
        for (position, stmt) in body.stmts.iter().enumerate() {
            found.extend(declared_at(ir, image, (block, position), stmt));
        }
    }
    found
}

/// What the methods of the program with the selector of `message` return.
pub(super) fn result_type(image: &Image, message: Message) -> Option<CType> {
    let selector = image.objc_selectors.get(&message.selector?)?;
    let (types, _) = image.selector_types(selector)?;
    crate::conventions::declared::result_type(&types)
}

fn declared_at(
    ir: &FunctionIr,
    image: &Image,
    (block, position): (usize, usize),
    stmt: &Stmt,
) -> Option<DeclaredCall> {
    let call = stmt.call()?;
    let at = (stmt.at).filter(|at| !ir.calls.pointer_calls.contains_key(at))?;
    let message = call.message?;
    let selector = image.objc_selectors.get(&message.selector?)?;
    let (types, unit) = image.selector_types(selector)?;
    let declaration = crate::conventions::declared::callee_declaration(&types);
    let word = |ty: &CType| *ty == CType::Void || ty.is_pointer() || ty.integer().is_some();
    let abi = declaration.abi.as_ref().ok()?;
    if word(&declaration.ret)
        && declaration.params.iter().all(|(_, ty)| word(ty))
        && !abi.arguments.iter().any(on_stack)
    {
        return None;
    }
    let in_memory = (abi.result.as_ref())
        .is_some_and(|result| matches!(result.passing, Passing::Indirect { .. }));
    let first = in_memory && call.convention.indirect_result().is_none();
    if abi.convention != call.convention
        || first != message.returns_in_memory
        || !fits(ir, (block, position), abi)
    {
        return None;
    }
    let composite = super::abi::pointed_composite(&types, &unit);
    let aggregate = crate::conventions::declared::has_aggregate(&types);
    if aggregate && composite.is_none() {
        return None;
    }
    let signature = composite.as_ref().unwrap_or(&declaration);
    let none = |_: &[Expr]| Vec::new();
    let values = super::composites::passed(
        image,
        call.kind,
        call.convention,
        signature.abi.as_ref().ok()?,
        none,
    )?;
    let function = CType::Function {
        params: declaration
            .params
            .iter()
            .map(|(_, ty)| ty.clone())
            .collect(),
        ret: Box::new(declaration.ret.clone()),
        variadic: false,
        convention: Convention::Cdecl,
    };
    Some(DeclaredCall {
        block,
        position,
        at,
        function,
        passed: Some((
            composite,
            PointerArguments {
                values,
                convention: call.convention,
                renamed: false,
            },
        )),
        unit,
    })
}

/// Declares each message of `analysis` that leaves its result in memory, and whose methods
/// nothing declares, to return a structure that fills the place it is given. C has no other
/// way to pass the address where the callee takes it.
pub(super) fn return_structures(analysis: &mut Arc<Analysis>) {
    let ir = &analysis.ir;
    let Some(register) = ir.declaration.convention.indirect_result() else {
        return;
    };
    let stmts = ir.code.blocks.iter().flat_map(|block| &block.stmts);
    let undeclared = stmts.filter(|stmt| {
        stmt.call().is_some_and(|call| call.message.is_some())
            && ir.passes_result_address(stmt)
            && ir.called_composite(stmt).is_none()
    });
    let mut frame = None;
    let returned = undeclared.filter_map(|stmt| {
        let at = stmt.at?;
        let frame = frame.get_or_insert_with(|| vlk_ir::ir::frame::Frame::of(ir));
        let room = super::indirect_result::result_room(ir, frame, &|other| other.at == Some(at))?;
        // A smaller structure is returned in registers.
        let size = room - room % WORD;
        (size > 2 * WORD).then_some((at, signature(ir, stmt, register, size)?, size))
    });
    let returned: Vec<_> = returned.collect();
    if returned.is_empty() {
        return;
    }
    let ir = &mut Arc::make_mut(analysis).ir;
    for (at, signature, size) in returned {
        let name = result_name(size);
        if !(ir.types.structures.iter()).any(|structure| structure.name == name) {
            ir.types.structures.push(Structure {
                name,
                fields: (0..size / WORD)
                    .map(|index| (index * WORD, CType::U64))
                    .collect(),
                size: Some(size),
                elements: Vec::new(),
                names: Default::default(),
            });
        }
        let function = CType::Function {
            params: (signature.params.iter())
                .map(|(_, ty)| ty.clone())
                .collect(),
            ret: Box::new(signature.ret.clone()),
            variadic: false,
            convention: Convention::Cdecl,
        };
        ir.calls.pointer_calls.insert(at, function);
        ir.calls.pointer_signatures.insert(at, signature);
    }
}

/// Settles how many arguments the messages of `analysis` pass that take objects up to a null:
/// the code shows one in the last place it fills.
pub(super) fn end_lists(analysis: &mut Arc<Analysis>, image: &Image) {
    let ended = |call: &Call| {
        let list = call.message.and_then(|message| {
            let selector = image.objc_selectors.get(&message.selector?)?;
            let first = message.selector_position() + 1;
            let takes_list = vlk_prototypes::prototypes::optional::objects_up_to_null(selector);
            call.args.as_ref()?.get(first..).filter(|_| takes_list)
        });
        let null = |value: &Expr| matches!(value, Expr::Const(0, _));
        call.undecided
            && list.is_some_and(|list| {
                (list.iter().position(null)).is_some_and(|last| last + 1 == list.len())
            })
    };
    let mut calls = (analysis.ir.code.blocks.iter())
        .flat_map(|block| &block.stmts)
        .filter_map(Stmt::call);
    if !calls.any(ended) {
        return;
    }
    let blocks = &mut Arc::make_mut(analysis).ir.code.blocks;
    for stmt in blocks.iter_mut().flat_map(|block| &mut block.stmts) {
        if let Some(call) = stmt.call_mut()
            && ended(call)
        {
            call.undecided = false;
        }
    }
}

/// The size of a register, as the only convention with a register for the address of a result
/// has it.
const WORD: u64 = 8;

fn result_name(size: u64) -> String {
    format!("vlk_result_{size:x}")
}

/// The declaration of the function that the message `stmt` goes to: it takes what the call
/// passes, and leaves `size` bytes where `register` points.
fn signature(
    ir: &FunctionIr,
    stmt: &Stmt,
    register: RegisterIndex,
    size: u64,
) -> Option<DeclaredSignature> {
    let call = stmt.call()?;
    let doubles = ir.calls.double_arguments.get(&stmt.at?);
    let (_, passed) = call.args.as_ref()?.split_last()?;
    let mut integers = call.convention.arguments().iter();
    let mut floats = call.convention.float_arguments().iter();
    let mut params = Vec::new();
    let mut arguments = Vec::new();
    for position in 0..passed.len() {
        let float = doubles.is_some_and(|doubles| doubles.contains(&position));
        let (ty, register, class) = if float {
            let ty = CType::Named("double".to_owned());
            (ty, floats.next()?, RegisterClass::Simd)
        } else {
            (CType::U64, integers.next()?, RegisterClass::Integer)
        };
        params.push((String::new(), ty));
        arguments.push(ValueAbi {
            aggregate: false,
            size: WORD,
            alignment: WORD,
            defined_bits: vec![(0, 64)],
            passing: Passing::Direct(vec![AbiPiece {
                low: 0,
                copy: None,
                location: AbiLocation::Register(*register),
                object_offset: 0,
                bytes: 8,
                class: Some(class),
            }]),
        });
    }
    Some(DeclaredSignature {
        params,
        ret: CType::Named(format!("struct {}", result_name(size))),
        variadic: false,
        abi: Ok(SignatureAbi {
            convention: call.convention,
            arguments,
            result: Some(ValueAbi {
                aggregate: true,
                size,
                alignment: WORD,
                defined_bits: vec![(0, size * 8)],
                passing: Passing::Indirect {
                    pointer: AbiLocation::Register(register),
                    returned_pointer: None,
                },
            }),
        }),
    })
}

/// Whether the call at `at` sets no other argument register than those `abi` names, and no
/// other result register is read after it.
fn fits(ir: &FunctionIr, (block, position): (usize, usize), abi: &SignatureAbi) -> bool {
    let convention = abi.convention;
    let passed = abi.arguments.iter().flat_map(registers);
    let passed: Vec<RegisterIndex> = passed.collect();
    let returned: Vec<RegisterIndex> = abi.result.iter().flat_map(registers).collect();
    let results = [convention.results(), convention.float_arguments()];
    let mut others = (results.into_iter())
        .filter_map(|registers| registers.first().copied())
        .filter(|register| !returned.contains(register));
    let arguments = convention.arguments().iter();
    let arguments = arguments.chain(convention.float_arguments());
    let mut unnamed = arguments.filter(|register| !passed.contains(register));
    let before = &ir.code.blocks[block].stmts[..position];
    !unnamed.any(|register| set_for_call(before, *register))
        && !others.any(|register| read_after(ir, (block, position), register))
}

/// Whether some of `value`, or its address, is on the stack.
fn on_stack(value: &ValueAbi) -> bool {
    match &value.passing {
        Passing::Direct(pieces) => {
            (pieces.iter()).any(|piece| matches!(piece.location, AbiLocation::Stack(_)))
        }
        Passing::Indirect { pointer, .. } => matches!(pointer, AbiLocation::Stack(_)),
    }
}

/// The registers `value` is in, or its address.
fn registers(value: &ValueAbi) -> Vec<RegisterIndex> {
    match &value.passing {
        Passing::Direct(pieces) => pieces
            .iter()
            .filter_map(|piece| match piece.location {
                AbiLocation::Register(register) => Some(register),
                AbiLocation::Stack(_) => None,
            })
            .collect(),
        Passing::Indirect {
            pointer,
            returned_pointer,
            ..
        } => {
            let pointer = match pointer {
                AbiLocation::Register(register) => Some(*register),
                AbiLocation::Stack(_) => None,
            };
            pointer.into_iter().chain(*returned_pointer).collect()
        }
    }
}

fn reads(stmt: &Stmt, register: RegisterIndex) -> bool {
    let mut found = false;
    for operand in stmt.operands() {
        for_each_expr_read(operand, &mut |read| found |= read == register);
    }
    found
}

/// Whether the last of `before` that has to do with `register` sets it.
fn set_for_call(before: &[Stmt], register: RegisterIndex) -> bool {
    for stmt in before.iter().rev() {
        if stmt.call().is_some() || reads(stmt, register) {
            return false;
        }
        if statement_writes_register(stmt, register) {
            return matches!(stmt.kind, StmtKind::Assign { .. });
        }
    }
    false
}

/// Whether some way from the call at `at` reads `register` before another value is in it. A
/// return names the register of the result whether or not there is one.
fn read_after(ir: &FunctionIr, (block, position): (usize, usize), register: RegisterIndex) -> bool {
    let blocks = &ir.code.blocks;
    let mut cfg = None;
    let mut seen = vec![false; blocks.len()];
    let mut pending = vec![(block, position + 1)];
    while let Some((block, start)) = pending.pop() {
        let mut ended = false;
        for stmt in &blocks[block].stmts[start..] {
            if matches!(stmt.kind, StmtKind::Ret { .. }) {
                ended = true;
                break;
            }
            if reads(stmt, register) {
                return true;
            }
            if statement_writes_register(stmt, register) {
                ended = true;
                break;
            }
        }
        if ended {
            continue;
        }
        let cfg = cfg.get_or_insert_with(|| Cfg::of(ir));
        for &next in &cfg.successors[block] {
            if !std::mem::replace(&mut seen[next], true) {
                pending.push((next, 0));
            }
        }
    }
    false
}
