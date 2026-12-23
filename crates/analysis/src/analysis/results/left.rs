//! What a call of a function leaves in the return register, as its lifted body tells
//! before any pass runs.

use vlk_arch::arch::RETURN;
use vlk_ir::ir::visit::statement_writes_register;
use vlk_ir::ir::{BinOp, Block, Call, Expr, FunctionIr, Operation, Stmt, StmtKind};
use vlk_loader::loader::{Function, Image};
use vlk_program::program::{Program, Returned, Summary};
use vlk_types::types::{CType, Param};

use crate::analysis::signature::Signature;
use crate::lift::pairs32;

/// What a function returns by its own code, and what it takes from its callees.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Left {
    own: Returned,
    /// The functions whose results it returns: a call of it leaves the join of all.
    passed_on: Vec<u64>,
    /// The functions it returns a result of only on some paths: where one returns
    /// nothing, neither does it.
    sometimes: Vec<u64>,
}

impl Left {
    fn own(own: Returned) -> Self {
        Self {
            own,
            passed_on: Vec::new(),
            sometimes: Vec::new(),
        }
    }

    pub fn joined(&self, word: u8, callee: impl Fn(u64) -> Returned) -> Returned {
        if self
            .sometimes
            .iter()
            .any(|target| callee(*target) == Returned::Nothing)
        {
            return Returned::Nothing;
        }
        self.passed_on
            .iter()
            .fold(self.own, |found, target| found.join(callee(*target), word))
    }
}

pub(crate) fn of_type(ty: &CType) -> Returned {
    match ty {
        CType::Void => Returned::Nothing,
        CType::Int { bytes, .. } => Returned::Integer(*bytes),
        ty if ty.is_pointer() => Returned::Pointer,
        _ => Returned::Unknown,
    }
}

/// The type something outside the body gives the function's result.
fn stated(program: &Program, addr: u64) -> Option<CType> {
    let image = program.image();
    if let Some(prototype) = crate::analysis::runtime::declaration(program, addr) {
        return Some(prototype.ret.clone());
    }
    if let Ok(Some(declaration)) = crate::analysis::calls::declaration(image, addr) {
        return Some(declaration.signature.ret.clone());
    }
    vlk_loader::loader::dwarf::function_types(image, addr)
        .and_then(|types| types.ret.clone())
        .or_else(|| pairs32::types(program, addr).map(|(_, ret)| ret))
}

/// What reaches the return register at a return.
enum Source<'a> {
    Value(&'a Expr),
    Call(&'a Stmt),
    Entry,
    Other,
}

/// What each return returns: its own value, or what the last writes of the return
/// register before it leave, on every path to it.
fn sources(blocks: &[Block]) -> Vec<Source<'_>> {
    let cfg = vlk_ir::ir::cfg::Cfg::normal(blocks);
    let mut found = Vec::new();
    let mut pending = Vec::new();
    for (index, block) in blocks.iter().enumerate() {
        if let Some(Stmt {
            kind: StmtKind::Ret { value, .. },
            ..
        }) = block.stmts.last()
        {
            match value {
                Expr::Reg { index: RETURN, .. } => pending.push((index, block.stmts.len() - 1)),
                value => found.push(Source::Value(value)),
            }
        }
    }
    let mut seen = vec![false; blocks.len()];
    while let Some((index, end)) = pending.pop() {
        let written = blocks[index].stmts[..end]
            .iter()
            .rev()
            .find(|stmt| statement_writes_register(stmt, RETURN));
        match written {
            Some(Stmt {
                kind: StmtKind::Assign { value, .. },
                ..
            }) => found.push(Source::Value(value)),
            Some(
                call @ Stmt {
                    kind: StmtKind::Call(_),
                    ..
                },
            ) => found.push(Source::Call(call)),
            Some(_) => found.push(Source::Other),
            None => {
                if index == 0 {
                    found.push(Source::Entry);
                }
                for &previous in &cfg.predecessors[index] {
                    if !std::mem::replace(&mut seen[previous], true) {
                        pending.push((previous, blocks[previous].stmts.len()));
                    }
                }
            }
        }
    }
    found
}

/// The width of the low part every value replaces in the register, whose rest is then
/// whatever it held.
fn partial<'a>(values: impl Iterator<Item = &'a Expr>) -> Option<u8> {
    let mut width = None;
    for value in values {
        let Expr::Bin {
            op: BinOp::Or, lhs, ..
        } = value
        else {
            return None;
        };
        let bytes = match lhs.as_ref() {
            Expr::Bin {
                op: BinOp::And,
                lhs: kept,
                rhs,
                ..
            } if matches!(kept.as_ref(), Expr::Reg { index: RETURN, .. }) => match rhs.as_ref() {
                Expr::Const(0xffff_ffff_ffff_ff00, _) => 1,
                Expr::Const(0xffff_ffff_ffff_0000, _) => 2,
                _ => return None,
            },
            _ => return None,
        };
        if width.replace(bytes).is_some_and(|known| known != bytes) {
            return None;
        }
    }
    width
}

fn may_be_pointer(value: &Expr, frame: [u16; 2]) -> bool {
    match value {
        Expr::Reg { .. } | Expr::Const(0, _) => true,
        Expr::Select { then, els, .. } => may_be_pointer(then, frame) && may_be_pointer(els, frame),
        Expr::Load { addr, .. } => matches!(
            vlk_ir::ir::memory::split_offset(addr).0,
            Expr::Reg { index, .. } if frame.contains(index)
        ),
        _ => false,
    }
}

/// Whether `value` is a constant below 2³¹ that names no place in `image`, or a choice of
/// such ones.
fn small_number(image: &Image, value: &Expr) -> bool {
    match value {
        Expr::Const(0..=0x7fff_ffff, _) => value
            .place()
            .is_none_or(|place| image.section_at(place).is_none()),
        Expr::Select { then, els, .. } => small_number(image, then) && small_number(image, els),
        _ => false,
    }
}

/// Whether the function returns one of its pointer parameters or what a library function
/// declared to return a pointer gave it.
fn returns_pointer(
    program: &Program,
    function: &Function,
    blocks: &[Block],
    params: &[Param],
) -> bool {
    let image = program.image();
    let convention = crate::lift::convention_of(program, function.addr);
    let mut ir = FunctionIr::new(image.isa, convention, blocks.to_vec());
    ir.ret_type = CType::int(vlk_arch::arch::pointer_bytes(image.isa), false);
    ir.big_endian = image.byte_order() == Some(object::Endianness::Big);
    ir.params = params.to_vec();
    crate::passes::memory::promote_frame_slots(&mut ir);
    crate::analysis::typing::apply_pointer_return_with(&mut ir, &|stmt| {
        vlk_prototypes::prototypes::called(image, stmt)
    });
    ir.ret_type.is_pointer()
}

/// What the function at `function`, lifted as `blocks`, leaves in the return register.
/// `summary` is the rest of what is known of it, and `typed` gives its parameters with
/// the types the body shows, which `signature` may lack.
pub(crate) fn left(
    program: &Program,
    function: &Function,
    blocks: &[Block],
    signature: &Signature,
    typed: impl FnOnce() -> Vec<Param>,
    summary: &Summary,
) -> Left {
    let image = program.image();
    if let Some(ty) = stated(program, function.addr) {
        return Left::own(of_type(&ty));
    }
    if summary.float_return != 0
        || summary.indirect_result
        || !signature.stack_results.is_empty()
        || function.is_import_stub()
    {
        return Left::own(Returned::Unknown);
    }
    let sources = sources(blocks);
    if sources.is_empty() {
        return Left::own(Returned::Never);
    }
    let takes_first = crate::lift::convention_of(program, function.addr)
        .arguments()
        .contains(&RETURN);
    let unset = sources.iter().any(|source| match source {
        Source::Entry => !takes_first,
        Source::Value(Expr::Apply {
            op: Operation::Undefined,
            ..
        }) => true,
        _ => false,
    });
    let calls: Option<Vec<&Stmt>> = sources
        .iter()
        .map(|source| match source {
            Source::Call(call) => Some(*call),
            _ => None,
        })
        .collect();
    if let Some(calls) = calls {
        let mut left = Left::own(Returned::Never);
        let word = vlk_arch::arch::pointer_bytes(image.isa);
        for call in calls {
            let own = match (vlk_prototypes::prototypes::called(image, call), call) {
                (Some(prototype), _) => of_type(&prototype.ret),
                (
                    None,
                    Stmt {
                        kind:
                            StmtKind::Call(Call {
                                target: Some(target),
                                ..
                            }),
                        ..
                    },
                ) => {
                    left.passed_on.push(*target);
                    continue;
                }
                _ => Returned::Unknown,
            };
            left.own = left.own.join(own, word);
        }
        left.passed_on.sort_unstable();
        left.passed_on.dedup();
        return left;
    }
    if unset {
        return Left::own(Returned::Nothing);
    }
    let values = || {
        sources.iter().filter_map(|source| match source {
            Source::Value(value) => Some(*value),
            _ => None,
        })
    };
    let sometimes = sources
        .iter()
        .filter_map(|source| match source {
            Source::Call(Stmt {
                kind: StmtKind::Call(Call { target, .. }),
                ..
            }) => *target,
            _ => None,
        })
        .collect();
    let frame = [
        vlk_arch::arch::stack_pointer(image.isa),
        vlk_arch::arch::frame_pointer(image.isa),
    ];
    let own = if values().count() == sources.len()
        && let Some(bytes) = partial(values())
    {
        Returned::Integer(bytes)
    } else if summary.narrow_return {
        Returned::Integer(4)
    } else if values().all(|value| may_be_pointer(value, frame))
        && let params = typed()
        && (params.iter().any(|param| param.ty.is_pointer())
            || sources
                .iter()
                .any(|source| matches!(source, Source::Call(_))))
        && returns_pointer(program, function, blocks, &params)
    {
        Returned::Pointer
    } else if values().count() == sources.len() && values().all(|value| small_number(image, value))
    {
        // Declared as a word, as no return needs more.
        Returned::Integer(4)
    } else {
        Returned::Unknown
    };
    Left {
        own,
        passed_on: Vec::new(),
        sometimes,
    }
}
