//! Which result registers a function sets on every path to its returns. A
//! register a call writes holds a result only where the callee returns one
//! there: what a callee that returns nothing leaves is no value.

use std::collections::BTreeSet;
use vlk_arch::arch::RegisterIndex;

use rustc_hash::{FxHashMap, FxHashSet};

use vlk_arch::arch::RETURN;
use vlk_base::target::Isa;
use vlk_ir::ir::cfg::{self, Cfg, Forward, Place, backward};
use vlk_ir::ir::visit::{
    children, low_word, reads_register, statement_loads, statement_reads_register,
    statement_writes_register,
};
use vlk_ir::ir::{BinOp, Block, Call, Expr, Operation, Stmt, StmtKind, is_temp};
use vlk_loader::loader::{Image, Section};
use vlk_program::program::Program;
use vlk_types::types::{CType, Convention, Registers};

use crate::analysis::stack_protector;

/// Whether an assignment gives `register` a value that every path from there returns with
/// and none reads: compilers leave no such value but a result, or what an instruction gives
/// besides what it is there for. An assignment that makes the register's next value of it reads
/// it for nothing else. One that also writes memory or another register tells nothing,
/// unless it loads both or the register gets the high word of a product: for the low one alone
/// there is a multiplication that leaves no other. Nor does one whose flags are used. A constant
/// counts with `constants`, unless others may be made of it.
pub(crate) fn leaves_unread(
    program: &Program,
    blocks: &[Block],
    register: RegisterIndex,
    constants: bool,
) -> bool {
    leaves(program, blocks, register, false) || constants && leaves(program, blocks, register, true)
}

/// As [`leaves_unread`], of constants or of other values.
pub(crate) fn leaves(
    program: &Program,
    blocks: &[Block],
    register: RegisterIndex,
    constants: bool,
) -> bool {
    leaves_counted(program, blocks, register, constants, &|_| true)
}

/// As [`leaves`], of the values that are `counted`. With registers of 32 bits a constant or the
/// sign of a word may be copied to the first result register right away: code that returns one
/// word sets it there at once, unless other paths leave the word in this register too.
fn leaves_counted(
    program: &Program,
    blocks: &[Block],
    register: RegisterIndex,
    constants: bool,
    counted: &dyn Fn(&Expr) -> bool,
) -> bool {
    let assigns =
        |stmt: &Stmt| matches!(&stmt.kind, StmtKind::Assign { dest, .. } if dest.index == register);
    if !blocks.iter().flat_map(|block| &block.stmts).any(assigns) {
        return false;
    }
    let isa = program.image().isa;
    let cfg = Cfg::normal(blocks);
    let mut copies: Vec<(&Stmt, bool)> = Vec::new();
    let extends = |value: &Expr| {
        if constants {
            matches!(value, Expr::Const(..))
        } else {
            sign(value)
        }
    };
    if vlk_arch::arch::pointer_bytes(isa) == 4 {
        for block in blocks {
            let mut extension = false;
            for stmt in &block.stmts {
                match &stmt.kind {
                    StmtKind::Assign { dest, value } if dest.index == register => {
                        extension = extends(value);
                    }
                    StmtKind::Assign { dest, value }
                        if dest.index == vlk_arch::arch::RETURN
                            && matches!(low_word(value), Expr::Reg { index, .. }
                                if *index == register) =>
                    {
                        copies.push((stmt, extension));
                    }
                    _ => extension &= !statement_writes_register(stmt, register),
                }
            }
        }
    }
    if copies.iter().any(|(_, extension)| !extension) {
        copies.clear();
    }
    let copied = |stmt: &Stmt| copies.iter().any(|(copy, _)| std::ptr::eq(*copy, stmt));
    // Some PowerPC instructions have no form that leaves the condition bits or the carry alone.
    let powerpc = matches!(isa, Isa::PowerPc | Isa::PowerPc64);
    let mut read = FxHashSet::default();
    if powerpc {
        for stmt in blocks.iter().flat_map(|block| &block.stmts) {
            vlk_ir::ir::visit::for_each_read(stmt, |register| {
                read.insert(register);
            });
        }
    }
    let idle = |stmt: &Stmt| {
        matches!(&stmt.kind, StmtKind::Assign { dest, .. }
            if powerpc
                && (dest.index == vlk_arch::arch::powerpc::CA
                    || vlk_arch::arch::powerpc::condition_name(dest.index).is_some())
                && !read.contains(&dest.index))
    };
    // A sum the code adds to is read for no more than what it returns with.
    let updates = |stmt: &Stmt| {
        assigns(stmt)
            && statement_reads_register(stmt, register)
            && !reaches_through(stmt, register)
    };
    // Whether some path may read the register, or not return with what it holds.
    let before = |stmt: &Stmt, after: bool| match &stmt.kind {
        _ if idle(stmt) || updates(stmt) => after,
        StmtKind::Ret { .. } => false,
        StmtKind::Call(_) if stack_protector::fails(program.image(), stmt) => false,
        StmtKind::Call(_) | StmtKind::Unsupported { .. } => true,
        _ => {
            after
                || statement_reads_register(stmt, register) && !copied(stmt)
                || statement_writes_register(stmt, register)
        }
    };
    let besides = |block: &Block, stmt: &Stmt| match &stmt.kind {
        StmtKind::Store { .. } | StmtKind::Machine { .. } => true,
        StmtKind::Assign { dest, value, .. } => {
            // A load of two registers goes through temporaries where one held the address.
            let loaded = match value {
                Expr::Load { .. } => true,
                Expr::Reg { index, .. } if is_temp(*index) => block.stmts.iter().any(|stmt| {
                    matches!(&stmt.kind, StmtKind::Assign { dest, value: Expr::Load { .. } }
                        if dest.index == *index)
                }),
                _ => false,
            };
            dest.index != register && !loaded && !idle(stmt)
        }
        _ => false,
    };
    let out = |block: usize, entries: &[bool]| {
        let successors = &cfg.successors[block];
        successors.is_empty() || successors.iter().any(|next| entries[*next])
    };
    let entries = backward(&cfg, &false, |block, entries, live| {
        let stmts = blocks[block].stmts.iter().rev();
        *live = stmts.fold(out(block, entries), |after, stmt| before(stmt, after));
    });
    blocks.iter().enumerate().any(|(index, block)| {
        let mut after = out(index, &entries);
        block.stmts.iter().enumerate().rev().any(|(position, stmt)| {
            let product = matches!(&stmt.kind, StmtKind::Assign {
                value: Expr::Bin { op: BinOp::MulHigh | BinOp::MulHighS, .. },
                ..
            });
            let low = |other: &Stmt| {
                matches!(&other.kind, StmtKind::Assign { dest, value }
                    if is_temp(dest.index) || matches!(value, Expr::Bin { op: BinOp::Mul, .. }))
            };
            let assigned = !after
                && matches!(&stmt.kind, StmtKind::Assign { dest, value } if dest.index == register
                    && !matches!(value, Expr::Apply { op: Operation::Undefined, .. })
                    && match value {
                        Expr::Const(constant, _) => constants
                            && !constants_made_of(
                                program,
                                blocks,
                                &cfg,
                                (index, position),
                                register,
                                *constant,
                            ),
                        _ => !constants && counted(value),
                    })
                && !flags_read(isa, blocks, &cfg, (index, position))
                && !block
                    .stmts
                    .iter()
                    .any(|other| {
                        other.at == stmt.at && besides(block, other) && !(product && low(other))
                    });
            after = before(stmt, after);
            assigned
        })
    })
}

/// Whether every return leaves the first result register and `second` as a call of a function
/// did that nothing describes.
pub(crate) fn left_by_call(image: &Image, blocks: &[Block], second: RegisterIndex) -> bool {
    let undescribed = |stmt: &Stmt| {
        stmt.call()
            .is_some_and(|call| match crate::lift::called(image, stmt) {
                Some(target) => crate::analysis::import_arguments::undeclared(image, target),
                None => {
                    call.through.is_some()
                        && vlk_prototypes::prototypes::called(image, stmt).is_none()
                }
            })
    };
    let mut left = cfg::analysis(
        |left: &mut bool, _, stmt| {
            let writes = |register| statement_writes_register(stmt, register);
            if undescribed(stmt) {
                *left = true;
            } else if writes(RETURN) || writes(second) {
                *left = false;
            }
        },
        |known: &mut bool, other| std::mem::replace(known, *known && *other) != *known,
    );
    let entries = cfg::forward(&mut left, blocks, &Cfg::normal(blocks), [(0, false)]);
    let mut returns = Vec::new();
    cfg::visit(&mut left, blocks, &entries, |left, _, stmt| {
        if matches!(stmt.kind, StmtKind::Ret { .. }) {
            returns.push(*left);
        }
    });
    !returns.is_empty() && returns.into_iter().all(|left| left)
}

/// What each return leaves in the second result register beside a value it puts in the first:
/// the high word of a value of two, or a word that was needed for something else.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Beside {
    Zero,
    /// One the code computes.
    Word,
}

/// What each return leaves in the result register `second`. A copy of another register is
/// rather an address the function was given, and a word that memory is reached through one it
/// made.
pub(crate) fn left_beside(blocks: &[Block], second: RegisterIndex) -> Option<Beside> {
    let mut left = None;
    for block in blocks {
        let (mut word, mut made) = (None, false);
        for stmt in &block.stmts {
            if reaches_through(stmt, second) {
                word = None;
            }
            match &stmt.kind {
                StmtKind::Ret { .. } => {
                    let word = word.filter(|_| made)?;
                    left = Some(match left {
                        Some(Beside::Word) => Beside::Word,
                        _ => word,
                    });
                    break;
                }
                StmtKind::Assign { dest, value } if dest.index == second => {
                    word = match low_word(value) {
                        Expr::Const(0, _) => Some(Beside::Zero),
                        Expr::Const(..) | Expr::Reg { .. } | Expr::Load { .. } => None,
                        _ => Some(Beside::Word),
                    };
                }
                StmtKind::Assign { dest, value } if dest.index == RETURN => {
                    made = match low_word(value) {
                        Expr::Reg { index, .. } => *index == second && word == Some(Beside::Zero),
                        _ => true,
                    };
                }
                _ => {
                    word = word.filter(|_| !statement_writes_register(stmt, second));
                    made &= !statement_writes_register(stmt, RETURN);
                }
            }
        }
    }
    left
}

/// Whether `stmt` reads or writes memory at an address computed from `register`.
fn reaches_through(stmt: &Stmt, register: RegisterIndex) -> bool {
    let stored = match &stmt.kind {
        StmtKind::Store { addr, .. } => Some(addr),
        _ => None,
    };
    let loaded = statement_loads(stmt).into_iter().map(|(addr, _)| addr);
    loaded
        .chain(stored)
        .any(|addr| reads_register(addr, register))
}

/// Whether `value` is a word filled with the sign of another.
fn sign(value: &Expr) -> bool {
    matches!(low_word(value), Expr::Bin { op: BinOp::Sar, rhs, .. }
        if matches!(rhs.as_ref(), Expr::Const(31, _)))
}

/// Whether what [`leaves_unread`] finds is a constant or the sign of a word: the high word of a
/// value of two, however many its callers read.
pub(crate) fn leaves_extension(
    program: &Program,
    blocks: &[Block],
    register: RegisterIndex,
) -> bool {
    leaves(program, blocks, register, true)
        || leaves_counted(program, blocks, register, false, &sign)
}

/// Whether a return finds in `register` what it held on entry, or a value made of that, as a
/// write of its low half does.
pub(crate) fn returns_entry(blocks: &[Block], register: RegisterIndex) -> bool {
    reaches(
        blocks,
        &Cfg::normal(blocks),
        (0, 0),
        &|stmt| match &stmt.kind {
            StmtKind::Ret { .. } => Some(true),
            StmtKind::Assign { dest, value } if dest.index == register => {
                let mut read = FxHashSet::default();
                super::value_reads(value, &mut read);
                (!read.contains(&register)).then_some(false)
            }
            _ => statement_writes_register(stmt, register).then_some(false),
        },
    )
}

/// Whether a path from `from`, a block and a position in it, gets to a statement for which
/// `found` tells true before one for which it tells false.
pub(crate) fn reaches(
    blocks: &[Block],
    cfg: &Cfg,
    from: (usize, usize),
    found: &dyn Fn(&Stmt) -> Option<bool>,
) -> bool {
    let mut seen = vec![false; blocks.len()];
    let mut pending = vec![from];
    while let Some((index, start)) = pending.pop() {
        match blocks[index].stmts[start..].iter().find_map(found) {
            Some(true) => return true,
            Some(false) => continue,
            None => {}
        }
        for &next in &cfg.successors[index] {
            if !std::mem::replace(&mut seen[next], true) {
                pending.push((next, 0));
            }
        }
    }
    false
}

/// Whether code after `from`, which puts `constant` in `register`, may have read it there. The
/// lift leaves no read where all that is computed is a constant. With registers of 32 bits, and
/// of the first result register, the instructions tell. Of others a later constant does: it is
/// a copy, another number, or an address as far from `constant` as an instruction can add. No
/// other is made of zero or of all ones, nor either of another.
fn constants_made_of(
    program: &Program,
    blocks: &[Block],
    cfg: &Cfg,
    from: (usize, usize),
    register: RegisterIndex,
    constant: u64,
) -> bool {
    let isa = program.image().isa;
    if vlk_arch::arch::pointer_bytes(isa) == 4 || register == RETURN {
        return instructions_read(program, blocks, cfg, from, register, constant);
    }
    let sp = vlk_arch::arch::stack_pointer(isa);
    let extends = |constant: u64| [0, u64::MAX].contains(&constant);
    let extension = extends(constant);
    let made = |other: u64| other == constant || !extends(other) && !extension;
    reaches(blocks, cfg, (from.0, from.1 + 1), &|stmt| {
        let number = !statement_writes_register(stmt, sp)
            && matches!(&stmt.kind, StmtKind::Assign { value, .. }
                if matches!(low_word(value), Expr::Const(other, _) if made(*other)));
        (number || !extension && addresses_beside(isa, stmt, constant)).then_some(true)
    })
}

/// Whether an instruction on a path from the one that performs the statement at `from`, which
/// puts `constant` in `register`, reads it there other than to copy it to the first result
/// register: that makes the other word of the result. Where the lift shows only the constant, a
/// copy is one made right away, or one of zero or of all ones.
fn instructions_read(
    program: &Program,
    blocks: &[Block],
    cfg: &Cfg,
    from: (usize, usize),
    register: RegisterIndex,
    constant: u64,
) -> bool {
    let Some(writes) = blocks[from.0].stmts[from.1].at else {
        return true;
    };
    let next = blocks[from.0].stmts.get(from.1 + 1);
    let extension = [0, 0xffff_ffff].contains(&(constant & 0xffff_ffff));
    let copy = |stmt: &Stmt| {
        let StmtKind::Assign { dest, value } = &stmt.kind else {
            return false;
        };
        dest.index == RETURN
            && match low_word(value) {
                Expr::Reg { index, .. } => *index == register,
                Expr::Const(value, _) => {
                    *value == constant
                        && (extension || next.is_some_and(|next| std::ptr::eq(next, stmt)))
                }
                _ => false,
            }
    };
    let copies: Vec<u64> = blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter(|stmt| copy(stmt))
        .filter_map(|stmt| stmt.at)
        .collect();
    let last = |start: u64, stmts: &[Stmt]| {
        let addresses = stmts.iter().filter_map(|stmt| stmt.at);
        addresses.fold(start, u64::max)
    };
    let end = last(writes, &blocks[from.0].stmts[from.1..]);
    if crate::lift::instructions_read(program, (writes, end), false, &copies, register) {
        return true;
    }
    let mut seen = vec![false; blocks.len()];
    let mut pending = cfg.successors[from.0].to_vec();
    while let Some(index) = pending.pop() {
        if !std::mem::replace(&mut seen[index], true) {
            let Block { start, stmts } = &blocks[index];
            // A block of what an instruction does under a condition starts past its address.
            let addresses = stmts.iter().filter_map(|stmt| stmt.at);
            let first = addresses.fold(*start, u64::min);
            if crate::lift::instructions_read(
                program,
                (first, last(first, stmts)),
                true,
                &copies,
                register,
            ) {
                return true;
            }
            pending.extend(&cfg.successors[index]);
        }
    }
    false
}

/// Whether `stmt` reaches memory at a constant address an instruction can form from `base`.
fn addresses_beside(isa: Isa, stmt: &Stmt, base: u64) -> bool {
    let unused = 64 - 8 * u32::from(vlk_arch::arch::pointer_bytes(isa));
    let stored = match &stmt.kind {
        StmtKind::Store { addr, .. } => Some(addr),
        _ => None,
    };
    let loaded = vlk_ir::ir::visit::statement_loads(stmt);
    let mut addresses = stored
        .into_iter()
        .chain(loaded.into_iter().map(|(addr, _)| addr));
    addresses.any(|addr| {
        matches!(low_word(addr), Expr::Const(address, _)
            if i16::try_from((address.wrapping_sub(base) << unused) as i64 >> unused).is_ok())
    })
}

/// Whether `base`, which the statement at `from` puts in `register`, may be there for an
/// address the code reaches before it writes the register again. The lift reads what never
/// changes: a constant is left of a float, which no instruction makes, and of a table entry.
/// The bits of a float made in a general register are left of it as well, but where one
/// instruction fills several float registers with a value, none is left of another.
pub(crate) fn addresses_memory(
    image: &Image,
    blocks: &[Block],
    register: RegisterIndex,
    from: (usize, usize),
    base: u64,
) -> bool {
    let near = |section: &Section| {
        section.read_only
            && section.vaddr < base.saturating_add(0x8000)
            && base
                < section
                    .vaddr
                    .saturating_add(section.size)
                    .saturating_add(0x8000)
    };
    let fixed = image.sections.iter().any(near);
    let float = |register| vlk_arch::arch::vector_half(image.isa, register).is_some();
    // No other instruction of 32-bit PowerPC makes a float that is zero.
    let zeros_loaded = image.isa == Isa::PowerPc;
    base != 0
        && reaches(
            blocks,
            &Cfg::normal(blocks),
            (from.0, from.1 + 1),
            &|stmt| {
                let read = matches!(&stmt.kind,
                    StmtKind::Assign { dest, value: Expr::Const(value, _) }
                        if (fixed && (*value != 0 || zeros_loaded)
                            || *value == base && !float(register))
                            && float(dest.index)
                            || *value != 0 && image.table_entry_beside(base, *value));
                let beside = read || addresses_beside(image.isa, stmt, base);
                (beside || statement_writes_register(stmt, register)).then_some(beside)
            },
        )
}

/// Whether code after the instruction at `from` reads the flags it sets, which the lift keeps
/// in a register of its own. On x86 an instruction there for its flags leaves its value in a
/// register too; the others have a register or an instruction that drops it.
fn flags_read(isa: Isa, blocks: &[Block], cfg: &Cfg, from: (usize, usize)) -> bool {
    fn part_of(value: &Expr, whole: &Expr) -> bool {
        value == whole
            || children(whole)
                .into_iter()
                .any(|child| part_of(value, child))
    }
    let (index, position) = from;
    let stmts = &blocks[index].stmts;
    let StmtKind::Assign { value: whole, .. } = &stmts[position].kind else {
        return false;
    };
    // A conditional move reads flags and sets none.
    if !matches!(isa, Isa::X86_64 | Isa::I386) || matches!(low_word(whole), Expr::Select(_)) {
        return false;
    }
    let before = stmts[..position].iter().rev();
    let mut kept = before.map_while(|stmt| match &stmt.kind {
        StmtKind::Assign { dest, value } if is_temp(dest.index) => Some((dest.index, value)),
        _ => None,
    });
    kept.any(|(temporary, value)| {
        part_of(value, whole)
            && reaches(blocks, cfg, (index, position + 1), &|stmt| {
                let read = statement_reads_register(stmt, temporary);
                (read || statement_writes_register(stmt, temporary)).then_some(read)
            })
    })
}

/// How many of `registers`, from the first, hold a value on every path to a
/// return: one an assignment gives, one of `taken`, which are
/// arguments and set on entry, or a result of a call. `callee` tells how
/// many of the convention's result registers, which `registers` begins, a
/// call returns, or nothing where that is not known: then the
/// call sets every register it writes. A path through a call
/// `never` names does not go on. The constant `leftover` is no value: the
/// prologue computes it (see [`table_distance`]).
pub(crate) fn set_on_every_path(
    blocks: &[Block],
    registers: &[RegisterIndex],
    taken: Registers,
    callee: &mut dyn FnMut(&Stmt) -> Option<usize>,
    never: &mut dyn FnMut(&Stmt) -> bool,
    leftover: Option<u64>,
) -> usize {
    let cfg = Cfg::normal(blocks);
    // Where each block stops: at a return, or at a call that never returns,
    // after which nothing of the block runs and none of its successors.
    let stops: Vec<(Option<usize>, bool)> = blocks
        .iter()
        .map(|block| {
            block
                .stmts
                .iter()
                .enumerate()
                .find_map(|(at, stmt)| match &stmt.kind {
                    StmtKind::Ret { .. } => Some((Some(at), true)),
                    StmtKind::Call(_) if never(stmt) => Some((Some(at), false)),
                    _ => None,
                })
                .unwrap_or((None, true))
        })
        .collect();
    let mut reached = vec![false; blocks.len()];
    let mut work = vec![0];
    while let Some(index) = work.pop() {
        if index >= blocks.len() || std::mem::replace(&mut reached[index], true) {
            continue;
        }
        if stops[index].1 {
            work.extend(&cfg.successors[index]);
        }
    }
    let returns: Vec<(usize, usize)> = blocks
        .iter()
        .enumerate()
        .filter(|(index, block)| {
            reached[*index]
                && stops[*index]
                    .0
                    .is_some_and(|at| matches!(&block.stmts[at].kind, StmtKind::Ret { .. }))
        })
        .filter_map(|(index, _)| stops[index].0.map(|at| (index, at)))
        .collect();
    let mut known: FxHashMap<u64, Option<usize>> = FxHashMap::default();
    let mut sets = |stmt: &Stmt, position: usize| match &stmt.kind {
        StmtKind::Assign {
            value:
                Expr::Apply {
                    op: Operation::Undefined,
                    ..
                },
            ..
        } => false,
        StmtKind::Assign {
            value: Expr::Const(value, _),
            ..
        } => Some(*value) != leftover,
        StmtKind::Call(call)
            if let Call {
                target: Some(target),
                convention,
                ..
            } = &**call
                && !convention.go_write_barrier() =>
        {
            known
                .entry(*target)
                .or_insert_with(|| callee(stmt))
                .is_none_or(|results| position < results)
        }
        StmtKind::Call(call) if call.through.is_some() => {
            callee(stmt).is_none_or(|results| position < results)
        }
        _ => true,
    };
    (0..registers.len())
        .take_while(|&position| {
            let register = registers[position];
            let mut seen = vec![false; blocks.len()];
            let mut pending = returns.clone();
            while let Some((index, at)) = pending.pop() {
                // A return of a value other than the return register's own
                // gives that result itself.
                if register == RETURN
                    && let Some(Stmt {
                        kind: StmtKind::Ret { value, .. },
                        ..
                    }) = blocks[index].stmts.get(at)
                    && !vlk_ir::ir::visit::reads_register(value, register)
                {
                    continue;
                }
                let written = blocks[index].stmts[..at]
                    .iter()
                    .rev()
                    .find(|stmt| vlk_ir::ir::visit::statement_writes_register(stmt, register));
                if let Some(stmt) = written {
                    if !sets(stmt, position) {
                        return false;
                    }
                    continue;
                }
                if index == 0 && !taken.contains(register) {
                    return false;
                }
                for &previous in &cfg.predecessors[index] {
                    if reached[previous]
                        && stops[previous].0.is_none()
                        && !std::mem::replace(&mut seen[previous], true)
                    {
                        pending.push((previous, blocks[previous].stmts.len()));
                    }
                }
            }
            true
        })
        .count()
}

/// Whether a function returns its result in memory: it stores through its first
/// argument, returns that argument on every path, and on some path leaves in `second`,
/// the second result register, no whole value: only its low part, or what it held.
/// `taken` are the argument registers it reads.
pub(crate) fn in_memory(
    isa: Isa,
    convention: Convention,
    blocks: &[Block],
    second: RegisterIndex,
    taken: &[RegisterIndex],
) -> bool {
    #[derive(Clone, PartialEq)]
    struct Held {
        /// The registers that hold the first argument.
        address: BTreeSet<RegisterIndex>,
        second: bool,
    }
    let (None, Some(&first)) = (convention.indirect_result(), convention.arguments().first())
    else {
        return false;
    };
    let width = vlk_arch::arch::pointer_bits(isa);
    let step = |held: &mut Held, _, stmt: &Stmt| {
        let mut copied = None;
        let mut whole = true;
        if let StmtKind::Assign { dest, value, .. } = &stmt.kind {
            copied = matches!(value, Expr::Reg { index, .. } if held.address.contains(index))
                .then_some(dest.index)
                .filter(|_| dest.width >= width);
            whole = match value {
                Expr::Apply {
                    op: Operation::Undefined,
                    ..
                } => false,
                value => held.second || super::partial_write(value, second).is_none(),
            };
        }
        vlk_ir::ir::visit::for_each_write(stmt, |register| {
            held.address.remove(&register);
            if register == second {
                held.second = whole;
            }
        });
        held.address.extend(copied);
    };
    let mut analysis = vlk_ir::ir::cfg::analysis(step, |known: &mut Held, other: &Held| {
        let before = known.clone();
        known
            .address
            .retain(|register| other.address.contains(register));
        known.second &= other.second;
        *known != before
    });
    let start = Held {
        address: BTreeSet::from([first]),
        second: taken.contains(&second),
    };
    let cfg = Cfg::normal(blocks);
    let entries = vlk_ir::ir::cfg::forward(&mut analysis, blocks, &cfg, [(0, start)]);
    let mut stores = false;
    let mut leaves_second = true;
    let mut returns = false;
    for (index, entry) in entries.into_iter().enumerate() {
        let Some(mut held) = entry else {
            continue;
        };
        for (position, stmt) in blocks[index].stmts.iter().enumerate() {
            let holds = |value: &Expr| matches!(value, Expr::Reg { index, .. } if held.address.contains(index));
            match &stmt.kind {
                StmtKind::Store { addr, .. } => {
                    stores |= holds(vlk_ir::ir::memory::split_offset(addr).0);
                }
                StmtKind::Ret { value, .. } => {
                    if !holds(value) {
                        return false;
                    }
                    returns = true;
                    leaves_second &= held.second;
                }
                _ => {}
            }
            let at = Place {
                block: index,
                position,
            };
            analysis.step(&mut held, at, stmt);
        }
    }
    returns && stores && !leaves_second
}

/// The distance from the function at `addr` to the global pointer, which a
/// MIPS function that uses its table adds to its own address first.
pub(crate) fn table_distance(program: &Program, addr: u64) -> Option<u64> {
    let image = program.image();
    let global_pointer = image.global_pointer.filter(|_| image.isa.mips())?;
    let bits = u32::from(vlk_arch::arch::pointer_bits(image.isa));
    Some(global_pointer.wrapping_sub(addr) & vlk_ir::ir::semantics::mask(bits))
}

/// Whether `call` never returns.
pub(crate) fn never_returns(program: &Program, call: &Stmt) -> bool {
    crate::lift::called(program.image(), call)
        .is_some_and(|target| crate::analysis::summary::summary(program, target).noreturn)
}

/// The result registers of the function at `addr` that hold integers, in
/// order, and those of them its arguments fill. Under a platform's
/// convention the first may be one, where it passes the first argument, and
/// another only where the callers tell.
pub(crate) fn result_registers(
    program: &Program,
    addr: u64,
    convention: Convention,
) -> (Vec<RegisterIndex>, Registers) {
    let registers = convention.integer_results().to_vec();
    let taken = if convention.go_registers() {
        let count = vlk_loader::loader::go::argument_registers(program.image(), addr)
            .or_else(|| {
                let arguments = super::super::summary::summary(program, addr).arguments?;
                Some(arguments.count_in(convention.arguments()))
            })
            .unwrap_or(registers.len());
        registers.iter().copied().take(count).collect()
    } else {
        entered(program, addr, convention)
    };
    (registers, taken)
}

/// The result registers a function outside Go has set on entry: the first, where it passes the
/// first argument, and those it returns arguments in.
pub(super) fn entered(program: &Program, addr: u64, convention: Convention) -> Registers {
    let mut entered = super::kept::registers(program, addr);
    if convention.arguments().contains(&RETURN) {
        entered.insert(RETURN);
    }
    entered
}

/// How many integer results `call` leaves in the result
/// registers of its convention: none where it is declared to return nothing
/// or a float, as its declaration, its type's method table or its own code
/// tells. Nothing where none of them does. The second answer is whether
/// the first leaned on a function `active` holds, still being decided.
pub(crate) fn integer_results_of(
    program: &Program,
    call: &Stmt,
    active: &mut FxHashSet<u64>,
) -> (Option<usize>, bool) {
    let image = program.image();
    let target = match call.call() {
        Some(Call {
            target: Some(target),
            ..
        }) => *target,
        Some(Call {
            through: Some(_), ..
        }) => {
            // Only an import's slot names what the call reaches.
            let results = vlk_prototypes::prototypes::called(image, call).and_then(|prototype| {
                let float_abi =
                    crate::conventions::runtime::imported_float_abi(image, prototype.variadic);
                scalar_results(&prototype.ret, float_abi)
            });
            return (results, false);
        }
        _ => return (None, false),
    };
    let Some(function) = image.functions.get(&target) else {
        return (None, false);
    };
    if let Some(registers) = wide_scalar_results(program, target) {
        return (Some(registers), false);
    }
    let declared = if function.is_import_stub() {
        vlk_prototypes::prototypes::called(image, call)
            .map(|prototype| (prototype.ret.clone(), prototype.variadic))
    } else {
        if image.go_code(target)
            && let Some(results) = super::stated_results(image, target)
        {
            return (Some(results), false);
        }
        vlk_loader::loader::dwarf::function_types(image, target)
            .and_then(|types| {
                Some((
                    crate::conventions::declared::result_type(&types)?,
                    types.variadic,
                ))
            })
            .or_else(|| {
                crate::analysis::runtime::declaration(program, target)
                    .map(|prototype| (prototype.ret.clone(), prototype.variadic))
            })
    };
    match declared {
        Some((ty, variadic)) => {
            let float_abi =
                crate::conventions::runtime::declared_float_abi(image, target, variadic);
            (scalar_results(&ty, float_abi), false)
        }
        None => own_results(program, target, active),
    }
}

/// The integer result registers of a function declared to pass a scalar in two registers.
fn wide_scalar_results(program: &Program, target: u64) -> Option<usize> {
    use vlk_types::types::{AbiPiece, Passing, RegisterClass};
    let signature = crate::analysis::abi::composite_call(program, target)?;
    let Some(result) = &signature.abi.as_ref().ok()?.result else {
        return Some(0);
    };
    let Passing::Direct(pieces) = &result.passing else {
        return None;
    };
    let integers = |piece: &&AbiPiece| piece.class == Some(RegisterClass::Integer);
    (!result.aggregate).then(|| pieces.iter().filter(integers).count())
}

/// The integer result registers a value of `ty` fills, where it is a
/// scalar or nothing: none for a float the float ABI returns in a float
/// register.
fn scalar_results(ty: &CType, float_abi: vlk_base::target::FloatAbi) -> Option<usize> {
    if *ty == CType::Void {
        Some(0)
    } else if let Some(precision) = ty.precision() {
        float_abi
            .in_registers(u64::from(precision.bits() / 8))
            .then_some(0)
    } else if ty.integer().is_some() || ty.is_pointer() {
        Some(1)
    } else {
        None
    }
}

/// How many result registers the function at `addr` sets on every path to
/// a return, from its own code. A function still being decided, as in a
/// cycle of calls, may set them all; an answer that leaned on one is not
/// kept.
fn own_results(program: &Program, addr: u64, active: &mut FxHashSet<u64>) -> (Option<usize>, bool) {
    program
        .facts()
        .results_set
        .decide(addr, active, None, |active| {
            let mut leaned = false;
            let found = super::body(program, addr).and_then(|blocks| {
                let convention = crate::lift::convention_of(program, addr);
                if convention.results().is_empty() {
                    return None;
                }
                let (registers, taken) = result_registers(program, addr, convention);
                Some(set_on_every_path(
                    &blocks,
                    &registers,
                    taken,
                    &mut |call| {
                        let (results, provisional) = integer_results_of(program, call, active);
                        leaned |= provisional;
                        results
                    },
                    &mut |call| never_returns(program, call),
                    table_distance(program, addr),
                ))
            });
            (found, leaned)
        })
}
