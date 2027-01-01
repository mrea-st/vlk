use std::sync::Arc;

use rustc_hash::FxHashSet;
use vlk_arch::arch::RegisterIndex;

use vlk_base::error::LiftError;
use vlk_base::target::Isa;
use vlk_ir::ir::{Block, Call, Expr, FunctionIr, Operation, ResultRegister, Stmt, StmtKind};
use vlk_loader::loader::{Function, Image};
use vlk_program::program::{JumpTable, JumpTables, Program, Summary};
use vlk_types::types::{
    AbiLocation, CType, Convention, DebugLocal, Origin, Param, Passing, Precision, SignatureAbi,
    StackParam, Structure, ValueAbi,
};

use super::dead_code::drop_unreached;
use super::exceptions::{exception_starts, receive_exceptions, split_at_unwinding_calls};
use super::go_entry::{drop_goroutine_reloads, drop_stack_growth_check, initialize_zero_register};
use super::mips_calls::keep_registers_read_after_calls;
use super::x87_result::{self, X87Result};
use super::{
    UNKNOWN_SIZE, abi, declared_result, indirect, jump_table, results, signature, size_of, summary,
};
use crate::lift;

pub(super) struct Lifted {
    pub(super) ir: FunctionIr,
    pub(super) declared: Option<crate::analysis::word_calls::Declared>,
}

/// The prologue scan takes a jump table case, which follows a return, for a function
/// start; this folds such cases back into their functions.
/// A round the deadline interrupts drops nothing.
pub fn absorb_jump_table_cases(
    program: &mut Program,
    deadline: Option<std::time::Instant>,
) -> vlk_base::error::Result<()> {
    loop {
        let functions: Vec<_> = program
            .image()
            .functions
            .values()
            .filter(|function| {
                function
                    .sources
                    .contains(&vlk_loader::loader::NameSource::Prologue)
            })
            .map(|function| (function.addr, size_of(program.image(), function)))
            .collect();
        // Only a jump to a computed address goes through a table.
        let functions = lift::indirect_jumps::reaching(program, &functions, deadline)?;
        let found = vlk_base::parallel::map(&functions, |&(addr, size)| {
            vlk_base::deadline::passed(deadline)?;
            let mut cases = FxHashSet::default();
            // Function extents are still settling, so no callee is summarized yet.
            let summaries = &|_| Summary::default();
            let starts = FxHashSet::default();
            let lifted = super::lifts::lift_unpaired(program, addr, size, &starts, summaries);
            let Some(mut blocks) = lifted
                .ok()
                .filter(|blocks| blocks.iter().any(jump_table::ends_in_jump))
            else {
                return Ok(cases);
            };
            super::lifts::complete_calls(program, addr, &mut blocks, summaries);
            let reach = addr..addr.saturating_add(0x1_0000);
            for table in jump_table::recover(&blocks, program, reach, &FxHashSet::default()) {
                cases.extend(table.targets().into_iter().filter(|target| *target != addr));
            }
            Ok(cases)
        });
        let mut cases = FxHashSet::default();
        for found in found {
            cases.extend(found?);
        }
        let (dropped, _) = program.rename(|image| {
            let scan = crate::lift::scan(image.isa);
            image.drop_scanned_starts(&cases, scan)
        });
        if !dropped {
            return Ok(());
        }
    }
}

/// What `addr` returns on the stack under Go's assembly ABI, as it reads it.
fn returned_on_stack(program: &Program, addr: u64) -> Vec<Expr> {
    let convention = lift::convention_of(program, addr);
    let sp = vlk_arch::arch::stack_pointer(program.image().isa);
    lift::stack_result_places(&summary::summary(program, addr), convention, sp, 0)
        .map(|(addr, width)| Expr::Load {
            addr: Box::new(addr),
            width,
            signed: false,
        })
        .collect()
}

/// A jump through a pointer read from memory, or a register the block never sets, is
/// a tail call; one to a computed address, through a table of places in this function or
/// with the stack off its entry height stays.
pub(super) fn tail_calls_through_pointers(
    blocks: &mut [vlk_ir::ir::Block],
    image: &Image,
    addr: u64,
) {
    let jumps = |block: &vlk_ir::ir::Block| {
        block
            .stmts
            .last()
            .is_some_and(|stmt| matches!(&stmt.kind, StmtKind::BrIndirect { .. }))
    };
    if !blocks.iter().any(jumps) {
        return;
    }
    let convention = lift::language_convention(image, addr);
    let heights = crate::lift::stack_heights(blocks, image, addr);
    for (block, height) in blocks.iter_mut().zip(heights) {
        if height.is_some_and(|height| height != 0) {
            continue;
        }
        let Some(Stmt {
            kind: StmtKind::BrIndirect { target, .. },
            ..
        }) = block.stmts.last()
        else {
            continue;
        };
        // A copy of such a register is one too, as an argument moved aside
        // for the arguments the callee takes.
        let mut copied = target;
        let mut earlier = block.stmts.iter().rev().skip(1);
        let pointer = loop {
            match copied {
                Expr::Load { addr: entry, .. } => break !leads_inside(image, addr, entry),
                Expr::Bin {
                    op: vlk_ir::ir::BinOp::And,
                    lhs,
                    rhs,
                    ..
                } if matches!(rhs.as_ref(), Expr::Const(0xffff_ffff | 0xffff_fffe, _)) => {
                    copied = lhs;
                }
                Expr::Reg { index, .. } => {
                    match earlier.find_map(|stmt| match &stmt.kind {
                        StmtKind::Assign { dest, value, .. } if dest.index == *index => Some(value),
                        _ => None,
                    }) {
                        None => break true,
                        Some(value) => copied = value,
                    }
                }
                _ => break false,
            }
        };
        if !pointer {
            continue;
        }
        let through = target.clone();
        let at = block.stmts.pop().and_then(|stmt| stmt.at);
        block.stmts.push(Stmt {
            at,
            kind: StmtKind::Call(Box::new(Call {
                through: Some(through),
                outputs: vlk_ir::ir::fallback_call_outputs(convention, image.isa, None),
                ..Call::new(vlk_types::types::CallKind::Tail, convention)
            })),
        });
        block
            .stmts
            .push(Stmt::ret(crate::lift::returned(image.isa)));
    }
    if image.isa == Isa::I386 && vlk_loader::loader::dwarf::function_types(image, addr).is_none() {
        let size = image
            .functions
            .get(&addr)
            .and_then(|function| function.size);
        let pads = image.landing_pads_of(addr..addr.saturating_add(size.unwrap_or(0)));
        let pointer = |target: Option<u64>| target.is_none().then_some(0);
        super::call_arguments::place_stacked(image.isa, convention, &pads, pointer, None, blocks);
    }
}

/// Whether `entry` is indexed in a table whose first word is the address of code within
/// the function at `addr`, past its start: a case of a switch and no other function.
fn leads_inside(image: &Image, addr: u64, entry: &Expr) -> bool {
    let mut terms = Vec::new();
    let entry = vlk_ir::ir::visit::low_word(entry);
    vlk_ir::ir::visit::sum_terms(entry, false, &mut terms);
    let Some(table) = terms.iter().find_map(|(term, _)| term.place()) else {
        return false;
    };
    let size = image
        .functions
        .get(&addr)
        .and_then(|function| function.size)
        .unwrap_or(UNKNOWN_SIZE);
    let word = u64::from(vlk_arch::arch::pointer_bytes(image.isa));
    terms.len() > 1
        && image
            .section_at(table)
            .is_some_and(vlk_loader::loader::Section::fixed)
        && image.read_vaddr(table, word).is_some_and(|bytes| {
            let case = image.code_address(image.value(bytes));
            case > addr && case - addr < size
        })
}

/// How a function is lifted: from which block starts, and with what its callees answer.
pub(super) type Lift<'a, E> =
    &'a dyn Fn(&FxHashSet<u64>, lift::Summaries<'_>) -> Result<Vec<Block>, E>;

/// The code a search for jump tables begins with.
#[derive(Clone, Copy)]
pub(super) struct Searched<'a> {
    pub(super) addr: u64,
    pub(super) size: u64,
    pub(super) starts: &'a FxHashSet<u64>,
    /// Whether its 64-bit values are still in pairs of registers.
    pub(super) unpaired: bool,
}

/// The blocks lifted from the starts of `searched`, lifted again from the targets of the
/// jump tables they hold until no new one turns up, with a switch for the jump through each
/// table, and those tables.
pub(super) fn lift_with_tables<E>(
    program: &Program,
    searched: Searched<'_>,
    summaries: lift::Summaries<'_>,
    lift: Lift<'_, E>,
) -> Result<(Vec<Block>, Arc<JumpTables>), E> {
    let (mut blocks, tables) = match known_tables(program, searched, summaries) {
        Some(tables) => (lift(&tables.starts, summaries)?, tables),
        None => search_tables(program, searched, summaries, lift)?,
    };
    apply_tables(
        program,
        searched.addr,
        summaries,
        &mut blocks,
        &tables.found,
    );
    Ok((blocks, tables))
}

/// The code of a function with the switches it holds, before 64-bit values are found in
/// pairs of registers: what they are found from. The bytes of its tables are not among them.
pub(crate) fn lift_unpaired(
    program: &Program,
    addr: u64,
    size: u64,
    starts: FxHashSet<u64>,
    summaries: lift::Summaries<'_>,
) -> Result<Vec<Block>, LiftError> {
    let searched = Searched {
        addr,
        size,
        starts: &starts,
        unpaired: true,
    };
    let lift = |starts: &_, summaries: lift::Summaries<'_>| {
        super::lifts::lift_unpaired(program, addr, size, starts, summaries)
    };
    let (mut blocks, tables) = lift_with_tables(program, searched, summaries, &lift)?;
    jump_table::drop_data(&mut blocks, &tables.found, &[]);
    Ok(blocks)
}

/// The tables an earlier search found, where one with `summaries` would find the same.
pub(super) fn known_tables(
    program: &Program,
    searched: Searched<'_>,
    summaries: lift::Summaries<'_>,
) -> Option<Arc<JumpTables>> {
    let Searched {
        addr,
        size,
        starts,
        unpaired,
    } = searched;
    let isa = program.image().isa;
    let same = |target, answer: &Summary| lift::call_summary(isa, summaries(target)) == *answer;
    let lifts = &program.facts().lifts;
    lifts.tables(addr, size, starts, unpaired, same)
}

/// The tables the function holds, with its blocks lifted from all their targets.
pub(super) fn search_tables<E>(
    program: &Program,
    searched: Searched<'_>,
    summaries: lift::Summaries<'_>,
    lift: Lift<'_, E>,
) -> Result<(Vec<Block>, Arc<JumpTables>), E> {
    let Searched {
        addr,
        size,
        starts: begun,
        unpaired,
    } = searched;
    let (found, answers) = super::lifts::answered(program.image().isa, summaries, |asked| {
        let mut starts = begun.clone();
        let mut blocks = lift(&starts, asked)?;
        if !blocks.iter().any(jump_table::ends_in_jump) {
            return Ok((blocks, None));
        }
        let extent = addr..addr.saturating_add(size);
        let found = find_tables(program, extent, &mut starts, &mut blocks, |starts| {
            lift(starts, asked)
        })?;
        Ok((blocks, Some((starts, found))))
    });
    let (blocks, tables) = found?;
    let Some((starts, found)) = tables else {
        return Ok((blocks, Arc::default()));
    };
    let tables = Arc::new(JumpTables {
        answers,
        starts,
        found,
    });
    let lifts = &program.facts().lifts;
    lifts.keep_tables(addr, size, begun, unpaired, Arc::clone(&tables));
    Ok((blocks, tables))
}

/// The tables in `blocks`, which are lifted again from their targets until no new one turns
/// up. `starts` become the block starts of the last lift.
pub(super) fn find_tables<E>(
    program: &Program,
    extent: std::ops::Range<u64>,
    starts: &mut FxHashSet<u64>,
    blocks: &mut Vec<Block>,
    lift: impl Fn(&FxHashSet<u64>) -> Result<Vec<Block>, E>,
) -> Result<Vec<JumpTable>, E> {
    let known = starts.clone();
    let mut between = FxHashSet::default();
    let mut searched: Option<(Vec<Block>, Vec<JumpTable>)> = None;
    loop {
        let begun: FxHashSet<u64> = blocks.iter().map(|block| block.start).collect();
        let refused = between.len();
        between.extend(
            starts
                .iter()
                .filter(|start| extent.contains(start) && !begun.contains(start)),
        );
        // An entry that led between two instructions was read past the end of its table,
        // as others before it may have been.
        let again = between.len() > refused;
        if again {
            starts.clone_from(&known);
        }
        // Of what a search reads, only the blocks and the refused starts change.
        let tables = match searched.take() {
            Some((before, tables)) if !again && same_code(&before, blocks) => tables,
            _ => jump_table::recover(blocks, program, extent.clone(), &between),
        };
        let found: FxHashSet<u64> = tables.iter().flat_map(JumpTable::targets).collect();
        if !again && found.is_subset(starts) {
            return Ok(tables);
        }
        // A block that starts at a new target is not among those searched.
        let new = |target: &u64| extent.contains(target) && !begun.contains(target);
        let same = !found.iter().any(new);
        let before = same.then_some(std::mem::take(blocks));
        starts.extend(found);
        *blocks = lift(starts)?;
        searched = before.zip(Some(tables));
    }
}

/// Whether the blocks hold the same statements, with constants of the same origins.
fn same_code(blocks: &[Block], others: &[Block]) -> bool {
    let same = |one: &Stmt, other: &Stmt| {
        let origins = one.operands().into_iter().zip(other.operands());
        one == other
            && origins
                .into_iter()
                .all(|(one, other)| one.same_origins(other))
    };
    blocks.len() == others.len()
        && blocks.iter().zip(others).all(|(block, other)| {
            block.start == other.start
                && block.stmts.len() == other.stmts.len()
                && (block.stmts.iter().zip(&other.stmts)).all(|(one, other)| same(one, other))
        })
}

/// Puts a switch in the place of the jump through each of `tables`.
pub(super) fn apply_tables(
    program: &Program,
    addr: u64,
    summaries: lift::Summaries<'_>,
    blocks: &mut [Block],
    tables: &[JumpTable],
) {
    if tables.is_empty() {
        return;
    }
    let held = jump_table::apply(blocks, tables);
    results::forget_jump_targets(program.image(), blocks, &held);
    // The stack in the cases is only known now.
    lift::place_stack_arguments(program, summaries, addr, blocks);
}

pub(super) fn set_returns(blocks: &mut [Block], returned: &Expr) {
    for stmt in blocks.iter_mut().flat_map(|block| &mut block.stmts) {
        if let StmtKind::Ret { value, .. } = &mut stmt.kind {
            *value = returned.clone();
        }
    }
}

/// What a function returns in registers.
struct RegisterReturn {
    /// What every return gives, where that is not what the lifter took for it.
    value: Option<Expr>,
    /// The values it returns, where they are more than one.
    several: Vec<ResultRegister>,
    /// The type of the result, where the code or its callers tell it.
    ty: Option<CType>,
}

/// Decides what the function returns from its declaration, or else from its code and its
/// callers.
fn register_return(
    program: &Program,
    function: &Function,
    blocks: &mut [Block],
    declared: Option<&CType>,
    stack_results: bool,
    abi: vlk_base::target::FloatAbi,
) -> RegisterReturn {
    let image = program.image();
    let found = if stack_results {
        None
    } else {
        declared_result::float_result(program, function.addr, blocks, declared, abi, &|target| {
            summary::summary(program, target).float_return
        })
    };
    if declared.is_some() || found.is_none() {
        // What the x87 stack holds is no result of this function.
        for stmt in blocks.iter_mut().flat_map(|block| &mut block.stmts) {
            if let StmtKind::Ret { value, .. } = &mut stmt.kind
                && x87_result::returns_extended(value)
            {
                *value = lift::returned(image.isa);
            }
        }
    }
    let go = image.go_code(function.addr);
    // Without debug info, a function whose callers all ignore the return register returns
    // nothing; a linkage stub returns what its library function does. A Go function
    // returns as many values as its callers read, and a float may be the first member of
    // a structure.
    let undeclared =
        declared.is_none() && found != Some(X87Result::Extended) && !function.is_import_stub();
    let mut several = if !stack_results && (go || undeclared) {
        results::result_registers(program, function.addr)
    } else {
        Vec::new()
    };
    let holds_float = |results: &[ResultRegister]| {
        let mut types = results.iter().map(|result| &result.ty);
        types.any(|ty| ty.precision().is_some())
    };
    let holds_vector = |results: &[ResultRegister]| {
        let mut types = results.iter().map(|result| &result.ty);
        types.any(|ty| ty.vector_bytes().is_some())
    };
    let left = match &several[..] {
        [left] if left.register != vlk_arch::arch::RETURN && left.ty.integer().is_some() => {
            left.values(image.isa).pop()
        }
        _ => None,
    };
    let one = matches!(&several[..], [] | [_]) && !holds_vector(&several);
    if one || !go && found.is_some() && !holds_float(&several) {
        several.clear();
    }
    let found = found.filter(|_| several.is_empty());
    let elsewhere = found.is_some() || stack_results;
    let buffer = lift::write_barrier_buffer(image, function.addr);
    // A Go function returns what its debug information says, a method also
    // what the method table of its type says.
    let ignored = declared.is_none()
        && !elsewhere
        && buffer.is_none()
        && several.is_empty()
        && left.is_none()
        && !function.is_import_stub()
        && match results::stated_results(image, function.addr) {
            Some(results) => results == 0,
            None => {
                results::returns_unset(
                    program,
                    function.addr,
                    blocks,
                    lift::convention_of(program, function.addr),
                ) || results::ignored_by_callers(program, function.addr)
            }
        };
    let extended = found == Some(X87Result::Extended);
    let float = match found {
        Some(X87Result::Float(precision)) => Some(precision),
        Some(X87Result::Extended) | None => None,
    };
    let float_value = |precision: Precision| {
        if image.isa == Isa::I386 {
            return Some(lift::x87_float_result(precision));
        }
        let convention = Convention::of(image.isa, image.format, false);
        let held = precision.held(image.isa, abi);
        convention
            .float_result()
            .map(|slot| Expr::reg(slot, held.bits()))
    };
    let value = if extended {
        Some(lift::x87_long_double_result())
    } else if let Some(value) = float.and_then(float_value).or(left) {
        Some(value)
    } else if ignored || declared == Some(&CType::Void) {
        Some(Expr::number(0))
    } else if let Some(buffer) = buffer {
        Some(Expr::reg(buffer, 64))
    } else if vlk_arch::arch::register_pairs(image.isa)
        && declared.is_some_and(|ty| {
            crate::conventions::words::wide(&crate::conventions::words::passed_as(ty, abi))
        })
    {
        let (low, high) = crate::conventions::words::result_registers(image);
        Some(crate::conventions::words::join(
            Expr::reg(low, 32),
            Expr::reg(high, 32),
        ))
    } else {
        None
    };
    RegisterReturn {
        value,
        several,
        ty: match found {
            _ if ignored => Some(CType::Void),
            _ if buffer.is_some() => Some(CType::pointer_to(CType::Void)),
            Some(X87Result::Float(precision)) => Some(CType::Named(precision.name().to_owned())),
            Some(X87Result::Extended) => Some(CType::Named("long double".to_owned())),
            None => None,
        },
    }
}

/// Makes each return of one register return all of `results`.
fn return_several(blocks: &mut [Block], isa: Isa, results: &[ResultRegister]) {
    let returned: Vec<Expr> = results
        .iter()
        .flat_map(|result| result.values(isa))
        .collect();
    for stmt in blocks.iter_mut().flat_map(|block| &mut block.stmts) {
        if let StmtKind::Ret { value, .. } = &mut stmt.kind
            && matches!(value, Expr::Reg { .. })
        {
            *value = Expr::Apply {
                op: Operation::Results,
                args: returned.as_slice().into(),
            };
        }
    }
}

/// Tells the word each return leaves in the second result register, which no caller is there
/// to read, where it may be one of the result: a zero at the returns, and that there is another,
/// or what an unknown call left there, by the register, given back.
fn tell_second_word(program: &Program, addr: u64, blocks: &mut [Block]) -> Option<RegisterIndex> {
    let image = program.image();
    if !vlk_arch::arch::register_pairs(image.isa)
        || !crate::lift::transfers::callers(program, addr).is_empty()
    {
        return None;
    }
    let (low, high) = crate::conventions::words::result_registers(image);
    let second = low.max(high);
    let go = crate::lift::language_convention(image, addr).go_assembly();
    if !go && results::left_by_call(image, blocks, second) {
        return Some(second);
    }
    let left = results::left_beside(blocks, second)?;
    if !results::returns_value(image.isa, blocks) {
        return None;
    }
    if left == results::Beside::Word {
        return Some(second);
    }
    for stmt in blocks.iter_mut().flat_map(|block| &mut block.stmts) {
        if let StmtKind::Ret { value, .. } = &mut stmt.kind
            && matches!(vlk_ir::ir::visit::low_word(value), Expr::Reg { .. })
        {
            let first = std::mem::replace(value, Expr::number(0));
            *value = Expr::apply(Operation::Results, vec![first, Expr::number(0)]);
        }
    }
    None
}

/// None when a piece of the result is on the stack.
fn declared_return(binding: &SignatureAbi) -> Option<Expr> {
    match binding.result.as_ref().map(|value| &value.passing) {
        Some(Passing::Direct(pieces)) => {
            let values: Option<Vec<_>> = pieces
                .iter()
                .map(|piece| match piece.location {
                    AbiLocation::Register(register) => {
                        Some(crate::analysis::word_calls::result_register(
                            binding.convention,
                            register,
                            piece.bytes,
                        ))
                    }
                    AbiLocation::Stack(_) => None,
                })
                .collect();
            values.map(|args| Expr::Apply {
                op: Operation::Results,
                args: args.into(),
            })
        }
        Some(Passing::Indirect {
            returned_pointer, ..
        }) => Some(
            returned_pointer.map_or_else(|| Expr::number(0), |register| Expr::reg(register, 64)),
        ),
        None => Some(Expr::number(0)),
    }
}

fn recover_signature(
    program: &Program,
    function: &Function,
    blocks: &[Block],
    landing_pads: &[(u64, Vec<(u64, u64)>)],
) -> signature::Signature {
    let image = program.image();
    let mut signature =
        signature::recover_for(program, function, blocks, landing_pads, &|target| {
            super::summary::summary(program, target)
        });
    // Go lists the registers that pass a function's arguments: one read
    // past them, as one handed on to a callee is, is no parameter.
    if let Some(listed) = vlk_loader::loader::go::argument_registers(image, function.addr) {
        let arguments = lift::convention_of(program, function.addr).arguments();
        let past = arguments.get(listed..).unwrap_or_default();
        signature
            .params
            .retain(|param| !past.contains(&param.index));
        signature.unset.extend(past);
    }
    signature
}

/// Gives a variadic function a parameter for each argument it names, read or not, and no
/// more on the stack than those.
fn fill_named(program: &Program, addr: u64, signature: &mut signature::Signature) {
    let convention = lift::convention_of(program, addr);
    let named = summary::counted(program, addr);
    let named_floats = summary::named_floats(program, addr);
    if named + named_floats == 0 || !matches!(convention, Convention::SysV | Convention::Aapcs64) {
        return;
    }
    let (registers, floats) = (convention.arguments(), convention.float_arguments());
    let double = CType::Named("double".into());
    let integers = registers.iter().take(named).map(|one| (one, CType::U64));
    let floats = (floats.iter().take(named_floats)).map(|one| (one, double.clone()));
    for (position, (register, ty)) in integers.chain(floats).enumerate() {
        let known = signature
            .params
            .iter()
            .position(|param| param.index == *register);
        let param = match known {
            Some(known) => signature.params.remove(known),
            None => Param::new(*register, String::new(), ty),
        };
        signature.params.insert(position, param);
    }
    for (position, param) in signature.params.iter_mut().enumerate() {
        param.name = format!("a{position}");
    }
    if let Some(stacked) = named.checked_sub(registers.len()) {
        let end = convention.pushed_by_call() + 8 * stacked as i64;
        let kept = signature.stack.partition_point(|offset| *offset < end);
        signature.stack.truncate(kept);
        signature.aggregate = false;
    }
}

fn stack_parameters(
    signature: &signature::Signature,
    function: &Function,
    program: &Program,
) -> (Vec<StackParam>, Vec<Structure>) {
    let image = program.image();
    let isa = image.isa;
    // An x87 load reads a `long double` where the target's is the
    // extended format.
    let long_double = vlk_arch::arch::DataModel::of(isa, image.format).long_double;
    if long_double > 8 && !signature.stack_extended.is_empty() {
        let mut params = Vec::new();
        let mut end = i64::MIN;
        for (slot, offset) in signature.stack.iter().enumerate() {
            if *offset < end {
                continue;
            }
            let position = signature.params.len() + params.len();
            if signature.stack_extended.contains(offset) {
                end = offset + i64::from(long_double);
                params.push(StackParam {
                    offset: *offset,
                    size: u64::from(long_double),
                    name: format!("a{position}"),
                    ty: CType::Named("long double".to_owned()),
                    position,
                });
            } else {
                params.push(stack_slot_parameter(
                    signature, slot, *offset, position, isa,
                ));
            }
        }
        return (params, Vec::new());
    }
    if signature.stack_pair {
        let position = signature.params.len();
        let name = Origin::Parameter(function.addr, position).tag();
        let structure = Structure {
            name: name.clone(),
            fields: vec![(0, CType::I64), (8, CType::I64)],
            size: None,
            elements: Vec::new(),
            names: Default::default(),
        };
        let mut params = vec![StackParam {
            offset: 0,
            size: 16,
            name: format!("a{position}"),
            ty: CType::Named(format!("struct {name}")),
            position,
        }];
        for (slot, offset) in signature.stack.iter().enumerate().skip(2) {
            params.push(stack_slot_parameter(
                signature,
                slot,
                *offset,
                position + slot - 1,
                isa,
            ));
        }
        return (params, vec![structure]);
    }
    match (signature.aggregate, signature.stack.first()) {
        (true, Some(first)) => {
            let position = signature.params.len();
            let name = Origin::Parameter(function.addr, position).tag();
            let structure = Structure {
                name: name.clone(),
                fields: signature
                    .stack
                    .iter()
                    .map(|offset| ((offset - first) as u64, CType::I64))
                    .collect(),
                size: None,
                elements: Vec::new(),
                names: Default::default(),
            };
            let stack_param = StackParam {
                offset: *first,
                size: 8 * signature.stack.len() as u64,
                name: format!("a{position}"),
                ty: CType::Named(format!("struct {name}")),
                position,
            };
            (vec![stack_param], vec![structure])
        }
        _ => {
            let stack_params = signature
                .stack
                .iter()
                .enumerate()
                .map(|(slot, offset)| {
                    stack_slot_parameter(
                        signature,
                        slot,
                        *offset,
                        signature.params.len() + slot,
                        isa,
                    )
                })
                .collect();
            (stack_params, Vec::new())
        }
    }
}

fn stack_slot_parameter(
    signature: &signature::Signature,
    slot: usize,
    offset: i64,
    position: usize,
    isa: Isa,
) -> StackParam {
    // Only the low bytes of a packed argument are read, as they are.
    let ty = match (
        signature.stack_widths.get(slot),
        signature.stack_pointees.get(slot).copied().flatten(),
    ) {
        (Some(width), _) if *width < vlk_arch::arch::pointer_bytes(isa) => {
            CType::int(*width, false)
        }
        (_, Some(element)) => CType::pointer_to(CType::int(element, false)),
        (Some(width), None) if *width < 8 => CType::int(*width, false),
        // Unsigned, as a word in an argument register is.
        _ => CType::int(vlk_arch::arch::pointer_bytes(isa), false),
    };
    StackParam {
        offset,
        size: u64::from(vlk_arch::arch::pointer_bytes(isa)),
        name: format!("a{position}"),
        ty,
        position,
    }
}

/// A declared result returned through memory takes a register for its
/// address: that register is a parameter, and without a register that
/// returns the address the function returns nothing.
fn add_indirect_result_parameter(ir: &mut FunctionIr) {
    let Some(Ok(binding)) = ir
        .declaration
        .signature
        .as_ref()
        .map(|signature| &signature.abi)
    else {
        return;
    };
    let Some(ValueAbi {
        passing:
            Passing::Indirect {
                pointer: AbiLocation::Register(register),
                returned_pointer,
            },
        ..
    }) = &binding.result
    else {
        return;
    };
    let (register, returns_pointer) = (*register, returned_pointer.is_some());
    // The declared result type describes what is written through it.
    ir.types
        .accesses
        .retain(|access| access.register != register);
    if !ir
        .declaration
        .params
        .iter()
        .any(|param| param.index == register)
    {
        let mut position = ir.declaration.params.len();
        while ir
            .declaration
            .params
            .iter()
            .any(|param| param.name == format!("a{position}"))
        {
            position += 1;
        }
        ir.declaration.params.push(vlk_types::types::Param {
            index: register,
            name: format!("a{position}"),
            ty: CType::U64,
        });
    }
    if !returns_pointer {
        ir.declaration.ret_type = CType::Void;
    }
}

/// A word of a declared result that is a declared argument the code leaves
/// in its register is a parameter, though nothing else reads it.
fn add_returned_parameters(ir: &mut FunctionIr) {
    let Some(Ok(binding)) = ir
        .declaration
        .signature
        .as_ref()
        .map(|signature| &signature.abi)
    else {
        return;
    };
    if binding.convention.splits_wide_arguments() {
        return;
    }
    fn registers(value: &ValueAbi) -> Vec<RegisterIndex> {
        let Passing::Direct(pieces) = &value.passing else {
            return Vec::new();
        };
        pieces
            .iter()
            .filter_map(|piece| match piece.location {
                AbiLocation::Register(register) => Some(register),
                AbiLocation::Stack(_) => None,
            })
            .collect()
    }
    let returned: Vec<RegisterIndex> = binding.result.iter().flat_map(registers).collect();
    let passed: Vec<RegisterIndex> = binding.arguments.iter().flat_map(registers).collect();
    let order = |register: RegisterIndex| passed.iter().position(|passed| *passed == register);
    for &register in returned.iter().filter(|register| passed.contains(register)) {
        if ir
            .declaration
            .params
            .iter()
            .any(|param| param.index == register)
        {
            continue;
        }
        let at = ir
            .declaration
            .params
            .iter()
            .position(|param| order(param.index) > order(register))
            .unwrap_or(ir.declaration.params.len());
        let name = (0..)
            .map(|position| format!("a{position}"))
            .find(|name| {
                ir.declaration
                    .params
                    .iter()
                    .all(|param| param.name != *name)
            })
            .expect("a free name");
        ir.declaration.params.insert(
            at,
            vlk_types::types::Param {
                index: register,
                name,
                ty: CType::U64,
            },
        );
    }
}

/// Ends in a trap each return of a function known never to reach one, which its code has
/// after what faults, as a store to address zero does.
fn never_return(blocks: &mut [Block]) {
    for stmt in blocks.iter_mut().flat_map(|block| &mut block.stmts) {
        if matches!(stmt.kind, StmtKind::Ret { .. }) {
            stmt.kind = Stmt::trap().kind;
        }
    }
}

pub(super) fn lift_function(program: &Program, function: &Function) -> Result<Lifted, LiftError> {
    let image = program.image();
    let size = size_of(image, function);
    let extent = function.addr..function.addr.saturating_add(size);
    let landing_pads = image.landing_pads_of(extent.clone());
    let searched = Searched {
        addr: function.addr,
        size,
        starts: &exception_starts(&landing_pads, extent),
        unpaired: false,
    };
    let (mut blocks, tables) = lift_with_tables(
        program,
        searched,
        &|target| summary::summary(program, target),
        &|starts, summaries| {
            crate::analysis::lifts::lift_knowing(program, function.addr, size, starts, summaries)
        },
    )?;
    if function.size.is_some() && searched.starts.is_empty() && tables.starts.is_empty() {
        crate::analysis::lifts::note_repeats(program, function.addr, &blocks);
    }
    let go = image.go_code(function.addr);
    if go {
        drop_stack_growth_check(&mut blocks, image);
        drop_goroutine_reloads(&mut blocks, image.isa);
        initialize_zero_register(&mut blocks, image.isa);
    }
    receive_exceptions(
        &mut blocks,
        &landing_pads,
        lift::convention_of(program, function.addr),
    );
    if !landing_pads.is_empty() {
        for stmt in blocks.iter_mut().flat_map(|block| &mut block.stmts) {
            if let Some(at) = stmt.at
                && let Some(call) = stmt.call_mut()
            {
                call.pushed_args = image.arguments_pushed_at(at);
            }
        }
    }
    tail_calls_through_pointers(&mut blocks, image, function.addr);
    indirect::resolve(&mut blocks, &landing_pads, program);
    if image.isa.mips() {
        keep_registers_read_after_calls(&mut blocks);
    }
    let shown_places = crate::analysis::word_calls::stated(program, function.addr).is_none();
    let declaration = crate::analysis::word_calls::declared(program, function.addr)
        .or_else(|| super::wide_values::declaration(program, function.addr));
    let types = declaration.as_ref().map(|declaration| &declaration.types);
    let float_abi = crate::conventions::runtime::declared_float_abi(
        image,
        function.addr,
        types.is_some_and(|types| types.variadic),
    );
    let declared_signature = types.and_then(|types| {
        let mut signature = crate::conventions::declared::declaration(types, float_abi)?;
        if abi::in_narrow_registers(program, function.addr, types) {
            signature.abi = Err(vlk_types::types::AbiIssue::UnsupportedProfile);
        }
        Some(signature)
    });
    let inferred = if types.is_none() {
        crate::analysis::word_calls::definition_types(program, function.addr)
    } else {
        None
    };
    if crate::conventions::named::by_name(image, function.addr).noreturn {
        never_return(&mut blocks);
    }
    let declared = declared_result::declared_result(program, function.addr);
    // A function of Go's assembly ABI returns what it writes past its
    // arguments.
    let stack_results = returned_on_stack(program, function.addr);
    let returned = register_return(
        program,
        function,
        &mut blocks,
        declared.as_ref(),
        !stack_results.is_empty(),
        float_abi,
    );
    // The scalar results of conventions of 32-bit words are found above.
    let bound = match declared_signature.as_ref().map(|signature| &signature.abi) {
        Some(Ok(binding))
            if !binding.convention.splits_wide_arguments()
                || binding.result.as_ref().is_some_and(|value| value.aggregate) =>
        {
            declared_return(binding)
        }
        _ => None,
    };
    let mut second_word = None;
    if let Some(value) = bound.or(returned.value) {
        set_returns(&mut blocks, &value);
    } else if !returned.several.is_empty() {
        return_several(&mut blocks, image.isa, &returned.several);
    } else if returned.ty.is_none()
        && crate::analysis::word_calls::function_types(program, function.addr).is_none()
    {
        second_word = tell_second_word(program, function.addr, &mut blocks);
    }
    super::wide_calls::hand_on(program, &mut blocks);
    super::wide_calls::hand_on_upper(program, function.addr, &mut blocks);
    let floats = super::import_arguments::pass_floats(program, function.addr, &mut blocks);
    super::wide_values::halves::pass(program, function.addr, &mut blocks, 1);
    jump_table::drop_data(&mut blocks, &tables.found, &landing_pads);
    if matches!(image.isa, Isa::I386 | Isa::X86_64) {
        crate::passes::x87::drop_unread(&mut blocks);
    }
    // Code no path reaches, through the calls' landing pads too, is dead; so is
    // a linkage stub's code for binding its import on first use. Exception
    // handlers other than landing pads enter code no modeled edge reaches.
    if go || image.exception_handlers.is_empty() || function.is_import_stub() {
        drop_unreached(&mut blocks, &landing_pads);
    }
    let unseen = super::import_arguments::handed_unseen(
        program,
        &|target| summary::summary(program, target),
        &blocks,
    );
    super::import_arguments::hand_on(program, unseen, &mut blocks);
    let mut signature = recover_signature(program, function, &blocks, &landing_pads);
    signature::hand_on_pointers(&blocks, image.isa, &mut signature.params, &|target| {
        summary::parameter_kinds(program, target).pointers
    });
    signature::hand_on_strings(&blocks, image.isa, &mut signature.params, &|target| {
        summary::parameter_kinds(program, target).strings
    });
    // Read only now, the results are no arguments to the signature.
    if let Some(first) = stack_results.first() {
        let returned = match stack_results.as_slice() {
            [only] => only.clone(),
            all => Expr::Apply {
                op: Operation::Results,
                args: all.into(),
            },
        };
        set_returns(&mut blocks, &returned);
        // Go's wider results are mostly `int` and `int32`, a byte one a `bool`.
        if let Expr::Load { width, .. } = first {
            signature.ret = CType::int(*width, *width > 1);
        }
    }
    fill_named(program, function.addr, &mut signature);
    let (stack_params, structures) = stack_parameters(&signature, function, program);
    let double_arguments = super::import_arguments::listed_doubles(program, &blocks, &floats);
    super::import_arguments::pass_low_halves(program, &mut blocks);
    let convention = lift::convention_of(program, function.addr);
    let mut ir = FunctionIr::new(image.isa, convention, blocks);
    ir.addr = function.addr;
    ir.name = function.name.clone();
    ir.size = size;
    ir.big_endian = image.byte_order() == Some(object::Endianness::Big);
    ir.float_abi = float_abi;
    ir.code.landing_pads = landing_pads;
    ir.calls.double_arguments = double_arguments;
    ir.declaration.params = signature.params;
    ir.declaration.unset = signature.unset;
    if let Some(types) = types {
        let passes = |register: &RegisterIndex| {
            crate::conventions::declared::passes_in(types, convention, *register)
        };
        ir.declaration.unset.retain(|register| !passes(register));
    }
    ir.declaration.stack_params = stack_params;
    ir.declaration.ret_type = returned
        .ty
        .unwrap_or_else(|| inferred.map_or(signature.ret, |(_, ret)| ret));
    ir.declaration.signature = declared_signature;
    ir.declaration.shown_places = shown_places;
    ir.declaration.open_vector =
        super::wide_values::of(program, function.addr).and_then(|values| values.open.clone());
    ir.declaration.second_word = second_word;
    ir.declaration.stack_removed = lift::callee_cleanup(program, function.addr);
    ir.types.accesses = signature.accesses;
    ir.types.structures = structures;
    ir.types.signed_params = signature.signed.into_iter().collect();
    ir.frame.stack_spills = vlk_loader::loader::go::stack_spills(image, function.addr);
    ir.frame.entry_alignment = entry_alignment(program, function.addr);
    if let Some(declaration) = &declaration {
        ir.types.debug_globals = declaration.unit.globals.clone();
    }
    if let Some(types) = types {
        ir.code.debug_registers = types.registers.clone();
        ir.frame.debug_locals = types.locals.clone();
        place_locals(&mut ir, &types.locals_from_body);
    }
    clear_direction(&mut ir);
    super::extensions::apply(image, &mut ir);
    super::realigned::choose_alignment(&mut ir);
    super::allocations::recover(&mut ir);
    super::extensions::narrow_stack_reads(image, &mut ir);
    add_indirect_result_parameter(&mut ir);
    add_returned_parameters(&mut ir);
    super::runtime::apply(&mut ir, program);
    split_at_unwinding_calls(&mut ir);
    super::call_arguments::tell_result_addresses(&mut ir, program);
    ir.frame.returns_moved = vlk_ir::ir::frame::returns_moved(&ir);
    Ok(Lifted {
        ir,
        declared: declaration,
    })
}

/// Adds the variables that count from the stack pointer as the prologue leaves it, where the
/// code says how far that is from its value on entry.
fn place_locals(ir: &mut FunctionIr, locals: &[(u64, DebugLocal)]) {
    if locals.is_empty() {
        return;
    }
    let displacements = vlk_ir::ir::frame::displacements(ir);
    let moved = |address: u64| {
        let (index, block) = ir
            .code
            .blocks
            .iter()
            .enumerate()
            .filter(|(_, block)| block.start <= address)
            .max_by_key(|(_, block)| block.start)?;
        let before = |stmt: &Stmt| stmt.at.is_none_or(|at| at < address);
        let position = block.stmts.iter().take_while(|stmt| before(stmt)).count();
        displacements[index][position]
    };
    let placed: Vec<DebugLocal> = locals
        .iter()
        .filter_map(|(address, local)| {
            let slot = local.slot.checked_add(moved(*address)?)?;
            slot.checked_add_unsigned(local.size)?;
            Some(DebugLocal {
                slot,
                ..local.clone()
            })
        })
        .collect();
    ir.frame.debug_locals.extend(placed);
}

/// Enters a function that sets the x86 direction flag with it clear.
fn clear_direction(ir: &mut FunctionIr) {
    let direction = vlk_ir::ir::temporaries::DIRECTION;
    let written = |stmt: &Stmt| matches!(&stmt.kind, StmtKind::Assign { dest, .. } if dest.index == direction);
    if ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(written)
    {
        let flag = vlk_ir::ir::RegRef {
            index: direction,
            width: 64,
        };
        let clear = Stmt::assign(flag, Expr::number(0));
        ir.entry_statements().insert(0, clear);
    }
}

/// The kernel enters an ELF entry point with the stack pointer at the argument count,
/// which the x86-64 ABI aligns to 16 bytes.
pub(super) fn entry_alignment(
    program: &Program,
    addr: u64,
) -> Option<vlk_types::types::EntryAlignment> {
    let image = program.image();
    use vlk_base::target::{Format, Isa};
    if image.entry == Some(addr) {
        match image.format {
            Format::Raw => return None,
            Format::Elf if image.isa == Isa::X86_64 => {
                return Some(vlk_types::types::EntryAlignment {
                    residue: 0,
                    modulus: 16,
                });
            }
            _ => {}
        }
    }
    crate::lift::convention_of(program, addr).entry_alignment()
}
