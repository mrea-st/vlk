use rustc_hash::FxHashSet;

use vlk_base::error::LiftError;
use vlk_base::target::Isa;
use vlk_ir::ir::{Block, Call, Expr, FunctionIr, Operation, Stmt, StmtKind};
use vlk_loader::loader::{Function, Image};
use vlk_program::program::Program;
use vlk_types::types::{
    AbiLocation, CType, Passing, Precision, SignatureAbi, StackParam, Structure, ValueAbi,
};

use super::dead_code::drop_unreached;
use super::exceptions::{exception_starts, receive_exceptions, split_at_unwinding_calls};
use super::float_result::{float_result_of, float_return_slot};
use super::go_entry::{drop_stack_growth_check, initialize_go_registers};
use super::mips_calls::keep_registers_read_after_calls;
use super::x87_result::{self, X87Result};
use super::{UNKNOWN_SIZE, abi, go_types, indirect, jump_table, results, signature, summary};
use crate::lift;

pub(super) struct Lifted {
    pub(super) ir: FunctionIr,
    pub(super) estimated_tables: bool,
    pub(super) types: Option<vlk_loader::loader::dwarf::FunctionTypes>,
}

/// The prologue scan takes a jump table case, which follows a return, for a function
/// start; this folds such cases back into their functions.
pub fn absorb_jump_table_cases(program: &mut Program) {
    for _ in 0..4 {
        let functions: Vec<_> = program
            .image()
            .functions
            .values()
            .filter(|function| {
                function
                    .sources
                    .contains(&vlk_loader::loader::NameSource::Prologue)
            })
            .collect();
        let found = vlk_base::parallel::map(&functions, |function| {
            let mut cases = FxHashSet::default();
            let size = function.size.unwrap_or(UNKNOWN_SIZE);
            // Function extents are still settling, so no callee is summarized yet.
            let Ok(blocks) =
                lift::lift_with(program, function.addr, size, &FxHashSet::default(), &|_| {
                    vlk_program::program::Summary::default()
                })
            else {
                return cases;
            };
            let reach = function.addr..function.addr.saturating_add(0x1_0000);
            for table in jump_table::recover(&blocks, program, reach) {
                cases.extend(
                    table
                        .targets()
                        .into_iter()
                        .filter(|target| *target != function.addr),
                );
            }
            cases
        });
        let mut cases = FxHashSet::default();
        for found in found {
            cases.extend(found);
        }
        let (dropped, _) = program.rename(|image| {
            let scan = crate::lift::scan(image.isa);
            image.drop_scanned_starts(&cases, scan)
        });
        if !dropped {
            return;
        }
    }
}

pub(super) fn stack_results(program: &Program, addr: u64) -> Vec<vlk_ir::ir::Expr> {
    let image = program.image();
    let convention = crate::lift::convention_of(program, addr);
    let Some(start) = convention.stack_arguments() else {
        return Vec::new();
    };
    let sp = vlk_arch::arch::stack_pointer(image.isa);
    summary::summary(program, addr)
        .stack_results
        .iter()
        .take_while(|(_, width)| *width != 0)
        .map(|(offset, width)| vlk_ir::ir::Expr::Load {
            addr: Box::new(vlk_ir::ir::Expr::bin(
                vlk_ir::ir::BinOp::Add,
                vlk_ir::ir::Expr::reg(sp, 64),
                vlk_ir::ir::Expr::Const(start as u64 + u64::from(*offset)),
            )),
            width: *width,
            signed: false,
        })
        .collect()
}

/// A jump through a pointer read from memory, or a register the block never sets, is
/// a tail call; one to a computed address or with the stack off its entry height stays.
pub(super) fn tail_calls_through_pointers(
    blocks: &mut [vlk_ir::ir::Block],
    switched: &FxHashSet<u64>,
    image: &Image,
    addr: u64,
) {
    let convention = lift::language_convention(image, addr);
    let heights = crate::lift::stack_heights(blocks, image.isa);
    for (block, height) in blocks.iter_mut().zip(heights) {
        if switched.contains(&block.start) || height.is_some_and(|height| height != 0) {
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
                Expr::Load { .. } => break true,
                Expr::Bin {
                    op: vlk_ir::ir::BinOp::And,
                    lhs,
                    rhs,
                } if image.isa == vlk_base::target::Isa::Arm32
                    && matches!(rhs.as_ref(), Expr::Const(0xffff_ffff | 0xffff_fffe)) =>
                {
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
        let at = block.stmts.pop().and_then(|stmt| stmt.origin());
        block.stmts.push(Stmt {
            at,
            kind: StmtKind::Call(Call {
                through: Some(through),
                outputs: vlk_ir::ir::fallback_call_outputs(convention, image.isa, None),
                ..Call::new(vlk_types::types::CallKind::Tail, convention)
            }),
        });
        block
            .stmts
            .push(Stmt::ret(crate::lift::returned(image.isa)));
    }
}

/// On MIPS a table's address may be kept in a frame slot, read once the tables found
/// so far say where the other jumps go; then tables are looked for again.
pub(super) fn recover_tables(
    program: &Program,
    blocks: &mut [vlk_ir::ir::Block],
    extent: std::ops::Range<u64>,
) -> Vec<jump_table::Recovered> {
    let image = program.image();
    let mut tables = jump_table::recover(blocks, program, extent.clone());
    if image.isa.mips() {
        for _ in 0..4 {
            let known: Vec<(u64, Vec<u64>)> = tables
                .iter()
                .map(|table| (table.block_start, table.targets()))
                .collect();
            if !lift::mips32::fold_table_slots(image, blocks, &FxHashSet::default(), &known) {
                break;
            }
            tables = jump_table::recover(blocks, program, extent.clone());
        }
    }
    tables
}

/// The blocks lifted from `starts`, lifted again from the targets of the jump tables
/// they hold until no new one turns up, with those tables.
pub(super) fn lift_with_tables<E>(
    program: &Program,
    extent: std::ops::Range<u64>,
    mut starts: FxHashSet<u64>,
    mut lift: impl FnMut(&FxHashSet<u64>) -> Result<Vec<Block>, E>,
) -> Result<(Vec<Block>, Vec<jump_table::Recovered>), E> {
    let blocks = lift(&starts)?;
    tables_of(program, extent, &mut starts, blocks, lift)
}

/// As `lift_with_tables`, from the blocks already lifted from `starts`.
pub(super) fn tables_of<E>(
    program: &Program,
    extent: std::ops::Range<u64>,
    starts: &mut FxHashSet<u64>,
    mut blocks: Vec<Block>,
    mut lift: impl FnMut(&FxHashSet<u64>) -> Result<Vec<Block>, E>,
) -> Result<(Vec<Block>, Vec<jump_table::Recovered>), E> {
    let mut tables = recover_tables(program, &mut blocks, extent.clone());
    for _ in 0..4 {
        let found: FxHashSet<u64> = tables
            .iter()
            .flat_map(jump_table::Recovered::targets)
            .collect();
        if found.is_subset(starts) {
            break;
        }
        starts.extend(found);
        blocks = lift(starts)?;
        tables = recover_tables(program, &mut blocks, extent.clone());
    }
    Ok((blocks, tables))
}

pub(super) fn set_returns(blocks: &mut [Block], returned: &Expr) {
    for stmt in blocks.iter_mut().flat_map(|block| &mut block.stmts) {
        if let StmtKind::Ret { value, .. } = &mut stmt.kind {
            *value = returned.clone();
        }
    }
}

struct RegisterReturn {
    float: Option<Precision>,
    /// A `long double` on the x87 stack that no declaration names.
    extended: bool,
    ignored: bool,
}

fn settle_register_return(
    program: &Program,
    function: &Function,
    blocks: &mut [Block],
    declared: Option<&CType>,
    stack_results: bool,
    abi: vlk_base::target::FloatAbi,
) -> RegisterReturn {
    let image = program.image();
    let declared_bits = declared.map(|ty| lift::pairs32::passed_as(ty, abi));
    if vlk_arch::arch::register_pairs(image.isa)
        && declared_bits.as_ref().is_some_and(lift::pairs32::wide)
    {
        let (low, high) = lift::pairs32::result_registers(image);
        set_returns(
            blocks,
            &lift::pairs32::join(Expr::reg(low, 32), Expr::reg(high, 32)),
        );
    }
    let x87 = match declared {
        None if !stack_results => x87_result::x87_result(program, function.addr, blocks),
        _ => None,
    };
    if x87.is_none() {
        // What the x87 stack holds is no result of this function.
        for stmt in blocks.iter_mut().flat_map(|block| &mut block.stmts) {
            if let StmtKind::Ret { value, .. } = &mut stmt.kind
                && x87_result::returns_extended(value)
            {
                *value = lift::returned(image.isa);
            }
        }
    }
    // A function returning a float returns it in xmm0 or v0.
    let float = match declared {
        None if let Some(X87Result::Float(precision)) = x87 => Some(precision),
        Some(_) => declared_bits.as_ref().and_then(CType::precision),
        None if stack_results => None,
        None => float_result_of(blocks, program, function.addr, &|target| {
            summary::summary(program, target).float_return
        }),
    };
    // A PowerPC float register holds a float result as a double.
    let float = match float {
        Some(_) if image.isa.powerpc() => Some(Precision::Double),
        float => float,
    };
    // Without debug info, a function whose callers all ignore the return register returns
    // nothing; a linkage stub returns what its library function does. A Go function
    // returns as many values as its callers read.
    let further = if x87.is_none()
        && (image.go_code(function.addr) || declared.is_none())
        && float.is_none()
        && !stack_results
    {
        results::further_results(program, function.addr)
    } else {
        0
    };
    // A Go function returns what its debug information says, a method also
    // what the method table of its type says.
    let listed = if float.is_none() && !stack_results {
        results::stated_results(image, function.addr)
    } else {
        None
    };
    let ignored = declared.is_none()
        && x87.is_none()
        && float.is_none()
        && !stack_results
        && further == 0
        && !function.is_import_stub()
        && match listed {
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
    if declared == Some(&CType::Void) || ignored {
        set_returns(blocks, &Expr::constant(0));
    }
    // ARM returns a float a declaration types in s0 or d0. Without one, its
    // code tells too little of a value's precision to find a float result.
    let slot = match image.isa {
        vlk_base::target::Isa::Arm32 => Some(vlk_arch::arch::arm32::D0),
        isa => float_return_slot(isa),
    };
    if let (Some(precision), Some(slot)) = (float, slot) {
        set_returns(blocks, &Expr::reg(slot, precision.bits()));
    }
    if let (Some(precision), Isa::I386) = (float, image.isa) {
        set_returns(blocks, &lift::x87_float_result(precision));
    }
    let extended = x87 == Some(X87Result::Extended);
    if extended
        || declared.is_some_and(CType::is_long_double)
            && matches!(image.isa, Isa::I386 | Isa::X86_64)
            && vlk_arch::arch::DataModel::of(image.isa, image.format).long_double > 8
    {
        let word = vlk_arch::arch::pointer_bytes(image.isa) * 8;
        set_returns(blocks, &lift::x87_long_double_result(word));
    }
    if further > 0 {
        let convention = lift::language_convention(image, function.addr);
        let returned: Vec<Expr> = convention.results()[..=further]
            .iter()
            .map(|register| Expr::reg(*register, 64))
            .collect();
        for stmt in blocks.iter_mut().flat_map(|block| &mut block.stmts) {
            if let StmtKind::Ret { value, .. } = &mut stmt.kind
                && matches!(value, Expr::Reg { .. })
            {
                *value = Expr::Apply {
                    op: Operation::Results,
                    args: returned.clone(),
                };
            }
        }
    }
    RegisterReturn {
        float,
        extended,
        ignored,
    }
}

/// None when a piece of the result is on the stack.
fn declared_return(binding: &SignatureAbi) -> Option<Expr> {
    match binding.result.as_ref().map(|value| &value.passing) {
        Some(Passing::Direct(pieces)) => {
            let values: Option<Vec<_>> = pieces
                .iter()
                .map(|piece| match piece.location {
                    AbiLocation::Register(register) => Some(lift::pairs32::result_register(
                        binding.convention,
                        register,
                        piece.bytes,
                    )),
                    AbiLocation::Stack(_) => None,
                })
                .collect();
            values.map(|args| Expr::Apply {
                op: Operation::Results,
                args,
            })
        }
        Some(Passing::Indirect {
            returned_pointer, ..
        }) => Some(
            returned_pointer.map_or_else(|| Expr::constant(0), |register| Expr::reg(register, 64)),
        ),
        None => Some(Expr::constant(0)),
    }
}

fn recover_signature(
    program: &Program,
    function: &Function,
    blocks: &[Block],
    landing_pads: &[(u64, Vec<(u64, u64)>)],
) -> signature::Signature {
    let image = program.image();
    let mut signature = signature::recover_for(
        program,
        function,
        blocks,
        landing_pads,
        signature::Typing::Typed,
    );
    // Go lists the registers that pass a function's arguments: one read
    // past them, as one handed on to a callee is, is no parameter.
    if let Some(listed) = vlk_loader::loader::go::argument_registers(image, function.addr) {
        let arguments = lift::convention_of(program, function.addr).arguments();
        signature.params.retain(|param| {
            param.name == "closure"
                || arguments
                    .iter()
                    .position(|register| *register == param.index)
                    .is_none_or(|position| position < listed)
        });
    }
    signature
}

fn stack_parameters(
    signature: &signature::Signature,
    function: &Function,
    image: &Image,
) -> (Vec<StackParam>, Vec<Structure>) {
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
        let name = format!(
            "{}_a{position}",
            vlk_types::types::structure_prefix(function.name.as_deref(), function.addr)
        );
        let structure = Structure {
            name: name.clone(),
            fields: vec![(0, CType::I64), (8, CType::I64)],
            size: None,
            elements: Vec::new(),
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
            let name = format!(
                "{}_a{position}",
                vlk_types::types::structure_prefix(function.name.as_deref(), function.addr)
            );
            let structure = Structure {
                name: name.clone(),
                fields: signature
                    .stack
                    .iter()
                    .map(|offset| ((offset - first) as u64, CType::I64))
                    .collect(),
                size: None,
                elements: Vec::new(),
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
        .declared_signature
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
    ir.accesses.retain(|access| access.register != register);
    if !ir.params.iter().any(|param| param.index == register) {
        let mut position = ir.params.len();
        while ir
            .params
            .iter()
            .any(|param| param.name == format!("a{position}"))
        {
            position += 1;
        }
        ir.params.push(vlk_types::types::Param {
            index: register,
            name: format!("a{position}"),
            ty: CType::U64,
        });
    }
    if !returns_pointer {
        ir.ret_type = CType::Void;
    }
}

/// A word of a declared result that is a declared argument the code leaves
/// in its register is a parameter, though nothing else reads it.
fn add_returned_parameters(ir: &mut FunctionIr) {
    let Some(Ok(binding)) = ir
        .declared_signature
        .as_ref()
        .map(|signature| &signature.abi)
    else {
        return;
    };
    if binding.convention == vlk_types::types::Convention::Aapcs32 {
        return;
    }
    fn registers(value: &ValueAbi) -> Vec<u16> {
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
    let returned: Vec<u16> = binding.result.iter().flat_map(registers).collect();
    let passed: Vec<u16> = binding.arguments.iter().flat_map(registers).collect();
    let order = |register: u16| passed.iter().position(|passed| *passed == register);
    for &register in returned.iter().filter(|register| passed.contains(register)) {
        if ir.params.iter().any(|param| param.index == register) {
            continue;
        }
        let at = ir
            .params
            .iter()
            .position(|param| order(param.index) > order(register))
            .unwrap_or(ir.params.len());
        let name = (0..)
            .map(|position| format!("a{position}"))
            .find(|name| ir.params.iter().all(|param| param.name != *name))
            .expect("a free name");
        ir.params.insert(
            at,
            vlk_types::types::Param {
                index: register,
                name,
                ty: CType::U64,
            },
        );
    }
}

pub(super) fn lift_function(program: &Program, function: &Function) -> Result<Lifted, LiftError> {
    let image = program.image();
    let size = function.size.unwrap_or(UNKNOWN_SIZE);
    let extent = function.addr..function.addr.saturating_add(size);
    let landing_pads = image.landing_pads_of(extent.clone());
    let pads: FxHashSet<u64> = landing_pads.iter().map(|(pad, _)| *pad).collect();
    let starts = exception_starts(&landing_pads, extent.clone());
    let (mut blocks, tables) = match lift_with_tables(program, extent, starts, |starts| {
        lift::lift(program, function.addr, size, starts)
    }) {
        Ok(lifted) => lifted,
        Err(error) => return Err(error),
    };
    let go = image.go_code(function.addr);
    if go {
        drop_stack_growth_check(&mut blocks, image);
        initialize_go_registers(&mut blocks, image.isa);
    }
    receive_exceptions(&mut blocks, &pads, image.isa);
    if !landing_pads.is_empty() {
        for stmt in blocks.iter_mut().flat_map(|block| &mut block.stmts) {
            if let Stmt {
                at: Some(at),
                kind: StmtKind::Call(Call { pushed_args, .. }),
            } = stmt
            {
                *pushed_args = image.arguments_pushed_at(*at);
            }
        }
    }
    let switched: FxHashSet<u64> = tables.iter().map(|table| table.block_start).collect();
    tail_calls_through_pointers(&mut blocks, &switched, image, function.addr);
    indirect::resolve(&mut blocks, &landing_pads, program);
    if image.isa.mips() {
        keep_registers_read_after_calls(&mut blocks);
    }
    let types = lift::pairs32::function_types(program, function.addr);
    let float_abi = lift::soft_float::declared_float_abi(
        image,
        function.addr,
        types.as_ref().is_some_and(|types| types.variadic),
    );
    let declared_signature = types
        .as_ref()
        .and_then(|types| abi::declaration(types, float_abi));
    let inferred = if types.is_none() {
        lift::pairs32::definition_types(program, function.addr)
    } else {
        None
    };
    // A runtime function's known declaration says what it returns, Go's
    // as the runtime of the image passes it.
    let runtime = if go {
        go_types::runtime(program, function.addr)
    } else if types.is_none() && !function.is_import_stub() {
        function
            .name
            .as_deref()
            .and_then(vlk_prototypes::prototypes::runtime)
    } else {
        None
    };
    let typed = image
        .wasm
        .as_ref()
        .and_then(|module| module.type_at(function.addr))
        .and_then(lift::wasm::result_type);
    let declared = types
        .as_ref()
        .and_then(|types| types.ret.as_ref())
        .or(typed.as_ref())
        .or_else(|| inferred.as_ref().map(|(_, ret)| ret))
        .or_else(|| runtime.map(|prototype| &prototype.ret));
    // A function of Go's assembly ABI returns what it writes past its
    // arguments.
    let stack_results = stack_results(program, function.addr);
    let RegisterReturn {
        float: float_return,
        extended,
        ignored,
    } = settle_register_return(
        program,
        function,
        &mut blocks,
        declared,
        !stack_results.is_empty(),
        float_abi,
    );
    // The ARM standard's scalar results are settled above.
    if let Some(Ok(binding)) = declared_signature.as_ref().map(|signature| &signature.abi)
        && (binding.convention != vlk_types::types::Convention::Aapcs32
            || binding.result.as_ref().is_some_and(|value| value.aggregate))
        && let Some(returned) = declared_return(binding)
    {
        set_returns(&mut blocks, &returned);
    }
    jump_table::apply(&mut blocks, &tables);
    jump_table::drop_data(&mut blocks, &tables, &landing_pads);
    if matches!(image.isa, Isa::I386 | Isa::X86_64) {
        crate::passes::x87::drop_unread(&mut blocks);
    }
    // Code no path reaches, through the calls' landing pads too, is dead; so is
    // a linkage stub's code for binding its import on first use. Exception
    // handlers other than landing pads enter code no modeled edge reaches.
    if go || image.exception_handlers.is_empty() || function.is_import_stub() {
        drop_unreached(&mut blocks, &landing_pads);
    }
    super::import_arguments::hand_on(program, &mut blocks);
    let mut signature = recover_signature(program, function, &blocks, &landing_pads);
    // Go's runtime metadata types its arguments.
    if !go {
        signature::hand_on_pointers(&blocks, image.isa, &mut signature.params, &|target| {
            summary::parameter_kinds(program, target).pointers
        });
    }
    signature::hand_on_strings(&blocks, image.isa, &mut signature.params, &|target| {
        summary::parameter_kinds(program, target).strings
    });
    // Read only now, the results are no arguments to the signature.
    if let Some(first) = stack_results.first() {
        let returned = match stack_results.as_slice() {
            [only] => only.clone(),
            all => Expr::Apply {
                op: Operation::Results,
                args: all.to_vec(),
            },
        };
        set_returns(&mut blocks, &returned);
        // Go's wider results are mostly `int` and `int32`, a byte one a `bool`.
        if let Expr::Load { width, .. } = first {
            signature.ret = CType::int(*width, *width > 1);
        }
    }
    let (stack_params, structures) = stack_parameters(&signature, function, image);
    let mut ir = FunctionIr {
        isa: image.isa,
        convention: lift::convention_of(program, function.addr),
        stack_removed: lift::callee_cleanup(program, function.addr),
        params: signature.params,
        declared_signature,
        stack_params,
        stack_spills: vlk_loader::loader::go::stack_spills(image, function.addr),
        debug_globals: types
            .as_ref()
            .map(|types| types.globals.clone())
            .unwrap_or_default(),
        constant_tables: Vec::new(),
        debug_registers: types
            .as_ref()
            .map(|types| types.registers.clone())
            .unwrap_or_default(),
        debug_locals: types
            .as_ref()
            .map(|types| types.locals.clone())
            .unwrap_or_default(),
        variadic: false,
        ret_type: match float_return {
            _ if ignored => CType::Void,
            Some(precision) => CType::Named(precision.name().to_owned()),
            None if extended => CType::Named("long double".to_owned()),
            None => inferred.map_or(signature.ret, |(_, ret)| ret),
        },
        accesses: signature.accesses,
        members: Vec::new(),
        embedded_members: Vec::new(),
        union_members: Vec::new(),
        definitions: Vec::new(),
        structures,
        shared_structures: std::collections::BTreeSet::new(),
        signed_params: signature.signed.into_iter().collect(),
        landing_pads,
        pointer_values: Vec::new(),
        addresses: Default::default(),
        numbers: Default::default(),
        saved_slots: Vec::new(),
        slot_types: Default::default(),
        frame_bottom: 0,
        entry_alignment: entry_alignment(program, function.addr),
        entry_extensions: Default::default(),
        result_extensions: Default::default(),
        callee_signatures: Default::default(),
        untyped_parameters: Default::default(),
        wide_parameters: Default::default(),
        big_endian: image.byte_order() == Some(object::Endianness::Big),
        float_abi,
        callee_results: Default::default(),
        callee_composites: Default::default(),
        callee_named_arguments: Default::default(),
        callee_result_addresses: Default::default(),
        callee_float_returns: Default::default(),
        pointer_calls: Default::default(),
        listed_callees: Default::default(),
        callee_floats: Default::default(),
        callee_float_bits: Default::default(),
        undecided_calls: Default::default(),
        double_arguments: Default::default(),
        value_types: std::collections::BTreeMap::new(),
        variable_registers: std::collections::BTreeMap::new(),
        frame_objects: Default::default(),
        addr: function.addr,
        name: function.name.clone(),
        size,
        blocks,
    };
    ir.entry_extensions = super::extensions::entry(image, &ir);
    ir.result_extensions = super::extensions::results(image, &ir);
    super::realigned::choose_alignment(&mut ir);
    super::extensions::narrow_stack_reads(image, &mut ir);
    add_indirect_result_parameter(&mut ir);
    add_returned_parameters(&mut ir);
    go_types::apply_runtime_signature(&mut ir, program);
    // Its callers take what a runtime function returns from its known
    // declaration; so does its definition.
    if !go
        && ir.declared_signature.is_none()
        && !function.is_import_stub()
        && let Some(prototype) = function
            .name
            .as_deref()
            .and_then(vlk_prototypes::prototypes::runtime)
    {
        ir.ret_type = prototype.ret.clone();
    }
    split_at_unwinding_calls(&mut ir);
    Ok(Lifted {
        ir,
        estimated_tables: tables.iter().any(|table| table.estimated),
        types,
    })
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
