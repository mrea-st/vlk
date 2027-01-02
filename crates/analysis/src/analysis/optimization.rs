use crate::analysis::word_calls::Declared;
use rustc_hash::FxHashSet;
use std::time::Instant;
use vlk_arch::arch::{RETURN, RegisterIndex};
use vlk_program::program::Program;
use vlk_prototypes::prototypes;

use crate::passes;
use vlk_base::deadline::passed;
use vlk_base::error::Error;
use vlk_base::target::Isa;
use vlk_ir::ir::temporaries::{X86_HELD, X86_HELD_COUNT, X86_READ};
use vlk_ir::ir::{Call, Expr, FunctionIr, Stmt, StmtKind};

use super::call_arguments::set_up_arguments;
use super::call_return::apply_call_return;
use super::dead_code::{drop_dead_constant_reads, drop_folded_away};
use super::indirect_result::name_indirect_result;
use super::lifted::Lifted;
use super::stack_protector::drop_stack_protector;
use super::{Analysis, constant_spills, go_types, refs, structures, summary, typing, variadic};

/// Runs the pass at `site` unless the time is up.
fn checked_in_time<R>(
    deadline: Option<Instant>,
    site: &'static str,
    ir: &mut FunctionIr,
    run: impl FnOnce(&mut FunctionIr) -> R,
) -> Result<R, Error> {
    passed(deadline)?;
    Ok(crate::observer::checked(site, ir, run))
}

pub(super) fn optimize(
    program: &Program,
    lifted: Lifted,
    deadline: Option<Instant>,
) -> Result<Analysis, Error> {
    let image = program.image();
    passed(deadline)?;
    let Lifted { mut ir, declared } = lifted;
    if summary::summary(program, ir.addr)
        .arguments
        .is_some_and(|arguments| arguments.further.is_some())
    {
        passes::va_list::kept::keep(&mut ir);
    }
    passes::x87::read_floats(&mut ir);
    if !vlk_arch::arch::x87_registers(ir.isa).is_empty() {
        crate::observer::checked("x87::drop_unread", &mut ir, |ir| {
            passes::x87::drop_unread(&mut ir.code.blocks);
        });
    }
    let consumed =
        crate::observer::checked("analysis::call_arguments::consumed_writes", &mut ir, |ir| {
            super::call_arguments::consumed_writes(ir, Some(program))
        });
    prepare_frame(&mut ir, image, declared.as_ref());
    let declared_parameters =
        declared.is_some() || super::runtime::declaration(program, ir.addr).is_some();
    let declared_return = declared
        .as_ref()
        .is_some_and(|declared| declared.types.ret.is_some())
        || super::runtime::declaration(program, ir.addr).is_some();
    let reached = vlk_ir::ir::cfg::Cfg::of(&ir);
    let (uniform_32, returned, mut simplification) =
        simplify_registers(&mut ir, program, &reached, deadline)?;
    split_into_variables(&mut ir, program, declared.as_ref(), &consumed, deadline)?;
    crate::observer::checked("analysis::tables::mark", &mut ir, |ir| {
        super::tables::mark(ir, image)
    });
    apply_types(
        &mut ir,
        program,
        declared,
        &uniform_32,
        returned.as_ref(),
        deadline,
    )?;
    recover_structures(&mut ir, program, declared_return, deadline)?;
    let mut references = settle_frame(&mut ir, program, deadline)?;
    ir.code.addresses = refs::addresses(&references);
    ir.types.pointer_values = pointer_arguments(&ir, program);
    apply_prototype_types(&mut ir, program, deadline)?;
    let (found, changed) = passes::deobfuscation::simplify(&mut ir);
    // A slot that became a variable may hold the constant that decides a branch.
    let dropped = checked_in_time(deadline, "analysis::drop_folded_away", &mut ir, |ir| {
        drop_folded_away(ir, image, &reached)
    })?;
    if dropped {
        // Code that went may have been what kept the stack pointer from being followed.
        passes::frame_slots::settle(&mut ir);
    }
    let ended = crate::observer::checked("analysis::ends::name", &mut ir, |ir| {
        super::ends::name(ir, image)
    });
    if changed || dropped || ended {
        references = refs::collect(&ir, program);
        ir.code.addresses = refs::addresses(&references);
    }
    simplification.add(found);
    crate::observer::checked("dce::drop_unread_state", &mut ir, |ir| {
        passes::dce::drop_unread_state(ir);
    });
    passes::dce::drop_unset(&mut ir);
    if !declared_parameters {
        crate::observer::checked("analysis::type_parameters", &mut ir, |ir| {
            let in_data = |place| image.section_at(place).is_some_and(|held| !held.executable);
            crate::types::pointer_parameters::type_parameters(
                ir,
                &|stmt| passed_pointers(stmt, program),
                &in_data,
            )
        });
    }
    super::callees::record(&mut ir, program);
    crate::observer::checked("import_arguments::mark_undecided", &mut ir, |ir| {
        super::import_arguments::mark_undecided(program, ir);
    });
    ir.code.constant_tables = super::constant_tables::constant_tables(&ir, image);
    let functions = refs::functions(&ir, image);
    ir.code.addresses.extend(functions);
    if !declared_return {
        crate::observer::checked("analysis::typing::widen_returned_address", &mut ir, |ir| {
            typing::widen_returned_address(ir)
        });
    }
    Ok(Analysis {
        ir,
        references,
        simplification,
    })
}

fn pass_declared(
    ir: &mut FunctionIr,
    image: &vlk_loader::loader::Image,
    declared: Option<&Declared>,
    rewritten: bool,
) {
    let pointer_arguments = |ir: &FunctionIr| crate::observer::Callees {
        pointer_arguments: super::call_arguments::declared_calls(ir, image, declared, rewritten)
            .into_iter()
            .filter_map(super::call_arguments::DeclaredCall::arguments)
            .collect(),
        ..Default::default()
    };
    crate::observer::checked_assuming(
        "analysis::call_arguments::pass_declared",
        ir,
        pointer_arguments,
        |ir| super::call_arguments::pass_declared(ir, image, declared, rewritten),
    );
}

fn prepare_frame(
    ir: &mut FunctionIr,
    image: &vlk_loader::loader::Image,
    declared: Option<&Declared>,
) {
    crate::observer::checked("analysis::pointer_calls::place_arguments", ir, |ir| {
        super::pointer_calls::place_arguments(ir, image, declared)
    });
    pass_declared(ir, image, declared, false);
    // Before the stack adjustments a call reads unseen, such as the push of an argument,
    // are dropped as dead.
    crate::observer::checked(
        "passes::format_arguments::count_variadic_arguments",
        ir,
        |ir| passes::format_arguments::count_variadic_arguments(ir, image),
    );
    if ir.isa == Isa::I386 {
        crate::observer::checked("analysis::call_arguments::place_stacked", ir, |ir| {
            let pointer = |target: Option<u64>| target.is_none().then_some(0);
            let words = declared.and_then(|declared| {
                crate::conventions::declared::own_words(
                    image,
                    ir.declaration.convention,
                    &declared.types,
                )
            });
            super::call_arguments::place_stacked(
                ir.isa,
                ir.declaration.convention,
                &ir.code.landing_pads,
                pointer,
                words,
                &mut ir.code.blocks,
            )
        });
    }
    if matches!(ir.isa, Isa::I386 | Isa::Arm32) {
        passes::frame_slots::settle(ir);
    }
}

fn simplify_registers(
    ir: &mut FunctionIr,
    program: &Program,
    reached: &vlk_ir::ir::cfg::Cfg,
    deadline: Option<Instant>,
) -> Result<
    (
        FxHashSet<RegisterIndex>,
        Option<super::returned_width::Returned>,
        passes::deobfuscation::Simplification,
    ),
    Error,
> {
    let narrow_return = |target| summary::summary(program, target).narrow_return;
    let (whole, returned) = crate::ssa::build(ir)
        .map(|ssa| {
            let whole = super::returned_width::returned_width(&ssa, &narrow_return);
            let with_words = super::returned_width::with_words;
            let returned = with_words(program, &ir, &ssa, ir.addr, whole.clone());
            (whole, returned)
        })
        .unzip();
    let mut uniform_32 = crate::observer::checked_assuming(
        "passes::widths::specialize_widths",
        ir,
        |ir| callees(ir, program),
        |ir| passes::widths::specialize_widths(ir, &narrow_return),
    );
    if whole != returned {
        uniform_32.extend(whole.into_iter().flat_map(|whole| whole.entered));
    }
    passed(deadline)?;
    passes::call_results::undefine_unset_reads(ir);
    let simplification = cleanup_before_split(ir, program, reached, deadline)?;
    Ok((uniform_32, returned, simplification))
}

fn split_into_variables(
    ir: &mut FunctionIr,
    program: &Program,
    declared: Option<&Declared>,
    consumed: &super::call_arguments::Consumed,
    deadline: Option<Instant>,
) -> Result<(), Error> {
    let image = program.image();
    // Guessed register arguments do not bound a callee's stack arguments.
    // Calls that save execution state can also reach the frame implicitly.
    let promote_slots = may_promote_frame_slots(ir, image);
    // Some pointers are followed only now that slots of the frame are variables.
    pass_declared(ir, image, declared, true);
    checked_in_time(deadline, "analysis::set_up_arguments", ir, |ir| {
        set_up_arguments(ir, Some(image), declared, consumed)
    })?;
    passed(deadline)?;
    passes::dce::dce(ir);
    // Every general register but the stack pointer splits, and the frame pointer only
    // while it does not address the frame; vector registers split per half.
    let general = registers_to_split(ir);
    // Bits no read looks at go first, so the variables they tied split apart;
    // a narrow return reads fewer of them.
    checked_in_time(
        deadline,
        "analysis::typing::apply_partial_return",
        ir,
        |ir| typing::apply_partial_return(ir, program),
    )?;
    passed(deadline)?;
    crate::ssa::narrow_partial_writes(ir);
    passed(deadline)?;
    crate::observer::checked_assuming(
        "ssa::split_variables",
        ir,
        |ir| callees(ir, program),
        |ir| crate::ssa::split_variables(ir, &general),
    );
    passes::register_halves::split(ir);
    crate::observer::checked("analysis::structures::declare_slot_values", ir, |ir| {
        structures::declare_slot_values(ir);
    });
    let frame_slot_promotion = if promote_slots {
        FrameSlotPromotion::Allowed
    } else {
        FrameSlotPromotion::Blocked
    };
    cleanup_after_split(ir, frame_slot_promotion, deadline)?;
    Ok(())
}

fn may_promote_frame_slots(ir: &FunctionIr, image: &vlk_loader::loader::Image) -> bool {
    ir.code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .all(|stmt| {
            let Some(Call {
                kind,
                target,
                through,
                args,
                ..
            }) = stmt.call()
            else {
                return true;
            };
            if *kind == vlk_types::types::CallKind::Syscall {
                return true;
            }
            if args.is_none() {
                return false;
            }
            let name = vlk_prototypes::prototypes::called_name(image, *target, through.as_ref());
            !name.is_some_and(vlk_prototypes::prototypes::moves_control)
        })
}

pub(super) fn registers_to_split(ir: &FunctionIr) -> Vec<RegisterIndex> {
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let fp = vlk_arch::arch::frame_pointer(ir.isa);
    let addresses_frame = ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| match &stmt.kind {
            StmtKind::Assign { dest, value, .. } if dest.index == fp => {
                let mut read = FxHashSet::default();
                vlk_ir::ir::visit::collect_reads(value, &mut read);
                read.contains(&sp)
            }
            _ => false,
        });
    let word_temporaries: &[RegisterIndex] = if vlk_arch::arch::pointer_bytes(ir.isa) == 4 {
        &crate::analysis::word_calls::TEMPORARIES
    } else {
        &[]
    };
    let wide = ir.isa == Isa::X86_64
        && !vlk_ir::ir::visit::named_wide_x86_registers(
            ir.code.blocks.iter().flat_map(|block| &block.stmts),
        )
        .is_empty();
    // Elsewhere such slots are split where the function names them, as the
    // vector-scalar halves of 64-bit PowerPC.
    let named: FxHashSet<RegisterIndex> = if ir.isa == Isa::X86_64 {
        FxHashSet::default()
    } else {
        let stmts = ir.code.blocks.iter().flat_map(|block| &block.stmts);
        vlk_ir::ir::visit::statements_registers(stmts)
            .into_iter()
            .filter(|register| vlk_arch::arch::rarely_named_slot(ir.isa, *register))
            .collect()
    };
    let general: Vec<RegisterIndex> = match ir.isa {
        Isa::AArch64 | Isa::RiscV32 | Isa::RiscV64 => (0..=30).collect::<Vec<RegisterIndex>>(),
        Isa::Mips32 => (0..=32)
            .chain(vlk_arch::arch::mips32::FLAG0..vlk_arch::arch::mips32::FLAG0 + 8)
            .collect(),
        Isa::Mips64 => (0..=32)
            .chain(vlk_arch::arch::mips64::FLAG0..vlk_arch::arch::mips64::FLAG0 + 8)
            .collect(),
        Isa::Wasm32 => {
            let mut used = FxHashSet::default();
            for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
                vlk_ir::ir::visit::for_each_write(stmt, |register| {
                    used.insert(register);
                });
            }
            let locals = vlk_arch::arch::wasm::LOCAL0..vlk_arch::arch::wasm::LOCAL_END;
            let mut general: Vec<RegisterIndex> = used
                .into_iter()
                .filter(|register| {
                    *register < vlk_arch::arch::wasm::TRANSFER || locals.contains(register)
                })
                .collect();
            general.sort_unstable();
            general
        }
        isa if isa.powerpc() => (0..vlk_arch::arch::powerpc::F0)
            .chain(vlk_arch::arch::powerpc::CR0..vlk_arch::arch::powerpc::SLOTS)
            .chain(crate::lift::powerpc::TEMPORARIES)
            .collect(),
        // And the GE, Q, floating-point condition and QC flags.
        Isa::Arm32 => (0..=vlk_arch::arch::arm32::QC).collect(),
        _ => (0..16).collect(),
    };
    let x87_slots = vlk_arch::arch::x87_registers(ir.isa);
    // A call changes them all, which is no use of them.
    let uses_x87 = ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| match &stmt.kind {
            StmtKind::Assign { dest, .. } => x87_slots.contains(&dest.index),
            _ => stmt
                .call_outputs()
                .iter()
                .any(|output| x87_slots.contains(&output.register)),
        });
    let x87: Vec<RegisterIndex> = if uses_x87 {
        x87_slots
            .chain(X86_HELD..X86_HELD + X86_HELD_COUNT)
            .collect()
    } else {
        Vec::new()
    };
    let x86 = matches!(ir.isa, Isa::X86_64 | Isa::I386);
    general
        .into_iter()
        .filter(|register| *register != sp && (*register != fp || !addresses_frame))
        .chain(
            vlk_arch::arch::machine_registers()
                .filter(|register| vlk_arch::arch::vector_half(ir.isa, *register).is_some())
                .chain(vlk_arch::arch::mask_registers(ir.isa))
                .filter(|register| {
                    !vlk_arch::arch::rarely_named_slot(ir.isa, *register)
                        || wide
                        || named.contains(register)
                }),
        )
        .chain(x87)
        .chain(X86_READ.filter(|_| x86))
        .chain(vlk_ir::ir::FLAG_OPERANDS)
        .chain(vlk_ir::ir::FLAG_CARRIED)
        .chain([vlk_ir::ir::EXCHANGE, vlk_ir::ir::SWITCH_INDEX])
        .chain(word_temporaries.iter().copied())
        .collect()
}

fn apply_types(
    ir: &mut FunctionIr,
    program: &Program,
    declared: Option<Declared>,
    uniform_32: &FxHashSet<RegisterIndex>,
    returned: Option<&super::returned_width::Returned>,
    deadline: Option<Instant>,
) -> Result<(), Error> {
    passed(deadline)?;
    if vlk_arch::arch::extends_words(ir.isa) {
        crate::observer::checked("passes::widths::narrow_extended_words", ir, |ir| {
            passes::widths::narrow_extended_words(ir);
        });
    }
    crate::observer::checked("analysis::typing::apply_width_types", ir, |ir| {
        typing::apply_width_types(ir, uniform_32, returned, &|call, position| {
            super::whole_arguments::needed(program, call, position)
        })
    });
    let never_returns = summary::summary(program, ir.addr).noreturn;
    // The passes drop the copies of an argument that is put back to be returned.
    let put_back = !never_returns
        && ir.declaration.convention.arguments().contains(&RETURN)
        && super::body_shown::of_code(program, ir.addr).is_some_and(|shown| shown.sets_result);
    if !put_back {
        checked_in_time(deadline, "analysis::typing::apply_void_return", ir, |ir| {
            typing::apply_void_return(ir, never_returns)
        })?;
    }
    checked_in_time(
        deadline,
        "analysis::typing::apply_partial_return",
        ir,
        |ir| typing::apply_partial_return(ir, program),
    )?;
    checked_in_time(deadline, "analysis::apply_call_return", ir, |ir| {
        apply_call_return(ir, program)
    })?;
    passed(deadline)?;
    let inferred = if declared.is_none() {
        crate::analysis::word_calls::definition_types(program, ir.addr)
    } else {
        None
    };
    let inferred_parameters = if declared.is_none() && inferred.is_none() {
        crate::analysis::word_calls::inference::parameters(program, ir.addr)
    } else {
        None
    };
    crate::observer::checked("analysis::typing::apply_dwarf_types", ir, |ir| {
        typing::apply_dwarf_types(declared, ir)
    });
    crate::observer::checked("analysis::runtime::apply", ir, |ir| {
        super::runtime::apply(ir, program)
    });
    if let Some((params, ret)) = inferred {
        crate::observer::checked("analysis::pairs32::place_inferred", ir, |ir| {
            super::pairs32::place_inferred(params, ret, ir)
        });
    } else if let Some(params) = inferred_parameters {
        crate::observer::checked("analysis::pairs32::place_inferred_parameters", ir, |ir| {
            super::pairs32::place_inferred_parameters(params, ir)
        });
    }
    cleanup_after_types(ir, deadline)?;
    Ok(())
}

fn recover_structures(
    ir: &mut FunctionIr,
    program: &Program,
    declared_return: bool,
    deadline: Option<Instant>,
) -> Result<(), Error> {
    passed(deadline)?;
    let result = if declared_return {
        None
    } else {
        crate::observer::checked("analysis::name_indirect_result", ir, |ir| {
            name_indirect_result(ir)
        })
    };
    checked_in_time(
        deadline,
        "passes::widths::read_words",
        ir,
        passes::widths::read_words,
    )?;
    crate::observer::checked("analysis::structures::recover", ir, |ir| {
        structures::recover(ir, &|at| program.image().section_at(at).is_some())
    });
    passed(deadline)?;
    if !declared_return {
        crate::observer::checked(
            "types::pointer_return::apply_pointer_return_with",
            ir,
            |ir| {
                crate::types::pointer_return::apply_pointer_return_with(ir, &|stmt| {
                    prototypes::called(program.image(), stmt)
                })
            },
        );
    }
    // It returns the pointer it wrote the result through.
    if let Some(result) = ir
        .declaration
        .params
        .iter()
        .find(|param| Some(param.index) == result)
    {
        ir.declaration.ret_type = result.ty.clone();
    }
    Ok(())
}

fn settle_frame(
    ir: &mut FunctionIr,
    program: &Program,
    deadline: Option<Instant>,
) -> Result<Vec<refs::Reference>, Error> {
    let image = program.image();
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let folded = checked_in_time(deadline, "analysis::fold_constant_data", ir, |ir| {
        crate::lift::constant_data::fold_constant_data(ir, image)
    })?;
    // Arguments are read in words where a vector stores constants.
    if folded && vlk_arch::arch::register_pairs(ir.isa) {
        passes::copies::copy_propagate(ir);
        passes::memory::forward_stored_values(ir);
    }
    // A multiplier may be constant data, and a quotient right only in the bits the type of
    // the result keeps.
    if passes::division::recover_divisions(ir) {
        passes::simplify::simplify(ir);
        passes::dce::dce(ir);
    }
    let references = refs::collect(&*ir, program);
    passed(deadline)?;
    passes::frame_slots::settle(ir);
    crate::observer::checked(
        "passes::global_pointer::drop_global_pointer_saves",
        ir,
        |ir| passes::global_pointer::drop_global_pointer_saves(ir, image),
    );
    checked_in_time(deadline, "analysis::drop_stack_protector", ir, |ir| {
        drop_stack_protector(ir, image)
    })?;
    // Settling simplifies again, which can leave a table read unused.
    checked_in_time(deadline, "analysis::drop_dead_constant_reads", ir, |ir| {
        drop_dead_constant_reads(ir, image)
    })?;
    passed(deadline)?;
    passes::call_results::take_results_directly(ir);
    passed(deadline)?;
    // A 64-bit operation a 32-bit target does word by word reads as one.
    if passes::word_arithmetic::join(ir) {
        passes::simplify::simplify(ir);
        passes::dce::dce(ir);
    }
    passes::read_once::fold_values_read_once(ir);
    passes::copies::read_stack_parameters(ir);
    // The stores of a value's words leave their halves unread.
    if passes::simplify::join_words(ir) {
        passes::dce::dce(ir);
    }
    // A call may read now what the words it passes are computed from.
    if !ir.calls.word_pairs.is_empty() && passes::word_arithmetic::join(ir) {
        passes::simplify::simplify(ir);
        passes::dce::dce(ir);
    }
    // Folding the last frame loads can leave their stores unused.
    let plain_frame_stores = ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .all(|stmt| {
            let StmtKind::Store {
                addr, value, width, ..
            } = &stmt.kind
            else {
                return true;
            };
            matches!(
                value,
                vlk_ir::ir::Expr::Reg { .. } | vlk_ir::ir::Expr::Const(..)
            ) && matches!(width, 1 | 2 | 4 | 8)
                && passes::memory::private_address(addr, *width, sp)
                && vlk_ir::ir::frame::frame_slot(addr, 0, sp)
                    .is_some_and(|slot| slot >= ir.frame.bottom)
        });
    if passes::memory::fixed_private_frame(&*ir, sp)
        && !ir.code.blocks.iter().any(vlk_ir::ir::cfg::opaque)
        && plain_frame_stores
    {
        passes::frame::drop_dead_frame_stores(ir);
    }
    Ok(references)
}

/// The variables that hold the pointers calls pass where a function takes one.
fn pointer_arguments(ir: &FunctionIr, program: &Program) -> Vec<RegisterIndex> {
    (ir.code.blocks.iter().flat_map(|block| &block.stmts))
        .flat_map(|stmt| passed_pointers(stmt, program))
        .flat_map(crate::types::pointer_parameters::pointer_sources)
        .filter(|index| *index >= vlk_ir::ir::VARIABLE_BASE)
        .collect()
}

/// The arguments that `stmt` passes where a function takes a pointer.
fn passed_pointers<'a>(stmt: &'a Stmt, program: &Program) -> Vec<&'a Expr> {
    let Some(Call {
        target: Some(target),
        args: Some(args),
        ..
    }) = stmt.call()
    else {
        return Vec::new();
    };
    let pointers = summary::parameter_kinds(program, *target).pointers;
    let first = args.iter().enumerate().take(32);
    first
        .filter(|(position, _)| pointers & 1 << position != 0)
        .map(|(_, arg)| arg)
        .collect()
}

fn apply_prototype_types(
    ir: &mut FunctionIr,
    program: &Program,
    deadline: Option<Instant>,
) -> Result<(), Error> {
    let image = program.image();
    checked_in_time(deadline, "analysis::typing::apply_prototypes", ir, |ir| {
        typing::apply_prototypes(ir, image)
    })?;
    crate::observer::checked("analysis::pairs32::type_temporaries", ir, |ir| {
        super::pairs32::type_temporaries(ir)
    });
    crate::observer::checked("prototypes::apply_records", ir, |ir| {
        prototypes::apply_records(ir, image)
    });
    checked_in_time(deadline, "analysis::variadic::mark_variadic", ir, |ir| {
        variadic::mark_variadic(ir);
        variadic::mark_listed(ir, program);
        variadic::mark_stack_variadic(ir, program);
    })?;
    checked_in_time(deadline, "passes::coalesce::reuse_pointers", ir, |ir| {
        passes::coalesce::reuse_pointers(ir)
    })?;
    checked_in_time(deadline, "analysis::go_types::apply", ir, |ir| {
        go_types::apply(ir, image)
    })?;
    Ok(())
}

fn cleanup_before_split(
    ir: &mut FunctionIr,
    program: &Program,
    reached: &vlk_ir::ir::cfg::Cfg,
    deadline: Option<Instant>,
) -> Result<passes::deobfuscation::Simplification, Error> {
    passed(deadline)?;
    let changes = passes::optimize(ir);
    crate::observer::checked("analysis::lower_soft_float_calls", ir, |ir| {
        crate::analysis::soft_float::lower_calls(ir, program);
    });
    crate::observer::checked("analysis::constant_spills::forward", ir, |ir| {
        constant_spills::forward(ir, program)
    });
    crate::observer::checked("analysis::table_offsets::join", ir, |ir| {
        super::table_offsets::join(ir, program.image())
    });
    checked_in_time(deadline, "analysis::drop_folded_away", ir, |ir| {
        drop_folded_away(ir, program.image(), reached)
    })?;
    Ok(changes)
}

enum FrameSlotPromotion {
    Allowed,
    Blocked,
}

fn cleanup_after_split(
    ir: &mut FunctionIr,
    frame_slot_promotion: FrameSlotPromotion,
    deadline: Option<Instant>,
) -> Result<(), Error> {
    // The new variables leave copies between them to fold away, and values
    // spilled across calls that now survive them in their variables.
    passed(deadline)?;
    passes::copies::copy_propagate(ir);
    passed(deadline)?;
    passes::memory::forward_stored_values(ir);
    if matches!(frame_slot_promotion, FrameSlotPromotion::Allowed) {
        passes::memory::promote_frame_slots(ir);
    }
    passes::frame::drop_dead_frame_stores(ir);
    passed(deadline)?;
    passes::x87::settle_comparisons(ir);
    passes::dce::dce(ir);
    Ok(())
}

fn cleanup_after_types(ir: &mut FunctionIr, deadline: Option<Instant>) -> Result<(), Error> {
    // A narrower return reads fewer bits, which may leave more of a
    // partial write unread.
    passed(deadline)?;
    crate::ssa::narrow_partial_writes(ir);
    passed(deadline)?;
    passes::copies::copy_propagate(ir);
    passed(deadline)?;
    passes::induction::count_stepped_loops(ir);
    passed(deadline)?;
    passes::simplify::simplify(ir);
    passed(deadline)?;
    crate::ssa::ranges::simplify(ir);
    passed(deadline)?;
    passes::x87::join_halves(ir);
    passes::dce::dce(ir);
    passed(deadline)?;
    passes::coalesce::coalesce_copies(ir);
    Ok(())
}

/// What the passes that ask for it rely on of the functions `ir` calls.
fn callees(ir: &FunctionIr, program: &Program) -> crate::observer::Callees {
    let mut callees = crate::observer::Callees::default();
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        if let Some(Call {
            target: Some(target),
            ..
        }) = stmt.call()
        {
            let summary = summary::summary(program, *target);
            if summary.narrow_return {
                callees.narrow_results.push(*target);
            }
        }
    }
    callees
}
