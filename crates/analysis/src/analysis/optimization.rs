use crate::lift::pairs32::Declared;
use rustc_hash::FxHashSet;
use std::time::Instant;
use vlk_program::program::Program;
use vlk_prototypes::prototypes;

use crate::passes;
use vlk_base::deadline::passed;
use vlk_base::error::Error;
use vlk_ir::ir::temporaries::{X86_HELD, X86_HELD_COUNT};
use vlk_ir::ir::{Call, FunctionIr, StmtKind};

use super::call_arguments::set_up_arguments;
use super::call_return::apply_call_return;
use super::dead_code::{drop_dead_constant_reads, drop_folded_away};
use super::indirect_result::{drop_unread_indirect_result, name_indirect_result};
use super::lifted::Lifted;
use super::stack_protector::drop_stack_protector;
use super::{Analysis, constant_spills, go_types, refs, structures, summary, typing, variadic};

fn apply_partial_return(ir: &mut FunctionIr, program: &Program) {
    use super::results::{callers, read_past};
    let addr = ir.addr;
    typing::apply_partial_return(ir, &|low, unknown| {
        !(unknown && callers(program, addr).is_empty()) && !read_past(program, addr, low, unknown)
    });
}

pub(super) fn optimize(
    program: &Program,
    lifted: Lifted,
    deadline: Option<Instant>,
) -> Result<Analysis, Error> {
    let image = program.image();
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    let Lifted { mut ir, declared } = lifted;
    if summary::summary(program, ir.addr)
        .arguments
        .is_some_and(|arguments| arguments.further.is_some())
    {
        passes::va_list::keep(&mut ir);
    }
    passes::x87::read_floats(&mut ir);
    if !vlk_arch::arch::x87_registers(ir.isa).is_empty() {
        passes::checked("x87::drop_unread", &mut ir, |ir| {
            passes::x87::drop_unread(&mut ir.blocks);
        });
    }
    let consumed = passes::checked("analysis::call_arguments::consumed_writes", &mut ir, |ir| {
        super::call_arguments::consumed_writes(ir, Some(program))
    });
    prepare_frame(&mut ir, image, declared.as_ref());
    let declared_return = declared
        .as_ref()
        .is_some_and(|declared| declared.types.ret.is_some())
        || super::runtime::declaration(program, ir.addr).is_some();
    let (uniform_32, returned, mut simplification) =
        simplify_registers(&mut ir, program, deadline)?;
    if let Err(error) =
        split_into_variables(&mut ir, program, declared.as_ref(), &consumed, deadline)
    {
        return Err(error);
    }
    if let Err(error) = apply_types(
        &mut ir,
        program,
        declared,
        &uniform_32,
        returned.as_ref(),
        deadline,
    ) {
        return Err(error);
    }
    if let Err(error) = recover_structures(&mut ir, program, declared_return, deadline) {
        return Err(error);
    }
    let mut references = match settle_frame(&mut ir, program, deadline) {
        Ok(value) => value,
        Err(error) => return Err(error),
    };
    ir.addresses = refs::addresses(&references);
    ir.pointer_values = pointer_arguments(&ir, program);
    if let Err(error) = apply_prototype_types(&mut ir, program, deadline) {
        return Err(error);
    }
    let (found, changed) = passes::deobfuscation::simplify(&mut ir);
    if changed {
        references = refs::collect(&ir, program);
        ir.addresses = refs::addresses(&references);
    }
    simplification.add(found);
    passes::checked("dce::drop_unread_state", &mut ir, |ir| {
        passes::dce::drop_unread_state(ir);
    });
    super::callees::record(&mut ir, program);
    passes::checked("import_arguments::mark_undecided", &mut ir, |ir| {
        super::import_arguments::mark_undecided(program, ir);
    });
    ir.constant_tables = super::constant_tables::constant_tables(&ir, image);
    let functions = refs::functions(&ir, image);
    ir.addresses.extend(functions);
    if !declared_return {
        passes::checked("analysis::typing::widen_returned_address", &mut ir, |ir| {
            typing::widen_returned_address(ir)
        });
    }
    Ok(Analysis {
        ir,
        references,
        simplification,
    })
}

fn prepare_frame(
    ir: &mut FunctionIr,
    image: &vlk_loader::loader::Image,
    declared: Option<&Declared>,
) {
    passes::checked("analysis::pointer_calls::place_arguments", ir, |ir| {
        super::pointer_calls::place_arguments(ir, image, declared)
    });
    if ir.isa == vlk_base::target::Isa::I386 {
        passes::checked(
            "passes::format_arguments::count_variadic_arguments",
            ir,
            |ir| passes::format_arguments::count_variadic_arguments(ir, image),
        );
        passes::checked("analysis::call_arguments::place_stacked", ir, |ir| {
            let pointer = |target: Option<u64>| target.is_none().then_some(0);
            super::call_arguments::place_stacked(
                ir.isa,
                ir.convention,
                &ir.landing_pads,
                pointer,
                &mut ir.blocks,
            )
        });
        passes::frame_slots::settle(ir);
    } else if ir.isa == vlk_base::target::Isa::Arm32 {
        // The arguments past the registers are read from the stack as the
        // call finds it, before the stack adjustments are dropped.
        passes::checked(
            "passes::format_arguments::count_variadic_arguments",
            ir,
            |ir| passes::format_arguments::count_variadic_arguments(ir, image),
        );
        passes::frame_slots::settle(ir);
    }
}

fn simplify_registers(
    ir: &mut FunctionIr,
    program: &Program,
    deadline: Option<Instant>,
) -> Result<
    (
        FxHashSet<u16>,
        Option<super::returned_width::Returned>,
        passes::deobfuscation::Simplification,
    ),
    Error,
> {
    let image = program.image();
    let narrow_return = |target| summary::summary(program, target).narrow_return;
    let called = callees(ir, program);
    let whole = super::returned_width::returned_width(ir, &narrow_return);
    let returned = whole
        .clone()
        .map(|whole| super::returned_width::with_words(program, ir, ir.addr, whole));
    let mut uniform_32 =
        passes::checked_assuming("passes::widths::specialize_widths", ir, &called, |ir| {
            passes::widths::specialize_widths(ir, &narrow_return)
        });
    if whole != returned {
        uniform_32.extend(whole.into_iter().flat_map(|whole| whole.entered));
    }
    // Before the stack adjustments a call reads unseen, such as the push
    // of an argument, are dropped as dead.
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    if ir.isa != vlk_base::target::Isa::I386 {
        passes::checked(
            "passes::format_arguments::count_variadic_arguments",
            ir,
            |ir| passes::format_arguments::count_variadic_arguments(ir, image),
        );
    }
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    passes::call_results::undefine_clobbered_reads(ir);
    let reached = vlk_ir::ir::cfg::Cfg::of(ir);
    let simplification = cleanup_before_split(ir, program, &reached, deadline)?;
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
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    passes::checked("analysis::set_up_arguments", ir, |ir| {
        set_up_arguments(ir, Some(image), declared, consumed)
    });
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    passes::dce::dce(ir);
    // Every general register but the stack pointer splits, and the frame pointer only
    // while it does not address the frame; vector registers split per half.
    let general = registers_to_split(ir);
    // Bits no read looks at go first, so the variables they tied split apart;
    // a narrow return reads fewer of them.
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    passes::checked("analysis::typing::apply_partial_return", ir, |ir| {
        apply_partial_return(ir, program)
    });
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    crate::ssa::narrow_partial_writes(ir);
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    let called = callees(ir, program);
    passes::checked_assuming("analysis::drop_unread_indirect_result", ir, &called, |ir| {
        drop_unread_indirect_result(ir, program)
    });
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    let called = callees(ir, program);
    passes::checked_assuming("ssa::split_variables", ir, &called, |ir| {
        crate::ssa::split_variables(ir, &general)
    });
    passes::checked("analysis::structures::declare_slot_values", ir, |ir| {
        structures::declare_slot_values(ir);
    });
    let frame_slot_promotion = if promote_slots {
        FrameSlotPromotion::Allowed
    } else {
        FrameSlotPromotion::Blocked
    };
    if let Err(error) = cleanup_after_split(ir, frame_slot_promotion, deadline) {
        return Err(error);
    }
    Ok(())
}

fn may_promote_frame_slots(ir: &FunctionIr, image: &vlk_loader::loader::Image) -> bool {
    ir.blocks.iter().flat_map(|block| &block.stmts).all(|stmt| {
        let StmtKind::Call(Call {
            kind,
            target,
            through,
            args,
            ..
        }) = &stmt.kind
        else {
            return true;
        };
        if *kind == vlk_types::types::CallKind::Syscall {
            return true;
        }
        if args.is_none() {
            return false;
        }
        let name = target
            .and_then(|target| image.functions.get(&target))
            .and_then(|function| function.name.as_deref())
            .or_else(|| match through {
                Some(through) => vlk_prototypes::prototypes::import_name(image, through),
                None => None,
            });
        !name.is_some_and(vlk_prototypes::prototypes::moves_control)
    })
}

pub(super) fn registers_to_split(ir: &FunctionIr) -> Vec<u16> {
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let fp = vlk_arch::arch::frame_pointer(ir.isa);
    let addresses_frame =
        ir.blocks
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
    let word_temporaries: &[u16] = if vlk_arch::arch::pointer_bytes(ir.isa) == 4 {
        &crate::lift::pairs32::TEMPORARIES
    } else {
        &[]
    };
    let wide = ir.isa == vlk_base::target::Isa::X86_64
        && !vlk_ir::ir::visit::named_wide_x86_registers(
            ir.blocks.iter().flat_map(|block| &block.stmts),
        )
        .is_empty();
    // Elsewhere such slots are split where the function names them, as the
    // vector-scalar halves of 64-bit PowerPC.
    let named: FxHashSet<u16> = if ir.isa == vlk_base::target::Isa::X86_64 {
        FxHashSet::default()
    } else {
        ir.blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .flat_map(|stmt| {
                let (writes, reads) = vlk_ir::ir::visit::statement_registers(stmt);
                writes.into_iter().chain(reads)
            })
            .filter(|register| vlk_arch::arch::rarely_named_slot(ir.isa, *register))
            .collect()
    };
    let general: Vec<u16> = match ir.isa {
        vlk_base::target::Isa::AArch64
        | vlk_base::target::Isa::RiscV32
        | vlk_base::target::Isa::RiscV64 => (0..=30).collect::<Vec<u16>>(),
        vlk_base::target::Isa::Mips32 => (0..=32)
            .chain(vlk_arch::arch::mips32::FLAG0..vlk_arch::arch::mips32::FLAG0 + 8)
            .collect(),
        vlk_base::target::Isa::Mips64 => (0..=32)
            .chain(vlk_arch::arch::mips64::FLAG0..vlk_arch::arch::mips64::FLAG0 + 8)
            .collect(),
        vlk_base::target::Isa::Wasm32 => {
            let mut used = FxHashSet::default();
            for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
                vlk_ir::ir::visit::for_each_write(stmt, |register| {
                    used.insert(register);
                });
            }
            let locals = vlk_arch::arch::wasm::LOCAL0..vlk_arch::arch::wasm::LOCAL_END;
            let mut general: Vec<u16> = used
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
        vlk_base::target::Isa::Arm32 => (0..=vlk_arch::arch::arm32::QC).collect(),
        _ => (0..16).collect(),
    };
    let x87_slots = vlk_arch::arch::x87_registers(ir.isa);
    // A call changes them all, which is no use of them.
    let uses_x87 = ir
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
    let x87: Vec<u16> = if uses_x87 {
        x87_slots
            .chain(X86_HELD..X86_HELD + X86_HELD_COUNT)
            .collect()
    } else {
        Vec::new()
    };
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
    uniform_32: &FxHashSet<u16>,
    returned: Option<&super::returned_width::Returned>,
    deadline: Option<Instant>,
) -> Result<(), Error> {
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    if vlk_arch::arch::extends_words(ir.isa) {
        passes::checked("passes::widths::narrow_extended_words", ir, |ir| {
            passes::widths::narrow_extended_words(ir);
        });
    }
    passes::checked("analysis::typing::apply_width_types", ir, |ir| {
        typing::apply_width_types(ir, uniform_32, returned)
    });
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    passes::checked("analysis::typing::apply_void_return", ir, |ir| {
        typing::apply_void_return(ir)
    });
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    passes::checked("analysis::typing::apply_partial_return", ir, |ir| {
        apply_partial_return(ir, program)
    });
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    passes::checked("analysis::apply_call_return", ir, |ir| {
        apply_call_return(ir, program)
    });
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    let inferred = if declared.is_none() {
        crate::lift::pairs32::definition_types(program, ir.addr)
    } else {
        None
    };
    let inferred_parameters = if declared.is_none() && inferred.is_none() {
        crate::lift::pairs32::inference::parameters(program, ir.addr)
    } else {
        None
    };
    passes::checked("analysis::typing::apply_dwarf_types", ir, |ir| {
        typing::apply_dwarf_types(declared, ir)
    });
    passes::checked("analysis::runtime::apply", ir, |ir| {
        super::runtime::apply(ir, program)
    });
    if let Some((params, ret)) = inferred {
        passes::checked("analysis::pairs32::place_inferred", ir, |ir| {
            super::pairs32::place_inferred(params, ret, ir)
        });
    } else if let Some(params) = inferred_parameters {
        passes::checked("analysis::pairs32::place_inferred_parameters", ir, |ir| {
            super::pairs32::place_inferred_parameters(params, ir)
        });
    }
    if let Err(error) = cleanup_after_types(ir, deadline) {
        return Err(error);
    }
    Ok(())
}

fn recover_structures(
    ir: &mut FunctionIr,
    program: &Program,
    declared_return: bool,
    deadline: Option<Instant>,
) -> Result<(), Error> {
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    let result = if declared_return {
        None
    } else {
        passes::checked("analysis::name_indirect_result", ir, |ir| {
            name_indirect_result(ir)
        })
    };
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    passes::checked("passes::widths::read_words", ir, passes::widths::read_words);
    let prefix = structures::prefix(program, ir.name.as_deref(), ir.addr);
    passes::checked("analysis::structures::recover", ir, |ir| {
        structures::recover(ir, &prefix)
    });
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    if !declared_return {
        passes::checked("analysis::typing::apply_pointer_return_with", ir, |ir| {
            typing::apply_pointer_return_with(ir, &|stmt| prototypes::called(program.image(), stmt))
        });
    }
    // It returns the pointer it wrote the result through.
    if let Some(result) = ir.params.iter().find(|param| Some(param.index) == result) {
        ir.ret_type = result.ty.clone();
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
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    passes::checked("analysis::fold_constant_data", ir, |ir| {
        super::constant_data::fold_constant_data(ir, image)
    });
    let references = refs::collect(&*ir, program);
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    passes::frame_slots::settle(ir);
    passes::checked("lift::drop_global_pointer_saves", ir, |ir| {
        crate::lift::drop_global_pointer_saves(ir, image)
    });
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    passes::checked("analysis::drop_stack_protector", ir, |ir| {
        drop_stack_protector(ir, image)
    });
    // Settling simplifies again, which can leave a table read unused.
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    passes::checked("analysis::drop_dead_constant_reads", ir, |ir| {
        drop_dead_constant_reads(ir, image)
    });
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    passes::call_results::take_results_directly(ir);
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    // A 64-bit operation a 32-bit target does word by word reads as one.
    if passes::word_arithmetic::join(ir) {
        passes::simplify::simplify(ir);
        passes::dce::dce(ir);
    }
    passes::read_once::fold_values_read_once(ir);
    // The stores of a value's words leave their halves unread.
    if passes::simplify::join_words(ir) {
        passes::dce::dce(ir);
    }
    // Folding the last frame loads can leave their stores unused.
    let plain_frame_stores = ir.blocks.iter().flat_map(|block| &block.stmts).all(|stmt| {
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
            && passes::frame_slots::frame_slot(addr, 0, sp)
                .is_some_and(|slot| slot >= ir.frame_bottom)
    });
    if passes::memory::fixed_private_frame(&*ir, sp)
        && !ir.blocks.iter().any(vlk_ir::ir::cfg::opaque)
        && plain_frame_stores
    {
        passes::frame::drop_dead_frame_stores(ir);
    }
    Ok(references)
}

fn pointer_arguments(ir: &FunctionIr, program: &Program) -> Vec<u16> {
    let pointer = 8 * vlk_arch::arch::pointer_bytes(ir.isa);
    let mut pointer_values = Vec::new();
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        if let StmtKind::Call(Call {
            target: Some(target),
            args: Some(args),
            ..
        }) = &stmt.kind
        {
            let pointers = summary::parameter_kinds(program, *target).pointers;
            let first_arguments = args.iter().enumerate().take(32);
            for (position, arg) in first_arguments {
                if pointers & 1 << position != 0
                    && let vlk_ir::ir::Expr::Reg { index, width } = arg
                    && *width >= pointer
                    && *index >= vlk_ir::ir::VARIABLE_BASE
                {
                    pointer_values.push(*index);
                }
            }
        }
    }
    pointer_values
}

fn apply_prototype_types(
    ir: &mut FunctionIr,
    program: &Program,
    deadline: Option<Instant>,
) -> Result<(), Error> {
    let image = program.image();
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    passes::checked("analysis::typing::apply_prototypes", ir, |ir| {
        typing::apply_prototypes(ir, image)
    });
    passes::checked("analysis::pairs32::type_temporaries", ir, |ir| {
        super::pairs32::type_temporaries(ir)
    });
    passes::checked("prototypes::apply_records", ir, |ir| {
        prototypes::apply_records(ir, image)
    });
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    passes::checked("analysis::variadic::mark_variadic", ir, |ir| {
        variadic::mark_variadic(ir);
        variadic::mark_stack_variadic(ir, program);
    });
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    passes::checked("passes::coalesce::reuse_pointers", ir, |ir| {
        passes::coalesce::reuse_pointers(ir)
    });
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    passes::checked("analysis::go_types::apply", ir, |ir| {
        go_types::apply(ir, image)
    });
    Ok(())
}

fn cleanup_before_split(
    ir: &mut FunctionIr,
    program: &Program,
    reached: &vlk_ir::ir::cfg::Cfg,
    deadline: Option<Instant>,
) -> Result<passes::deobfuscation::Simplification, Error> {
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    let changes = passes::optimize(ir);
    passes::checked("analysis::lower_soft_float_calls", ir, |ir| {
        crate::lift::soft_float::lower_calls(ir, program);
    });
    passes::checked("analysis::constant_spills::forward", ir, |ir| {
        constant_spills::forward(ir, program)
    });
    passes::checked("analysis::table_offsets::join", ir, |ir| {
        super::table_offsets::join(ir, program.image())
    });
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    passes::checked("analysis::drop_folded_away", ir, |ir| {
        drop_folded_away(ir, reached)
    });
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
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    passes::copies::copy_propagate(ir);
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    passes::memory::forward_stored_values(ir);
    if matches!(frame_slot_promotion, FrameSlotPromotion::Allowed) {
        passes::memory::promote_frame_slots(ir);
    }
    passes::frame::drop_dead_frame_stores(ir);
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    passes::x87::settle_comparisons(ir);
    passes::dce::dce(ir);
    Ok(())
}

fn cleanup_after_types(ir: &mut FunctionIr, deadline: Option<Instant>) -> Result<(), Error> {
    // A narrower return reads fewer bits, which may leave more of a
    // partial write unread.
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    crate::ssa::narrow_partial_writes(ir);
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    passes::copies::copy_propagate(ir);
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    passes::induction::count_stepped_loops(ir);
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    passes::simplify::simplify(ir);
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    crate::ssa::ranges::simplify(ir);
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    passes::x87::join_halves(ir);
    passes::dce::dce(ir);
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    passes::coalesce::coalesce_copies(ir);
    Ok(())
}

fn callees(ir: &FunctionIr, program: &Program) -> passes::Callees {
    let mut callees = passes::Callees::default();
    if !cfg!(feature = "validate") {
        return callees;
    }
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        if let StmtKind::Call(Call {
            target: Some(target),
            ..
        }) = &stmt.kind
        {
            let summary = summary::summary(program, *target);
            if summary.narrow_return {
                callees.narrow_results.push(*target);
            }
            if !summary.indirect_result {
                callees.without_result_address.push(*target);
            }
        }
    }
    callees
}
