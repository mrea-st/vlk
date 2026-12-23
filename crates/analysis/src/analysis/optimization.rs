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

pub(super) fn optimize(
    program: &Program,
    lifted: Lifted,
    deadline: Option<Instant>,
) -> Result<Analysis, Error> {
    let image = program.image();
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    let Lifted {
        mut ir,
        estimated_tables,
        types,
    } = lifted;
    passes::x87::read_floats(&mut ir);
    if !vlk_arch::arch::x87_registers(ir.isa).is_empty() {
        passes::checked("x87::drop_unread", &mut ir, |ir| {
            passes::x87::drop_unread(&mut ir.blocks);
        });
    }
    let consumed = passes::checked("analysis::call_arguments::consumed_writes", &mut ir, |ir| {
        super::call_arguments::consumed_writes(ir, Some(program))
    });
    prepare_frame(&mut ir, image, types.as_ref());
    let declared_return = types.as_ref().is_some_and(|types| types.ret.is_some())
        || go_types::runtime(program, ir.addr).is_some();
    let (uniform_32, mut simplification) =
        match simplify_registers(&mut ir, program, estimated_tables, deadline) {
            Ok(value) => value,
            Err(error) => return Err(error),
        };
    if let Err(error) = split_into_variables(
        &mut ir,
        program,
        types.as_ref(),
        &consumed,
        estimated_tables,
        deadline,
    ) {
        return Err(error);
    }
    if let Err(error) = apply_types(&mut ir, program, types, &uniform_32, deadline) {
        return Err(error);
    }
    if let Err(error) = recover_structures(&mut ir, image, declared_return, deadline) {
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
    record_callees(&mut ir, program);
    ir.constant_tables = super::constant_tables::constant_tables(&ir, image);
    ir.numbers = refs::numbers(&ir, program);
    let functions = refs::functions(&ir, image);
    ir.addresses.extend(functions);
    if !declared_return {
        passes::checked("analysis::typing::widen_returned_address", &mut ir, |ir| {
            typing::widen_returned_address(ir)
        });
    }
    Ok(Analysis {
        callee_parameters: Default::default(),
        callee_orders: Default::default(),
        callee_returns: Default::default(),
        unused_parameters: Default::default(),
        import_parameters: Default::default(),
        ir,
        references,
        simplification,
    })
}

fn prepare_frame(
    ir: &mut FunctionIr,
    image: &vlk_loader::loader::Image,
    types: Option<&vlk_loader::loader::dwarf::FunctionTypes>,
) {
    if ir.isa == vlk_base::target::Isa::I386 {
        passes::checked("analysis::com::recover_i386", ir, |ir| {
            super::com::recover_i386(ir, image, types)
        });
    }
    passes::checked("analysis::pointer_calls::place_arguments", ir, |ir| {
        super::pointer_calls::place_arguments(ir, image, types)
    });
    if ir.isa == vlk_base::target::Isa::I386 {
        passes::checked("ssa::count_variadic_arguments", ir, |ir| {
            crate::ssa::count_variadic_arguments(ir, image)
        });
        passes::checked("lift::guess_stack_arguments", ir, |ir| {
            let pointer = |target: Option<u64>| target.is_none().then_some(0);
            crate::lift::guess_stack_arguments(ir.isa, ir.convention, pointer, &mut ir.blocks)
        });
        passes::frame_slots::settle_i386(ir);
    } else if ir.isa == vlk_base::target::Isa::Arm32 {
        // The arguments past the registers are read from the stack as the
        // call finds it, before the stack adjustments are dropped.
        passes::checked("ssa::count_variadic_arguments", ir, |ir| {
            crate::ssa::count_variadic_arguments(ir, image)
        });
        passes::frame_slots::settle(ir);
    }
}

fn simplify_registers(
    ir: &mut FunctionIr,
    program: &Program,
    estimated_tables: bool,
    deadline: Option<Instant>,
) -> Result<(FxHashSet<u16>, passes::deobfuscation::Simplification), Error> {
    let image = program.image();
    let narrow_return = |target| summary::summary(program, target).narrow_return;
    let called = callees(ir, program);
    let uniform_32 =
        passes::checked_assuming("passes::widths::specialize_widths", ir, &called, |ir| {
            passes::widths::specialize_widths(ir, &narrow_return)
        });
    // Before the stack adjustments a call reads unseen, such as the push
    // of an argument, are dropped as dead.
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    if ir.isa != vlk_base::target::Isa::I386 {
        passes::checked("ssa::count_variadic_arguments", ir, |ir| {
            crate::ssa::count_variadic_arguments(ir, image)
        });
    }
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    crate::ssa::undefine_clobbered_reads(ir);
    let reached = vlk_ir::ir::cfg::Cfg::of(ir);
    let simplification =
        match cleanup_before_split(ir, program, estimated_tables, &reached, deadline) {
            Ok(value) => value,
            Err(error) => return Err(error),
        };
    Ok((uniform_32, simplification))
}

fn split_into_variables(
    ir: &mut FunctionIr,
    program: &Program,
    types: Option<&vlk_loader::loader::dwarf::FunctionTypes>,
    consumed: &super::call_arguments::Consumed,
    estimated_tables: bool,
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
        set_up_arguments(ir, Some(image), types, consumed)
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
    passes::checked(
        "analysis::typing::apply_partial_return",
        ir,
        typing::apply_partial_return,
    );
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
    if let Err(error) = cleanup_after_split(ir, estimated_tables, frame_slot_promotion, deadline) {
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
        !name.is_some_and(|name| {
            matches!(
                name.trim_start_matches('_'),
                "setjmp"
                    | "sigsetjmp"
                    | "longjmp"
                    | "siglongjmp"
                    | "longjmp_chk"
                    | "savectx"
                    | "getcontext"
                    | "swapcontext"
            )
        })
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
    types: Option<vlk_loader::loader::dwarf::FunctionTypes>,
    uniform_32: &FxHashSet<u16>,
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
        typing::apply_width_types(ir, uniform_32, &|target| {
            summary::summary(program, target).narrow_return
        })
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
    passes::checked(
        "analysis::typing::apply_partial_return",
        ir,
        typing::apply_partial_return,
    );
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    passes::checked("analysis::apply_call_return", ir, |ir| {
        apply_call_return(ir, program)
    });
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    let inferred = if types.is_none() {
        crate::lift::pairs32::definition_types(program, ir.addr)
    } else {
        None
    };
    let inferred_parameters = if types.is_none() && inferred.is_none() {
        crate::lift::pairs32::inference::parameters(program, ir.addr)
    } else {
        None
    };
    passes::checked("analysis::typing::apply_dwarf_types", ir, |ir| {
        typing::apply_dwarf_types(types, ir)
    });
    passes::checked("analysis::go_types::apply_runtime_signature", ir, |ir| {
        go_types::apply_runtime_signature(ir, program)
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
    image: &vlk_loader::loader::Image,
    declared_return: bool,
    deadline: Option<Instant>,
) -> Result<(), Error> {
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    passes::checked("analysis::name_indirect_result", ir, |ir| {
        name_indirect_result(ir)
    });
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    passes::checked("passes::widths::read_words", ir, passes::widths::read_words);
    passes::checked("analysis::structures::recover", ir, |ir| {
        structures::recover(ir)
    });
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    if !declared_return {
        passes::checked("analysis::typing::apply_pointer_return_with", ir, |ir| {
            typing::apply_pointer_return_with(ir, &|stmt| prototypes::called(image, stmt))
        });
    }
    // It returns the pointer it wrote the result through.
    if !declared_return
        && ir.declared_signature.is_none()
        && let Some(result) = ir.params.iter().find(|param| param.name == "result")
    {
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
    passes::checked("lift::fold_literals", ir, |ir| {
        crate::lift::fold_literals(ir, image)
    });
    passes::checked("analysis::fold_constant_data", ir, |ir| {
        super::constant_data::fold_constant_data(ir, image)
    });
    if ir.isa.mips() {
        passes::checked("lift::mips32::fold_fixed_entries", ir, |ir| {
            crate::lift::mips32::fold_fixed_entries(ir, image)
        });
    }
    let references = refs::collect(&*ir, program);
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    passes::frame_slots::settle(ir);
    if ir.isa.mips() {
        passes::checked("lift::mips32::drop_global_pointer_saves", ir, |ir| {
            crate::lift::mips32::drop_global_pointer_saves(ir, image)
        });
    }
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
    crate::ssa::take_results_directly(ir);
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
            vlk_ir::ir::Expr::Reg { .. } | vlk_ir::ir::Expr::Const(_)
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
                    && let vlk_ir::ir::Expr::Reg { index, width: 64 } = arg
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

fn record_callees(ir: &mut FunctionIr, program: &Program) {
    let image = program.image();
    ir.callee_signatures = crate::analysis::calls::printable_signatures(program, &*ir);
    ir.untyped_parameters = crate::analysis::calls::untyped_parameters(program.image(), &*ir);
    ir.wide_parameters = crate::analysis::calls::wide_parameters(program, &*ir);
    ir.callee_float_returns = crate::analysis::results::callee_float_returns(program, &*ir);
    ir.callee_composites = crate::analysis::abi::callee_composites(program, &*ir);
    // A structure a callee is declared to return, or its code shows it
    // returns, is defined here too.
    for target in ir.callee_composites.keys() {
        if image.isa == vlk_base::target::Isa::Arm32
            && vlk_loader::loader::dwarf::function_types(image, *target).is_some()
        {
            continue;
        }
        let Some(types) = crate::lift::pairs32::function_types(program, *target) else {
            continue;
        };
        for definition in types.definitions {
            if !ir
                .definitions
                .iter()
                .any(|known| known.name == definition.name)
            {
                let structure = definition.name.trim_start_matches("struct ");
                ir.members.extend(
                    types
                        .members
                        .iter()
                        .filter(|member| member.structure == structure)
                        .cloned(),
                );
                ir.definitions.push(definition);
            }
        }
    }
    ir.callee_result_addresses = ir
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter_map(|stmt| match &stmt.kind {
            vlk_ir::ir::StmtKind::Call(vlk_ir::ir::Call {
                target: Some(target),
                args: Some(_),
                convention,
                ..
            }) if convention.indirect_result().is_some() => Some(*target),
            _ => None,
        })
        .filter(|target| summary::summary(program, *target).indirect_result)
        .collect();
    ir.callee_named_arguments = ir
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter_map(|stmt| match &stmt.kind {
            vlk_ir::ir::StmtKind::Call(vlk_ir::ir::Call {
                target: Some(target),
                convention: vlk_types::types::Convention::O32 | vlk_types::types::Convention::N64,
                ..
            }) => Some(*target),
            _ => None,
        })
        .filter_map(|target| {
            let named = crate::analysis::summary::summary(program, target).further_from;
            (named != 0).then_some((target, named))
        })
        .collect();
    if image.go_code(ir.addr) {
        ir.listed_callees = ir
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .filter_map(|stmt| match &stmt.kind {
                vlk_ir::ir::StmtKind::Call(vlk_ir::ir::Call {
                    target: Some(target),
                    through: None,
                    ..
                }) => Some(*target),
                _ => None,
            })
            .filter(|target| vlk_loader::loader::go::argument_registers(image, *target).is_some())
            .collect();
        ir.callee_floats = ir
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .filter_map(|stmt| match &stmt.kind {
                vlk_ir::ir::StmtKind::Call(vlk_ir::ir::Call {
                    target: Some(target),
                    through: None,
                    floats_named: true,
                    convention,
                    ..
                }) if convention.go_registers() => Some(*target),
                _ => None,
            })
            .filter_map(|target| {
                crate::analysis::summary::summary(program, target)
                    .floats
                    .filter(|floats| *floats > 0)
                    .map(|floats| (target, floats))
            })
            .collect();
    }
    ir.callee_float_bits = ir
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter(|stmt| {
            matches!(
                &stmt.kind,
                vlk_ir::ir::StmtKind::Call(vlk_ir::ir::Call { args: Some(_), .. })
            )
        })
        .filter_map(|stmt| crate::lift::called(program.image(), stmt))
        .filter_map(|target| {
            let bits = Some(target)
                .filter(|target| program.image().functions.contains_key(target))
                .and_then(|target| crate::lift::soft_float::bits(program, target))
                .or_else(|| super::import_arguments::floats(program, target, &*ir))?;
            Some((target, bits))
        })
        .collect();
    let undecided = super::import_arguments::undecided_calls(program, &*ir);
    ir.undecided_calls.extend(undecided);
}

fn cleanup_before_split(
    ir: &mut FunctionIr,
    program: &Program,
    estimated_tables: bool,
    reached: &vlk_ir::ir::cfg::Cfg,
    deadline: Option<Instant>,
) -> Result<passes::deobfuscation::Simplification, Error> {
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    let changes = passes::optimize(ir, estimated_tables);
    passes::checked("analysis::lower_soft_float_calls", ir, |ir| {
        crate::lift::soft_float::lower_calls(ir, program);
    });
    passes::checked("analysis::constant_spills::forward", ir, |ir| {
        constant_spills::forward(ir, program)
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
    estimated_tables: bool,
    frame_slot_promotion: FrameSlotPromotion,
    deadline: Option<Instant>,
) -> Result<(), Error> {
    // The new variables leave copies between them to fold away, and values
    // spilled across calls that now survive them in their variables.
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    passes::copies::copy_propagate(ir);
    if !estimated_tables {
        if let Err(error) = passed(deadline) {
            return Err(error);
        }
        passes::memory::forward_stored_values(ir);
        if let Err(error) = passed(deadline) {
            return Err(error);
        }
        passes::memory::forward_spilled_variables(ir);
        if matches!(frame_slot_promotion, FrameSlotPromotion::Allowed) {
            passes::memory::promote_frame_slots(ir);
        }
    }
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
    super::extensions::assume(ir);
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
    super::extensions::forget(ir);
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
