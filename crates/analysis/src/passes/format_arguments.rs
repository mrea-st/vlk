//! The arguments of calls to variadic library functions, from the format string each passes.

use crate::ssa::ranges::Ranges;
use vlk_ir::ir::{Call, Expr, FunctionIr, Stmt, StmtKind};
use vlk_loader::loader::Image;

/// Gives each call to a variadic library function the arguments its format
/// string's conversions take, where a constant format reaches the call.
pub fn count_variadic_arguments(ir: &mut FunctionIr, image: &Image) {
    if ir.isa == vlk_base::target::Isa::I386 {
        recover_i386_arguments(ir, image);
        return;
    }
    // The function a call reaches directly or through the slot of an import.
    let variadic = |stmt: &Stmt| {
        let name = match &stmt.kind {
            StmtKind::Call(Call {
                target: Some(target),
                ..
            }) => image
                .functions
                .get(target)
                .and_then(|function| function.name.as_deref()),
            StmtKind::Call(Call {
                through: Some(through),
                ..
            }) => vlk_prototypes::prototypes::import_name(image, through),
            _ => None,
        };
        let Some(name) = name else {
            return None;
        };
        let Some(prototype) = vlk_prototypes::prototypes::for_image(name, image) else {
            return None;
        };
        if prototype.format.is_none() {
            return None;
        }
        Some(prototype)
    };
    let pending = ir.blocks.iter().flat_map(|block| &block.stmts).any(|stmt| {
        matches!(&stmt.kind, StmtKind::Call(Call { args: None, .. })) && variadic(stmt).is_some()
    });
    if !pending {
        return;
    }
    let Some(ssa) = crate::ssa::build(ir) else {
        return;
    };
    let ranges = Ranges::solve(&ssa);
    for (block, contents) in ir.blocks.iter_mut().enumerate() {
        for (position, stmt) in contents.stmts.iter_mut().enumerate() {
            let Some(prototype) = variadic(stmt) else {
                continue;
            };
            let StmtKind::Call(Call {
                kind,
                args: args @ None,
                convention,
                ..
            }) = &mut stmt.kind
            else {
                continue;
            };
            let Some(format) = prototype.format else {
                continue;
            };
            let registers = convention.arguments();
            let Some(register) = registers.get(format) else {
                continue;
            };
            let Some(address) = ssa
                .implicit_reads
                .get(&(block, position))
                .and_then(|reads| reads.iter().find(|(read, _)| read == register))
                .and_then(|(_, value)| ranges.constant(*value))
            else {
                continue;
            };
            let Some(format) = crate::lift::format_string(image, address) else {
                continue;
            };
            // A call that names no arguments passes those in the argument
            // registers; a placement anywhere else, on the stack or in vector
            // registers, is the lifter's to make, where the call is first
            // written.
            let word = vlk_arch::arch::pointer_bytes(ir.isa) * 8;
            *args =
                crate::lift::format_call_arguments(image, *kind, *convention, prototype, &format)
                    .filter(|placed| {
                        placed.len() <= registers.len()
                            && placed
                                .iter()
                                .zip(registers)
                                .all(|(arg, register)| *arg == Expr::reg(*register, word))
                    });
        }
    }
}

fn recover_i386_arguments(ir: &mut FunctionIr, image: &Image) {
    let mut pending = Vec::new();
    for (block, contents) in ir.blocks.iter().enumerate() {
        for (position, stmt) in contents.stmts.iter().enumerate() {
            let prototype = vlk_prototypes::prototypes::called(image, stmt);
            if let Some(prototype) = prototype
                && let Some(format) = prototype.format
            {
                pending.push((block, position, format, prototype));
            }
        }
    }
    if pending.is_empty() {
        return;
    }
    // What each call finds in the words of its named arguments.
    let mut named = ir.clone();
    for (block, position, _, prototype) in &pending {
        if let StmtKind::Call(Call {
            kind,
            convention,
            args,
            ..
        }) = &mut named.blocks[*block].stmts[*position].kind
        {
            *args = crate::lift::arguments(*kind, *convention, ir.isa, Some(prototype.fixed()), 0);
        }
    }
    let Some(mut ssa) = crate::ssa::build(&named) else {
        return;
    };
    if crate::ssa::memory::Memory::name(&mut ssa, 32, false).is_none() {
        return;
    }
    let ranges = Ranges::solve(&ssa);
    for (block, position, format, prototype) in pending {
        let StmtKind::Call(Call {
            args: Some(args), ..
        }) = &ssa.ir.blocks[block].stmts[position].kind
        else {
            continue;
        };
        let Some(text) = args
            .get(format)
            .and_then(|address| ranges.folded(address, block))
            .and_then(|(address, _)| crate::lift::format_string(image, address))
        else {
            continue;
        };
        let model = vlk_arch::arch::DataModel::of(image.isa, image.format);
        let named: Vec<_> = prototype.integer_params().cloned().collect();
        let StmtKind::Call(Call {
            kind,
            convention,
            args,
            ..
        }) = &mut ir.blocks[block].stmts[position].kind
        else {
            continue;
        };
        let Some(unnamed) = vlk_prototypes::prototypes::placed_conversions(
            &text,
            prototype.scans,
            vlk_prototypes::prototypes::Dialect::of(image),
            *convention,
            model,
        ) else {
            continue;
        };
        // Even where the code is seen to store the argument words, only the
        // format tells which of them make one value.
        if let Some(placed) = crate::lift::variadic_arguments(
            image.isa,
            *kind,
            image.abi(*convention),
            &named,
            &unnamed,
        ) {
            *args = Some(placed);
        }
    }
}

#[cfg(test)]
mod tests {
    use vlk_base::target::Isa;
    use vlk_loader::loader::{Function, Image};

    /// The analysis of a function that pushes two zero words and a format,
    /// then calls `printf` through its import.
    fn format_call(format: &str) -> crate::analysis::Analysis {
        let mut bytes = vec![
            0x6a, 0, 0x6a, 0, 0x68, 0x40, 0x10, 0, 0, 0xff, 0x15, 0, 0x20, 0, 0, 0x83, 0xc4, 12,
            0xc3,
        ];
        let size = bytes.len() as u64;
        bytes.resize(0x40, 0);
        bytes.extend_from_slice(format.as_bytes());
        bytes.push(0);
        let mut program =
            vlk_program::program::Program::new(Image::from_code(Isa::I386, 0x1000, bytes));
        program.image_mut().imports.insert(0x2000, "printf".into());
        let function = Function {
            addr: 0x1000,
            size: Some(size),
            size_estimated: false,
            name: Some("format_call".into()),
            aliases: Vec::new(),
            library: None,
            sources: Vec::new(),
        };
        program
            .image_mut()
            .functions
            .insert(function.addr, function.clone());
        crate::analysis::analyze(&program, &function, None)
            .expect("unknown arguments must remain printable")
    }

    fn call_arguments(analysis: &crate::analysis::Analysis) -> Option<usize> {
        analysis
            .ir
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .find_map(|stmt| match &stmt.kind {
                vlk_ir::ir::StmtKind::Call(vlk_ir::ir::Call { args, .. }) => {
                    Some(args.as_ref().map(Vec::len))
                }
                _ => None,
            })
            .flatten()
    }

    #[test]
    fn a_long_double_on_the_stack_is_one_argument() {
        // The format, then the twelve bytes of the x87 value: the two words
        // pushed and the one above them.
        let analysis = format_call("%Lf");
        assert_eq!(call_arguments(&analysis), Some(2));
        let text = vlk_render::render::render(&analysis.ir, &[], &Default::default(), &[]);
        assert!(
            text.contains("(union { uint64_t words[2]; long double value; }){ { 0, "),
            "{text}"
        );
    }

    #[test]
    fn eight_byte_stack_arguments_take_two_words() {
        // The format, then one value made of the two words pushed, or two
        // values of one word each.
        for (format, count) in [
            ("%lld", 2),
            ("%jd", 2),
            ("%f", 2),
            ("%d %d", 3),
            ("%ld %zu", 3),
        ] {
            assert_eq!(
                call_arguments(&format_call(format)),
                Some(count),
                "{format}"
            );
        }
    }
}
