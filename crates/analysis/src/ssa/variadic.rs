use vlk_ir::ir::{Call, Expr, FunctionIr, Stmt, StmtKind};
use vlk_loader::loader::Image;

pub(super) fn recover_i386_arguments(ir: &mut FunctionIr, image: &Image) {
    let mut pending = Vec::new();
    for (block, contents) in ir.blocks.iter().enumerate() {
        let mut call_index = 0;
        for (position, stmt) in contents.stmts.iter().enumerate() {
            if !matches!(&stmt.kind, StmtKind::Call(_)) {
                continue;
            }
            let ordinal = call_index;
            call_index += 1;
            let Some(prototype) = vlk_prototypes::prototypes::called(image, stmt) else {
                continue;
            };
            let Some(format) = prototype.format else {
                continue;
            };
            pending.push((block, position, ordinal, format, prototype));
        }
    }
    for (block, position, ordinal, format, prototype) in pending {
        let mut candidate = ir.clone();
        let StmtKind::Call(Call {
            kind,
            convention,
            args,
            ..
        }) = &mut candidate.blocks[block].stmts[position].kind
        else {
            continue;
        };
        *args = crate::lift::arguments(*kind, *convention, ir.isa, Some(prototype.fixed()), 0);
        crate::passes::frame_slots::settle_i386(&mut candidate);
        crate::passes::memory::forward_stored_values(&mut candidate);
        super::propagate_constants(&mut candidate);
        crate::passes::memory::forward_stored_values(&mut candidate);
        crate::passes::simplify::simplify(&mut candidate);
        let mut calls = candidate.blocks[block]
            .stmts
            .iter()
            .filter(|stmt| matches!(&stmt.kind, StmtKind::Call(_)));
        let Some(Stmt {
            kind: StmtKind::Call(Call {
                args: Some(args), ..
            }),
            ..
        }) = calls.nth(ordinal)
        else {
            continue;
        };
        let Some(Expr::Const(address)) = args.get(format) else {
            continue;
        };
        let Some(text) = super::c_string(image, *address) else {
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
    fn a_long_double_on_the_stack_takes_three_words() {
        // The format, then the twelve bytes of the x87 value: the two words
        // pushed and the one above them.
        let analysis = format_call("%Lf");
        assert_eq!(call_arguments(&analysis), Some(2));
        let text = vlk_render::render::render(&analysis.ir, &[], &Default::default(), &[]);
        assert!(
            text.contains("(union { uint32_t words[3]; long double value; }){ { 0, 0, "),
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
