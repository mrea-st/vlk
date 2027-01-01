use super::filled_range;
use crate::render::{InlineFunction, Symbols, render_with_dependencies};
use vlk_arch::arch::RegisterIndex;
use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, Expr, FunctionIr, RegRef, Stmt, StmtKind, VARIABLE_BASE};
use vlk_types::types::{CType, Param, Structure};

fn address(offset: u64) -> Expr {
    Expr::bin(BinOp::Add, Expr::reg(0, 64), Expr::number(offset))
}

#[test]
fn fill_extents_exhaustively_preserve_small_byte_arrays() {
    for first_width in [1, 2, 4, 8] {
        for width in [1, 2, 4, 8] {
            for first_offset in 0..=10 {
                for offset in 0..=10 {
                    let first = address(first_offset);
                    let next = address(offset);
                    let extent = filled_range(&first, &next, first_width, width);
                    assert_eq!(
                        extent.is_some(),
                        offset <= first_offset + first_width
                            && offset + u64::from(width) >= first_offset
                    );
                    let Some(extent) = extent else { continue };
                    let start = first_offset.min(offset) as usize;
                    assert_eq!(*extent.start, address(start as u64));
                    for byte in 0..=255u8 {
                        let mut original = [0x5a; 32];
                        original[first_offset as usize..(first_offset + first_width) as usize]
                            .fill(byte);
                        original[offset as usize..offset as usize + usize::from(width)].fill(byte);
                        let mut replacement = [0x5a; 32];
                        replacement[start..start + extent.bytes as usize].fill(byte);
                        assert_eq!(original, replacement);
                    }
                }
            }
        }
    }
    assert!(filled_range(&address(0), &Expr::reg(1, 64), 8, 8).is_none());
    assert!(filled_range(&address(0), &address(u64::MAX - 8), 8, 8).is_none());
    assert!(filled_range(&address(i64::MAX as u64), &address(0), 8, 8).is_none());
    assert!(filled_range(&address(0), &address(0), u64::MAX, 8).is_none());
}

fn fill_ir(isa: Isa, name: &str, first: u8, second: u8, offset: u64) -> FunctionIr {
    let mut ir = FunctionIr::single_block(
        isa,
        vec![
            Stmt::store(address(0), Expr::number(0xabababababababab), first),
            Stmt::store(address(offset), Expr::number(0xabababababababab), second),
            Stmt::ret(Expr::number(0)),
        ],
    );
    ir.name = Some(name.to_owned());
    ir.declaration.ret_type = CType::Void;
    ir.declaration.params = vec![Param::new(
        0,
        "data",
        CType::pointer_to(CType::Int {
            bytes: 1,
            signed: false,
        }),
    )];
    ir
}

#[test]
fn terminated_literal_stores_compile_and_preserve_all_bytes() {
    let mut source = String::from("#include <stdint.h>\n#include <string.h>\n");
    for (index, isa) in [Isa::X86_64, Isa::AArch64].into_iter().enumerate() {
        for reverse in [false, true] {
            let name = format!("literal_{index}_{}", u8::from(reverse));
            let mut ir = fill_ir(isa, &name, 4, 2, 4);
            ir.declaration.params[0].name = "__builtin_strcpy".to_owned();
            for (position, value) in [(0, 0x39225c3f), (1, 0x0061)] {
                let StmtKind::Store { value: stored, .. } =
                    &mut ir.code.blocks[0].stmts[position].kind
                else {
                    unreachable!()
                };
                *stored = Expr::number(value);
            }
            if reverse {
                ir.code.blocks[0].stmts.swap(0, 1)
            }
            let rendered = render_with_dependencies(&ir, &[], &Symbols::default(), &[]);
            assert_eq!(
                rendered.inline_functions,
                vec![InlineFunction {
                    function: "strcpy".to_owned(),
                    bytes: Some(6)
                }],
                "{}",
                rendered.code
            );
            assert!(
                rendered.code.contains("__builtin_strcpy((char *)"),
                "{}",
                rendered.code
            );
            source.push_str(&rendered.code);
        }
        for byte in 1..=255 {
            let name = format!("byte_{index}_{byte}");
            let mut ir = fill_ir(isa, &name, 2, 2, 2);
            for (position, value) in [(0, 0x6261), (1, byte)] {
                let StmtKind::Store { value: stored, .. } =
                    &mut ir.code.blocks[0].stmts[position].kind
                else {
                    unreachable!()
                };
                *stored = Expr::number(value);
            }
            let rendered = render_with_dependencies(&ir, &[], &Symbols::default(), &[]);
            let expected = if (0x20..0x7f).contains(&byte) || byte == 9 {
                vec![InlineFunction {
                    function: "strcpy".to_owned(),
                    bytes: Some(4),
                }]
            } else {
                Vec::new()
            };
            assert_eq!(rendered.inline_functions, expected, "{}", rendered.code);
            source.push_str(&rendered.code);
        }
    }
    source.push_str("int main(void) { _Alignas(8) unsigned char bytes[8]; unsigned char expected[8]={63,92,34,57,97,0,171,171};");
    for index in 0..2 {
        for reverse in 0..2 {
            source.push_str(&format!("memset(bytes,171,8); literal_{index}_{reverse}(bytes); if(memcmp(bytes,expected,8)) return 1;"));
        }
        for byte in 1..=255 {
            source.push_str(&format!("memset(bytes,171,8); byte_{index}_{byte}(bytes); if(bytes[0]!=97 || bytes[1]!=98 || bytes[2]!={byte} || bytes[3]!=0 || bytes[4]!=171) return 2;"));
        }
    }
    source.push_str("return 0;}\n");
    let directory = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .join("target/string-function-tests");
    std::fs::create_dir_all(&directory).unwrap();
    let input = directory.join("literals.c");
    let output = directory.join("literals");
    std::fs::write(&input, &source).unwrap();
    let compiled = std::process::Command::new("clang")
        .args(["-std=c11", "-Werror", "-O2", "-fno-strict-aliasing"])
        .arg(&input)
        .arg("-o")
        .arg(&output)
        .output()
        .unwrap();
    assert!(
        compiled.status.success(),
        "{}\n{source}",
        String::from_utf8_lossy(&compiled.stderr)
    );
    assert!(
        std::process::Command::new(&output)
            .status()
            .unwrap()
            .success()
    );
}

/// Two stores that do not write one run of a byte, or one terminated string, stay stores.
#[test]
fn stores_that_are_no_fill_or_string_stay_separate() {
    const FILL: u64 = 0xabab_abab_abab_abab;
    for (name, stores) in [
        ("a gap in a fill", [(0, FILL, 8), (9, FILL, 8)]),
        (
            "different fill bytes",
            [(0, FILL, 8), (4, 0xcdcd_cdcd_cdcd_cdcd, 8)],
        ),
        ("a gap in a string", [(0, 0x6162_6364, 4), (5, 0x0066, 2)]),
        (
            "a zero inside a string",
            [(0, 0x6162_0064, 4), (4, 0x0066, 2)],
        ),
        (
            "a string without its terminator",
            [(0, 0x6162_6364, 4), (4, 0x6566, 2)],
        ),
        (
            "bytes that are no text",
            [(0, 0x0101_0101, 4), (4, 0x0001, 2)],
        ),
    ] {
        for isa in [Isa::X86_64, Isa::AArch64] {
            let mut ir = fill_ir(isa, "bytes", 1, 1, 0);
            for (position, (offset, value, width)) in stores.into_iter().enumerate() {
                ir.code.blocks[0].stmts[position] =
                    Stmt::store(address(offset), Expr::number(value), width);
            }
            let rendered = render_with_dependencies(&ir, &[], &Symbols::default(), &[]);
            assert!(
                rendered.inline_functions.is_empty(),
                "{name} {isa}: {}",
                rendered.code
            );
        }
    }
}

#[test]
fn overlapping_fills_print_compile_and_execute_for_both_architectures() {
    let mut source = String::from("#include <stdint.h>\n#include <string.h>\n");
    let mut checks = String::new();
    let mut count = 0;
    for isa in [Isa::X86_64, Isa::AArch64] {
        for first in [1, 2, 4, 8] {
            for second in [1, 2, 4, 8] {
                for offset in 0..=u64::from(first) {
                    for reverse in [false, true] {
                        let name = format!("fill_{count}");
                        let mut ir = fill_ir(isa, &name, first, second, offset);
                        if count == 0 {
                            ir.declaration.params[0].name = "__builtin_memset".to_owned();
                        }
                        if reverse {
                            ir.code.blocks[0].stmts.swap(0, 1);
                        }
                        let rendered = render_with_dependencies(&ir, &[], &Symbols::default(), &[]);
                        let bytes = u64::from(first).max(offset + u64::from(second));
                        assert!(
                            rendered.code.contains("__builtin_memset"),
                            "{}",
                            rendered.code
                        );
                        assert_eq!(
                            rendered.inline_functions,
                            vec![InlineFunction {
                                function: "memset".to_owned(),
                                bytes: Some(bytes),
                            }]
                        );
                        source.push_str(&rendered.code);
                        checks.push_str(&format!(
                        "memset(a, seed, sizeof a); memset(b, seed, sizeof b); {name}(a+8); memset(b+8, 0xab, {first}); memset(b+8+{offset}, 0xab, {second}); if (memcmp(a,b,sizeof a)) return 1;\n"
                    ));
                        count += 1;
                    }
                }
            }
        }
    }
    for (index, isa) in [Isa::X86_64, Isa::AArch64].into_iter().enumerate() {
        let name = format!("move_{index}");
        let mut ir = fill_ir(isa, &name, 8, 8, 8);
        ir.declaration.params[0].name = "__builtin_memmove".to_owned();
        ir.declaration
            .params
            .push(Param::new(1, "source", ir.declaration.params[0].ty.clone()));
        let mut statements = Vec::new();
        for offset in [0, 8] {
            statements.push(Stmt::assign(
                vlk_ir::ir::RegRef::new(vlk_ir::ir::VARIABLE_BASE + offset as RegisterIndex, 64),
                Expr::load(
                    Expr::bin(BinOp::Add, Expr::reg(1, 64), Expr::number(offset)),
                    8,
                ),
            ));
        }
        for offset in [0, 8] {
            statements.push(Stmt::store(
                address(offset),
                Expr::reg(vlk_ir::ir::VARIABLE_BASE + offset as RegisterIndex, 64),
                8,
            ));
        }
        statements.push(Stmt::ret(Expr::number(0)));
        ir.code.blocks[0].stmts = statements;
        let rendered = render_with_dependencies(&ir, &[], &Symbols::default(), &[]);
        assert!(
            rendered.code.contains("__builtin_memmove("),
            "{}",
            rendered.code
        );
        assert_eq!(
            rendered.inline_functions,
            vec![InlineFunction {
                function: "memmove".to_owned(),
                bytes: Some(16)
            }]
        );
        source.push_str(&rendered.code);
        checks.push_str(&format!("for(unsigned i=0;i<40;++i) a[i]=b[i]=(unsigned char)(i+seed); {name}(a+8,a); memmove(b+8,b,16); if(memcmp(a,b,sizeof a)) return 2;\n"));
    }
    source.push_str(&format!("int main(void) {{ unsigned char a[40], b[40]; for (int seed=0; seed<256; ++seed) {{ {checks} }} return 0; }}\n"));
    let dir = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .join("target/fill-tests");
    std::fs::create_dir_all(&dir).unwrap();
    let input = dir.join("fills.c");
    let output = dir.join("fills");
    std::fs::write(&input, &source).unwrap();
    let compiled = std::process::Command::new("cc")
        .args(["-std=c11", "-Werror", "-O2", "-fno-inline"])
        .arg(&input)
        .arg("-o")
        .arg(&output)
        .output()
        .unwrap();
    assert!(
        compiled.status.success(),
        "{}",
        String::from_utf8_lossy(&compiled.stderr)
    );
    assert!(
        std::process::Command::new(output)
            .status()
            .unwrap()
            .success()
    );
}

#[test]
fn stores_in_a_function_are_not_printed_as_a_call_of_itself() {
    let code = |name| {
        let ir = fill_ir(Isa::X86_64, name, 8, 8, 8);
        render_with_dependencies(&ir, &[], &Symbols::default(), &[]).code
    };
    assert!(
        code("fill").contains("__builtin_memset"),
        "{}",
        code("fill")
    );
    assert!(
        !code("memset").contains("__builtin_memset"),
        "{}",
        code("memset")
    );
}

#[test]
fn a_copy_within_a_structure_of_data_is_one_statement() {
    let copied = |from: u64, known: u64| {
        let words = [0, 1].map(|part| RegRef::new(VARIABLE_BASE + part, 64));
        let at = |offset| Expr::address(0x1000 + from + offset);
        let mut ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![
                Stmt::assign(words[0], Expr::load(at(0), 8)),
                Stmt::assign(words[1], Expr::load(at(8), 8)),
                Stmt::store(address(0), Expr::reg(words[0].index, 64), 8),
                Stmt::store(address(8), Expr::reg(words[1].index, 64), 8),
                Stmt::ret(Expr::number(0)),
            ],
        );
        ir.declaration.params = vec![Param::new(0, "to", CType::pointer_to(CType::U64))];
        ir.types.structures = vec![Structure {
            name: "S1".to_owned(),
            fields: [0, 8, 0x10, 0x18].map(|at| (at, CType::U64)).to_vec(),
            size: None,
            elements: Vec::new(),
            names: Default::default(),
        }];
        ir.types.data = vec![(0x1000, CType::Named("struct S1".to_owned()), known)];
        crate::render::render(&ir, &[], &Symbols::default(), &[(0x1000, 0x100)])
    };
    let start = copied(0, 0x20);
    assert!(
        start.contains("__builtin_memmove(to, &g_1000, 16);"),
        "{start}"
    );
    let later = copied(0x10, 0x20);
    let bytes = "__builtin_memmove(to, (uint8_t *)&g_1000 + 0x10, 16);";
    assert!(later.contains(bytes), "{later}");
    // What follows the datum is no part of it.
    let beyond = copied(0x10, 0x18);
    assert!(!beyond.contains("memmove"), "{beyond}");
}
