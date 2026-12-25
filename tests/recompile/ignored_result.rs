use super::*;

#[test]
fn printed_explicit_result_survives_callers_discarding_it() {
    check_result(false);
}

#[test]
fn declared_void_callees_do_not_gain_preserved_result_arguments() {
    check_result(true);
}

fn check_result(debug: bool) {
    let scratch = scratch_dir(&format!("ignored-result-{debug}"));
    let original = scratch.join("original.c");
    let executable = scratch.join("original");
    std::fs::write(&original, include_str!("ignored_result.c"))
        .expect("the generated test files must be writable");
    let compiled = Command::new(compiler())
        .args(["-O2", "-fno-inline"])
        .args(if debug {
            &[
                "--target=aarch64-unknown-linux-gnu",
                "-ffreestanding",
                "-c",
                "-g",
            ][..]
        } else {
            &[]
        })
        .arg(&original)
        .arg("-o")
        .arg(&executable)
        .output()
        .expect("the test compiler must be executable");
    assert!(compiled.status.success(), "{compiled:?}");
    let mut binary = Binary::open(&executable).expect("the compiled fixture must be readable");
    let prefix = if cfg!(target_os = "macos") && !debug {
        "_"
    } else {
        ""
    };
    let address = binary
        .find(&format!("{prefix}final_byte"))
        .expect("the compiled fixture must contain the requested function")
        .addr;
    let effect = binary
        .find(&format!("{prefix}effect"))
        .expect("the compiled fixture must contain the requested function")
        .addr;
    let mut ir = binary
        .analysis(address, None)
        .expect("the compiled fixture must support analysis")
        .ir
        .clone();
    ir.name = Some("returned_byte".into());
    let symbols = vlk::render::Symbols {
        functions: [(effect, "effect".into())].into_iter().collect(),
        function_returns: [(effect, CType::Void)].into_iter().collect(),
        ..Default::default()
    };
    let code = vlk::render::render(&ir, &[], &symbols, &[]);
    assert_ne!(ir.declaration.ret_type, CType::Void, "{code}");
    assert!(code.contains("return (int8_t)"), "{code}");
    assert_eq!(ir.declaration.params.len(), 1, "{code}");
    let mut source = String::from(HEADER);
    source.push_str("static unsigned effects;\n");
    source.push_str("static void effect(void) { ++effects; }\n");
    source.push_str(&code);
    source.push_str("int main(void) {\n");
    for value in 0..256u64 {
        let registers = [(ir.declaration.params[0].index, value)];
        let outcome = eval::run(
            &ir,
            &eval::Setup {
                seed: value,
                convention: eval::Convention {
                    arguments: ir.declaration.convention.arguments(),
                    clobbered: ir.declaration.convention.clobbered(),
                },
                registers: &registers,
                step_limit: trials::STEP_LIMIT,
                ..Default::default()
            },
        );
        let Outcome::Return {
            value: result,
            calls,
            ..
        } = outcome
        else {
            panic!("{outcome:?}");
        };
        assert_eq!(calls.len(), 1);
        let expected = value as u8 as i8 as i32 as u32;
        assert_eq!(result as u32, expected);
        writeln!(source, "effects = 0; if ((uint32_t)returned_byte({value}) != UINT32_C({expected}) || effects != 1) return 1;").expect("formatting into a String cannot fail");
    }
    source.push_str("return 0;\n}\n");
    common::compiler::run_c(&format!("ignored-result-{debug}"), &source);
    std::fs::remove_dir_all(scratch).ok();
}

#[test]
fn a_second_result_word_left_unset_is_no_argument() {
    // One way out returns without the value word, as an absent option has
    // none; the register it would be in is no argument for that.
    let Some(mut binary) = common::compiler::object(
        "unset-result-word",
        &["--target=x86_64-unknown-linux-gnu", "-O2", "-ffreestanding"],
        "struct option { long some; long value; };\n\
         __attribute__((noinline)) struct option find(const long *items, long count) {\n\
         struct option found;\n\
         found.some = 0;\n\
         for (long i = 0; i < count; i++)\n\
         if (items[i] > 9) { found.some = 1; found.value = items[i]; break; }\n\
         return found;\n\
         }\n\
         long first_big(const long *items, long count) {\n\
         struct option found = find(items, count);\n\
         return found.some ? found.value : -1;\n\
         }\n",
    ) else {
        return;
    };
    let addresses: Vec<u64> = ["find", "first_big"]
        .iter()
        .map(|name| {
            binary
                .find(name)
                .expect("the compiled fixture must contain the function")
                .addr
        })
        .collect();
    let units: Vec<_> = binary
        .decompile_many(&addresses, None)
        .expect("the program decompiles")
        .into_iter()
        .map(|unit| unit.expect("each function decompiles"))
        .collect();
    let code = vlk::render::join(&units);
    assert!(code.contains("find(uint64_t *a0, int64_t a1) {"), "{code}");
    assert!(code.contains("= find(a0, a1);"), "{code}");
}
