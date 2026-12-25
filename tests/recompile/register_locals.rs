use super::*;
use vlk_arch::arch::RegisterIndex;

#[test]
fn printed_byte_loop_uses_named_narrow_locals() {
    // The compiler drops the calls of a function that does nothing, and the loop with them.
    for (name, effect) in [("loop", "{ __asm__ volatile(\"\"); }"), ("closed", "{}")] {
        byte_loop(&format!("register-locals-{name}"), effect);
    }
}

fn byte_loop(name: &str, effect: &str) {
    let flags = [
        "--target=aarch64-unknown-linux-gnu",
        "-O2",
        "-ffreestanding",
        "-fno-inline",
    ];
    let mut input = include_str!("register_locals.c").to_owned();
    input = input.replace(
        "extern void effect(void);",
        &format!("__attribute__((noinline)) void effect(void) {effect}"),
    );
    let Some(object) = common::compiler::object_file(name, &flags, &input) else {
        return;
    };
    if !common::tool_available("ld.lld", "narrow locals") {
        return;
    }
    let linked = common::compiler::link(
        name,
        &["-m", "aarch64linux", "--entry=decrement_byte"],
        &[&object],
    );
    let mut binary = Binary::open(&linked).expect("the linked file");
    let address = binary.find("decrement_byte").expect("the loop").addr;
    let effect = binary.find("effect").expect("the called function").addr;
    let global = *binary
        .image()
        .data_symbols
        .iter()
        .find(|(_, name)| name.as_str() == "byte_state")
        .expect("the state")
        .0;
    let mut ir = binary
        .analysis(address, None)
        .expect("its analysis")
        .ir
        .clone();
    ir.name = Some("decrement_byte".into());
    let symbols = vlk::render::Symbols {
        functions: [(effect, "effect".into())].into_iter().collect(),
        function_returns: [(effect, CType::Void)].into_iter().collect(),
        data: [(global, "state_ptr".into())].into_iter().collect(),
        ..Default::default()
    };
    let code = vlk::render::render(&ir, &[], &symbols, &[(global, 1)]);
    for index in 0..31 {
        assert!(
            !code
                .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                .any(|word| word == format!("x{index}") || word == format!("w{index}")),
            "{code}"
        );
    }
    assert!(!code.contains("0xffffffff"), "{code}");
    assert!(!code.contains("(int8_t)("), "{code}");
    let code = code.replace("extern uint8_t state_ptr;", "");
    let code = replace_c_identifier(&code, "state_ptr", "state");
    let registers: Vec<(RegisterIndex, u64)> = ir
        .declaration
        .params
        .iter()
        .map(|param| (param.index, 3))
        .collect();
    let count = if registers.is_empty() { "" } else { "3" };
    let mut source = String::from(HEADER);
    source.push_str(
        "static uint8_t state;\nstatic unsigned effects;\nvoid effect(void) { ++effects; }\n",
    );
    source.push_str(&code);
    source.push_str("int main(void) {\n");
    for value in [0, 1, 2, 0x7f, 0x80, 0x81, 0xff] {
        let outcome = eval::run(
            &ir,
            &eval::Setup {
                seed: value,
                convention: eval::Convention {
                    arguments: ir.declaration.convention.arguments(),
                    clobbered: ir.declaration.convention.clobbered(),
                },
                registers: &registers,
                memory: &[(global, value)],
                step_limit: trials::STEP_LIMIT,
            },
        );
        let Outcome::Return {
            value: result,
            calls,
            memory,
        } = outcome
        else {
            panic!("{outcome:?}\n{code}");
        };
        let byte = memory[&global];
        let expected = u32::from_ne_bytes(i32::from(byte as i8).to_ne_bytes());
        assert_eq!(result as u32, expected);
        writeln!(source, "state = {value}; effects = 0; if ((uint32_t)decrement_byte({count}) != UINT32_C({expected}) || state != {byte} || effects != {}) return 1;", calls.len()).expect("a string takes any text");
    }
    source.push_str("return 0;\n}\n");
    common::compiler::run_c(name, &source);
}

#[test]
fn printed_implicit_call_output_keeps_its_high_bits() {
    use vlk::ir::{CallOutput, RegRef, VARIABLE_BASE};
    use vlk::types::Registers;
    let ir = synthetic_ir(
        "keep_output",
        vec![Param::new(7, "input", CType::U64)],
        CType::U64,
        vec![
            Stmt::assign(RegRef::new(2, 64), Expr::reg(7, 64)),
            call(
                Convention::SysV,
                Some(0x1000),
                Some(vec![Expr::reg(2, 32)]),
                vec![CallOutput {
                    register: 2,
                    dest: RegRef::new(VARIABLE_BASE, 64),
                }],
                Some(Registers::default()),
            ),
            Stmt::ret(Expr::reg(VARIABLE_BASE, 64)),
        ],
    );
    let symbols = vlk::render::Symbols {
        functions: [(0x1000, "effect".into())].into_iter().collect(),
        function_returns: [(0x1000, CType::Void)].into_iter().collect(),
        ..Default::default()
    };
    let code = vlk::render::render(&ir, &[], &symbols, &[]);
    let mut source = String::from(HEADER);
    source.push_str(
        "static unsigned effects;\nvoid effect(uint32_t ignored) { (void)ignored; ++effects; }\n",
    );
    source.push_str(&code);
    source.push_str("int main(void) {\n");
    for value in [0, 1, 0xffff_ffff, 0x1234_5678_9abc_def0, u64::MAX] {
        let outcome = eval::run(
            &ir,
            &eval::Setup {
                seed: 1,
                registers: &[(7, value)],
                ..Default::default()
            },
        );
        let Outcome::Return {
            value: expected,
            calls,
            ..
        } = outcome
        else {
            panic!("{outcome:?}");
        };
        assert_eq!(expected, value);
        assert_eq!(calls.len(), 1);
        writeln!(source, "effects = 0; if (keep_output(UINT64_C({value})) != UINT64_C({expected}) || effects != 1) return 1;").unwrap();
    }
    source.push_str("return 0;\n}\n");
    common::compiler::run_c("implicit-call-output", &source);
}
