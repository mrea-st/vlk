use crate::common;

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;
use std::time::Instant;

use serde_json::json;
use vlk::addr::Word;
use vlk::emulation;
use vlk::ir::Cond;
use vlk::service::Binary;
use vlk::symbolic::{self, Options, State, Step, Stop, Term};

fn solver_available() -> bool {
    common::solver_available("symbolic execution")
}

fn fixtures() -> &'static Path {
    static DIRECTORY: OnceLock<PathBuf> = OnceLock::new();
    DIRECTORY.get_or_init(|| common::built("make_symbolic_fixtures.sh", &[]))
}

fn from_json<T: serde::de::DeserializeOwned>(value: serde_json::Value) -> T {
    serde_json::from_value(value).expect("the value has the form of the interface")
}

/// The concrete execution of `name` from the inputs a search found.
fn replay(binary: &Binary, name: &str, setup: serde_json::Value) -> emulation::Report {
    let report = emulation::run(binary, name, &from_json(setup), None).expect("an emulation");
    assert!(report.error.is_none(), "{name}: {report:?}");
    report
}

/// One of the fixtures' programs for this host, given `stdin`.
fn native(program: &str, arguments: &[&str], stdin: &[u8]) -> std::process::Output {
    use std::io::Write as _;
    use std::process::Stdio;

    let mut child = Command::new(fixtures().join(program))
        .args(arguments)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("the program starts");
    let mut input = child.stdin.take().expect("a pipe to the program");
    input.write_all(stdin).expect("the program takes its input");
    drop(input);
    child.wait_with_output().expect("the program ends")
}

fn binary(arch: &str, opt: u8) -> Binary {
    Binary::open(&fixtures().join(format!("{arch}-O{opt}.elf"))).expect("a fixture")
}

fn options(binary: &Binary, name: &str) -> Options {
    let mut options: Options = serde_json::from_value(json!({
        "find": [format!("0x{:x}", binary.find("success").expect("a function of the fixture").addr)],
        "avoid": [format!("0x{:x}", binary.find("failure").expect("a function of the fixture").addr)],
        "memory": [{"address": "0x10000000", "size": 4}],
        "argumentValues": ["0x10000000"], "pathLimit": 512
    }))
    .expect("options of the search");
    if name == "arguments" {
        options.argv = vec![1, 3];
        options.argument_values.clear();
        options.memory.clear();
    }
    if matches!(name, "getchar_password" | "read_checksum") {
        options.stdin = 4;
        options.argument_values.clear();
        options.memory.clear();
    }
    options
}

#[test]
fn crackme_paths_match_concrete_execution() {
    if !solver_available() {
        return;
    }
    for arch in ["i386", "x86_64", "aarch64"] {
        for opt in [0, 2] {
            let binary = binary(arch, opt);
            for name in [
                "password",
                "checksum",
                "arguments",
                "counted",
                "avoided",
                "indirect",
                "getchar_password",
                "read_checksum",
                "nested",
            ] {
                let options = options(&binary, name);
                let start = Instant::now();
                let report = symbolic::explore(&binary, name, &options, None).unwrap();
                eprintln!(
                    "{arch} O{opt} {name}: {:?}, {} states",
                    start.elapsed(),
                    report.paths
                );
                assert!(
                    report.found,
                    "{arch} O{opt} {name}: {} {:?}",
                    report.reason, report.diagnostics
                );
                let inputs = report.inputs.unwrap();
                let mut setup = json!({
                    "arguments": options.argument_values.iter().map(|value| match value {Word::Text(text) => text.clone(), Word::Integer(value) => value.to_string()}).collect::<Vec<_>>(),
                    "end": options.find.iter().map(|value| match value {Word::Text(text) => text.clone(), Word::Integer(value) => value.to_string()}).collect::<Vec<_>>(),
                    "stdin": {"hex": common::hex(&inputs.stdin)},
                    "memory": inputs.memory.iter().map(|(address, byte)| json!({"address": address, "bytes": [byte]})).collect::<Vec<_>>()
                });
                if name == "arguments" {
                    setup.as_object_mut().unwrap().remove("arguments");
                    setup["argv"] = json!(
                        inputs
                            .argv
                            .into_iter()
                            .map(|bytes| String::from_utf8(bytes).unwrap())
                            .collect::<Vec<_>>()
                    );
                }
                let setup = serde_json::from_value(setup).unwrap();
                let concrete = emulation::run(&binary, name, &setup, None).unwrap();
                assert_eq!(
                    concrete.reason, "end address",
                    "{arch} O{opt} {name}: {:?}",
                    concrete.error
                );
            }
        }
    }
}

#[test]
fn state_constraints_forks_values_and_memory() {
    if !solver_available() {
        return;
    }
    let binary = binary("x86_64", 0);
    let mut state = State::new(&binary, "password", &Options::default()).unwrap();
    let x = state.symbolic().unwrap();
    state
        .constrain(Cond::Cs, &x, &Term::constant(10), 64)
        .unwrap();
    state
        .constrain(Cond::Ls, &x, &Term::constant(12), 64)
        .unwrap();
    assert_eq!(state.evaluate(&x, 4).unwrap(), [10, 11, 12]);
    assert_eq!(state.bounds(&x).unwrap(), Some((10, 12)));
    let mut fork = state.clone();
    fork.constrain(Cond::Eq, &x, &Term::constant(11), 64)
        .unwrap();
    assert_eq!(fork.evaluate(&x, 4).unwrap(), [11]);
    assert_eq!(state.evaluate(&x, 4).unwrap(), [10, 11, 12]);
    fork.write_register(7, x.clone()).unwrap();
    assert_eq!(
        fork.evaluate(&fork.read_register(7).unwrap(), 1).unwrap(),
        [11]
    );
    fork.write_memory(&binary, 0x10000000, std::slice::from_ref(&x))
        .unwrap();
    assert_eq!(
        fork.evaluate(&fork.read_memory(&binary, 0x10000000, 1).unwrap()[0], 1)
            .unwrap(),
        [11]
    );
    fork.constrain(Cond::Eq, &x, &Term::constant(99), 64)
        .unwrap();
    assert!(!fork.satisfiable().unwrap());
    assert!(fork.evaluate(&x, 1).unwrap().is_empty());
    assert!(state.read_memory(&binary, u64::MAX, 2).is_err());
    assert!(
        state
            .write_memory(
                &binary,
                binary.find("password").unwrap().addr,
                &[Term::constant(0)]
            )
            .is_err()
    );
    let other = State::new(&binary, "password", &Options::default()).unwrap();
    assert!(other.evaluate(&x, 1).is_err());
}

#[test]
fn deterministic_search_and_budgets() {
    if !solver_available() {
        return;
    }
    let binary = binary("aarch64", 2);
    let options = options(&binary, "password");
    let first = symbolic::explore(&binary, "password", &options, None).unwrap();
    assert_eq!(
        first,
        symbolic::explore(&binary, "password", &options, None).unwrap()
    );
    let short = Options {
        step_limit: 1,
        ..options.clone()
    };
    assert_eq!(
        symbolic::explore(&binary, "password", &short, None)
            .unwrap()
            .reason,
        "step budget"
    );
    let short = Options {
        path_limit: 1,
        ..options.clone()
    };
    assert_eq!(
        symbolic::explore(&binary, "password", &short, None)
            .unwrap()
            .reason,
        "path budget"
    );
    let avoided = Options {
        avoid: options.find.clone(),
        ..options.clone()
    };
    assert!(
        !symbolic::explore(&binary, "password", &avoided, None)
            .unwrap()
            .found
    );
    let mut state = State::new(&binary, "password", &options).unwrap();
    assert!(matches!(
        state.step(&binary, &[state.address()]).unwrap(),
        Step::Reached
    ));
    let mut options = options;
    options.arguments = vec![0];
    options.argument_values.clear();
    options.memory.clear();
    assert!(
        symbolic::explore(&binary, "recurse", &options, None)
            .unwrap()
            .found
    );
}

#[test]
fn an_exploration_excludes_the_options_of_other_operations() {
    let path = fixtures().join("x86_64-O0.elf");
    for extra in [
        vec!["--limit", "1"],
        vec!["ignored-function"],
        vec!["--emulate"],
    ] {
        let invalid = common::command_line()
            .args(["--explore", "getchar_password", "--find", "0x1"])
            .arg(&path)
            .args(extra)
            .output()
            .unwrap();
        assert_eq!(invalid.status.code(), Some(2), "{invalid:?}");
    }
}

#[test]
fn a_script_constrains_forks_and_steps_a_state() {
    if !solver_available() {
        return;
    }
    let path = fixtures().join("x86_64-O0.elf");
    let code = format!(
        r#"
const b = vlk.open({});
const s = b.symbolic('password', {{arguments:[0]}});
const x = s.readRegister(7);
const c = s.constant(42);
s.constrain(x, 'eq', c);
const f = s.fork();
f.writeRegister(0, c);
f.writeMemory('0x10000000', [x]);
const bytes = f.readMemory('0x10000000', 1);
const result = [s.evaluate(x), s.bounds(x), f.evaluate(f.readRegister(0)), f.evaluate(bytes[0]), s.satisfiable(), s.step([s.address()]).reason];
f.constrain(x, 'ne', c);
result.push(f.satisfiable());
f.dispose(); s.dispose();
result;
"#,
        json!(path)
    );
    assert_eq!(
        serde_json::from_str::<serde_json::Value>(&common::script(&code)).unwrap(),
        json!([
            ["0x2a"],
            ["0x2a", "0x2a"],
            ["0x2a"],
            ["0x2a"],
            true,
            "address",
            false
        ])
    );
}

#[test]
fn missing_solver_only_affects_symbolic_operations() {
    let path = fixtures().join("x86_64-O0.elf");
    let output = common::command_line()
        .env("VLK_SOLVER", "vlk-missing-smt-solver")
        .args(["--explore", "password", "--find", "0x1"])
        .arg(&path)
        .output()
        .unwrap();
    assert!(!output.status.success());
    assert!(String::from_utf8_lossy(&output.stderr).contains("cannot start solver"));
    let output = common::command_line()
        .env("VLK_SOLVER", "vlk-missing-smt-solver")
        .args(["--functions"])
        .arg(path)
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
}

#[cfg(unix)]
#[test]
fn a_solver_that_ends_between_two_queries_is_an_error() {
    let path = fixtures().join("x86_64-O0.elf");
    let solver = "sh -c 'while read -r line; do case $line in *check-sat*) break;; esac; done; \
                  exec <&-; echo sat; exec sleep 60'";
    let command = |arguments: &[&str]| {
        let mut command = common::command_line();
        command.env("VLK_SOLVER", solver).args(arguments);
        command
    };
    let explored = command(&["--explore", "password", "--find", "0x1"])
        .arg(&path)
        .output()
        .unwrap();
    assert_eq!(explored.status.code(), Some(1), "{explored:?}");
    let error = String::from_utf8_lossy(&explored.stderr);
    assert!(error.contains("writing to solver"), "{error}");

    let mut server = command(&["--serve"])
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    let code = format!(
        "vlk.open({}).symbolic('password').satisfiable()",
        json!(path)
    );
    let mut input = server.stdin.take().unwrap();
    for request in [
        json!({"id": 0, "code": code}),
        json!({"id": 1, "code": "'here'"}),
    ] {
        std::io::Write::write_all(&mut input, format!("{request}\n").as_bytes()).unwrap();
    }
    drop(input);
    let output = server.wait_with_output().unwrap();
    assert!(output.status.success(), "{output:?}");
    let answers = String::from_utf8_lossy(&output.stdout);
    let answers: Vec<&str> = answers.lines().collect();
    assert!(answers[0].contains("writing to solver"), "{answers:?}");
    assert!(answers[1].contains("here"), "{answers:?}");
}

#[test]
fn nested_expressions_preserve_intermediate_values_and_widths() {
    if !solver_available() {
        return;
    }
    use vlk::ir::{BinOp, Expr};
    for arch in ["x86_64", "aarch64"] {
        let binary = binary(arch, 0);
        let mut state = State::new(&binary, "password", &Options::default()).unwrap();
        let x = state.symbolic().unwrap();
        state
            .constrain(Cond::Eq, &x, &Term::constant(0xffff_ffff), 64)
            .unwrap();
        state.write_register(0, x).unwrap();
        let sum = Expr::unfolded(BinOp::Add, Expr::reg(0, 32), Expr::number(1));
        let expression = Expr::unfolded(BinOp::Shr, sum, Expr::number(32));
        let result = state.expression(&binary, &expression).unwrap();
        assert_eq!(state.evaluate(&result, 1).unwrap(), [1]);
        state
            .write_register(0, Term::constant(0xffff_ffff))
            .unwrap();
        let result = state.expression(&binary, &expression).unwrap();
        assert_eq!(state.evaluate(&result, 1).unwrap(), [1]);
        let select = Expr::choice(
            Cond::Eq,
            Expr::number(1),
            Expr::number(1),
            Expr::number(7),
            Expr::load(Expr::number(0), 8),
        );
        let result = state.expression(&binary, &select).unwrap();
        assert_eq!(state.evaluate(&result, 1).unwrap(), [7]);
    }
}

#[test]
fn address_enumeration_reports_incomplete_search() {
    if !solver_available() {
        return;
    }
    let binary = binary("x86_64", 0);
    let mut options = options(&binary, "indirect");
    options.address_limit = 1;
    let report = symbolic::explore(&binary, "indirect", &options, None).unwrap();
    assert!(
        !report.found,
        "first array element does not satisfy the check"
    );
    assert_eq!(
        report.reason, "address enumeration bound reached",
        "{report:?}"
    );
    options.address_limit = 4;
    assert!(
        symbolic::explore(&binary, "indirect", &options, None)
            .unwrap()
            .found
    );
}

#[test]
fn branch_parent_and_terminal_states_cannot_skip_execution() {
    if !solver_available() {
        return;
    }
    let binary = binary("x86_64", 0);
    let options = options(&binary, "password");
    let mut state = State::new(&binary, "password", &options).unwrap();
    let Step::Branch(successors) = state.step(&binary, &[]).unwrap() else {
        panic!("password comparison must branch");
    };
    assert_eq!(successors.len(), 2);
    assert!(matches!(
        state
            .step(&binary, &[])
            .expect("symbolic fixture operation succeeds"),
        Step::Stopped(Stop::Forked)
    ));
    let mut concrete = State::new(&binary, "success", &Options::default())
        .expect("symbolic fixture operation succeeds");
    assert!(matches!(
        concrete
            .step(&binary, &[])
            .expect("symbolic fixture operation succeeds"),
        Step::Stopped(Stop::Return)
    ));
    assert!(matches!(
        concrete
            .step(&binary, &[])
            .expect("symbolic fixture operation succeeds"),
        Step::Stopped(Stop::Return)
    ));
}

#[test]
fn scalar_terms_match_the_ir_evaluator_on_edge_inputs() {
    if !solver_available() {
        return;
    }
    use vlk::eval::{self, Outcome, Setup};
    use vlk::ir::{BinOp, Block, Expr, Stmt};
    let values = [
        0,
        1,
        0x7f,
        0x80,
        0xff,
        0x7fff,
        0x8000,
        0xffff,
        0x7fff_ffff,
        0x8000_0000,
        0xffff_ffff,
        1 << 63,
        u64::MAX,
    ];
    let operations = [
        BinOp::Add,
        BinOp::Sub,
        BinOp::Mul,
        BinOp::MulHigh,
        BinOp::MulHighS,
        BinOp::And,
        BinOp::Or,
        BinOp::Xor,
        BinOp::Shl,
        BinOp::Shr,
        BinOp::Sar,
        BinOp::DivU,
        BinOp::DivS,
        BinOp::ModU,
        BinOp::ModS,
    ];
    for arch in ["x86_64", "aarch64"] {
        let mut binary = binary(arch, 0);
        let address = binary.find("success").unwrap().addr;
        let mut ir = binary.analysis(address, None).unwrap().ir.clone();
        ir.declaration.params.clear();
        let mut state = State::new(&binary, "password", &Options::default()).unwrap();
        let x = state.symbolic().unwrap();
        let y = state.symbolic().unwrap();
        state.write_register(0, x.clone()).unwrap();
        state.write_register(1, y.clone()).unwrap();
        for width in [8, 16, 32, 64] {
            for (index, &a) in values.iter().enumerate() {
                let b = values[(index * 5 + 3) % values.len()];
                let mut sample = state.clone();
                sample
                    .constrain(Cond::Eq, &x, &Term::constant(a), 64)
                    .unwrap();
                sample
                    .constrain(Cond::Eq, &y, &Term::constant(b), 64)
                    .unwrap();
                for op in operations {
                    let expression = Expr::unfolded(op, Expr::reg(0, width), Expr::reg(1, width));
                    *ir.code.blocks = vec![Block {
                        start: 0,
                        stmts: vec![Stmt::ret(expression.clone())],
                    }];
                    let registers = [(0, a), (1, b)];
                    let setup = Setup {
                        seed: 0,
                        registers: &registers,
                        step_limit: 10,
                        ..Default::default()
                    };
                    let reference = eval::run(&ir, &setup);
                    let term = sample.expression(&binary, &expression);
                    match reference {
                        Outcome::Return { value, .. } => {
                            let term = term.unwrap();
                            let mut mismatch = sample.clone();
                            mismatch
                                .constrain(Cond::Ne, &term, &Term::constant(value), 64)
                                .unwrap();
                            assert!(
                                !mismatch.satisfiable().unwrap(),
                                "{arch} {width} {op:?} {a:x} {b:x}"
                            );
                        }
                        Outcome::Unknown(_) => assert!(term.is_err()),
                        Outcome::Trap { .. } => panic!("scalar expression cannot trap"),
                    }
                }
            }
        }
    }
}

#[test]
fn initial_state_writes_are_in_the_concrete_inputs() {
    if !solver_available() {
        return;
    }
    for arch in ["x86_64", "aarch64"] {
        let binary = binary(arch, 0);
        let options = options(&binary, "avoided");
        let mut state = State::new(&binary, "avoided", &options).expect("symbolic fixture state");
        state
            .write_memory(&binary, 0x10000000, &[Term::constant(42)])
            .expect("writable input byte");
        let report = state.explore(&binary, &options).expect("valid search");
        assert!(report.found, "{report:?}");
        let inputs = report.inputs.expect("found input");
        assert_eq!(inputs.memory["0x10000000"], 42);
        let replay: emulation::Options = serde_json::from_value(json!({
            "arguments": ["0x10000000"],
            "end": [binary.find("success").expect("success function").addr],
            "memory": inputs.memory.iter().map(|(address, byte)| json!({"address": address, "bytes": [byte]})).collect::<Vec<_>>()
        })).expect("concrete input writes");
        let concrete = emulation::run(&binary, "avoided", &replay, None).expect("concrete replay");
        assert_eq!(concrete.reason, "end address", "{:?}", concrete.error);
        let mut options = options;
        options.memory.clear();
        options.argument_values.clear();
        options.arguments = vec![0];
        let mut state = State::new(&binary, "recurse", &options).expect("symbolic argument state");
        let register = vlk::lift::convention_of(
            binary.program(),
            binary.find("recurse").expect("recursive function").addr,
        )
        .arguments()[0];
        state
            .write_register(register, Term::constant(3))
            .expect("initial physical argument");
        let report = state
            .explore(&binary, &options)
            .expect("valid recursive search");
        assert!(report.found, "{report:?}");
        assert_eq!(report.inputs.expect("found input").arguments[&0], "0x3");
        let replay: emulation::Options = serde_json::from_value(json!({
            "arguments": [3], "end": [binary.find("success").expect("success function").addr]
        }))
        .expect("concrete recursive argument");
        let concrete =
            emulation::run(&binary, "recurse", &replay, None).expect("concrete recursion replay");
        assert_eq!(concrete.reason, "end address", "{:?}", concrete.error);
    }
}

#[test]
fn imported_stop_addresses_are_rejected_instead_of_ignored() {
    if !solver_available() {
        return;
    }
    let binary = binary("x86_64", 0);
    let mut options = options(&binary, "getchar_password");
    let slot = *binary
        .image()
        .imports
        .keys()
        .next()
        .expect("imported stream hook");
    options.avoid = vec![Word::Text(format!("0x{slot:x}"))];
    let error = symbolic::explore(&binary, "getchar_password", &options, None)
        .expect_err("imported stop is unsupported");
    assert!(error.to_string().contains("imported address"));
}

#[test]
fn library_models_solve_for_inputs_the_library_accepts() {
    // Every model once; the targets differ only in where a call finds its
    // arguments: registers, the stack, a pair of words, an array of texts.
    const PASSING: [&str; 5] = [
        "scan_stack",
        "scan_eof",
        "wide_output_check",
        "bound_descriptor",
        "argv_three",
    ];
    if !solver_available() {
        return;
    }
    for (arch, opt) in [
        ("x86_64", 2),
        ("x86_64", 0),
        ("i386", 2),
        ("i386", 0),
        ("aarch64", 2),
        ("aarch64", 0),
    ] {
        let binary = binary(arch, opt);
        for (name, stdin, argv) in [
            ("scan_stream", 3, &[][..]),
            ("scan_stack", 9, &[]),
            ("scan_decimal", 2, &[]),
            ("scan_signed", 4, &[]),
            ("scan_invalid", 1, &[]),
            ("scan_eof", 0, &[]),
            ("scan_unsigned_sign", 3, &[]),
            ("scan_unsigned", 2, &[]),
            ("scan_hex", 2, &[]),
            ("scan_text", 3, &[]),
            ("scan_characters", 3, &[]),
            ("scan_string", 2, &[]),
            ("line_compare", 3, &[]),
            ("allocated_line", 3, &[]),
            ("freed_line", 3, &[]),
            ("large_allocation", 1, &[]),
            ("integer_check", 2, &[]),
            ("integer_hex", 2, &[]),
            ("copy_check", 3, &[]),
            ("output_check", 1, &[]),
            ("wide_output_check", 1, &[]),
            ("bound_descriptor", 1, &[]),
            ("argv_one", 0, &[1]),
            ("argv_two", 0, &[0, 3]),
            ("argv_three", 0, &[1, 0, 3]),
        ] {
            if (arch, opt) != ("x86_64", 2) && !PASSING.contains(&name) {
                continue;
            }
            let label = format!("{arch} O{opt} {name}");
            let options: Options = from_json(json!({
                "stdin": stdin, "argv": argv, "stdinDescriptors": [7],
                "returns": {"eq": 1}, "pathLimit": 4096
            }));
            let report = symbolic::solve(&binary, name, &options, None).unwrap();
            assert!(report.found, "{label}: {report:?}");
            let inputs = report.inputs.unwrap();
            let argv: Vec<String> = inputs
                .argv
                .iter()
                .map(|bytes| String::from_utf8(bytes.clone()).unwrap())
                .collect();
            let arguments: Vec<&str> = std::iter::once(name)
                .chain(argv.iter().map(String::as_str))
                .collect();
            let reference = native("native-libc", &arguments, &inputs.stdin);
            assert!(reference.status.success(), "{label}: {inputs:?}");
            assert_eq!(reference.stdout, inputs.stdout, "{label}");
            let mut setup =
                json!({"stdin": {"hex": common::hex(&inputs.stdin)}, "stdinDescriptors": [7]});
            if !argv.is_empty() {
                setup["argv"] = json!(argv);
            }
            let concrete = replay(&binary, name, setup);
            assert_eq!(concrete.return_value, "0x1", "{label}: {concrete:?}");
            assert_eq!(concrete.stdout.as_bytes(), inputs.stdout, "{label}");
        }
    }
}

#[test]
fn thirteen_decimal_relations_preserve_symbolic_values() {
    if !solver_available() {
        return;
    }
    for arch in ["i386", "x86_64", "aarch64"] {
        let binary = binary(arch, 2);
        let short: Options = serde_json::from_value(json!({
            "stdin": 1, "returns": {"eq":1}, "pathLimit":128
        }))
        .unwrap();
        let report = symbolic::solve(&binary, "scan_many", &short, None).unwrap();
        assert!(!report.found, "{arch}: {report:?}");
        assert_eq!(report.reason, "paths exhausted", "{arch}: {report:?}");
        let options: Options = serde_json::from_value(json!({
            "stdin": 143, "returns": {"eq":1}, "pathLimit":4096
        }))
        .unwrap();
        let report = symbolic::solve(&binary, "scan_many", &options, None).unwrap();
        assert!(report.found, "{arch}: {report:?}");
        let inputs = report.inputs.unwrap();
        let replay = serde_json::from_value(json!({
            "stdin":{"hex": common::hex(&inputs.stdin)}
        }))
        .unwrap();
        let report = emulation::run(&binary, "scan_many", &replay, None).unwrap();
        assert_eq!(report.return_value, "0x1", "{arch}: {report:?}");
        assert!(
            native("native-libc", &["scan_many"], &inputs.stdin)
                .status
                .success(),
            "{arch}: {inputs:?}"
        );
        let options: Options = serde_json::from_value(json!({
            "argumentValues": ["0x10000000"],
            "memory": [{"address":"0x10000000", "size":14}],
            "returns":{"eq":1}, "pathLimit":128
        }))
        .unwrap();
        let mut state = State::new(&binary, "scan_relations", &options).unwrap();
        let input = state.read_memory(&binary, 0x10000000, 14).unwrap();
        for byte in &input[..13] {
            state
                .constrain(Cond::Cs, byte, &Term::constant(48), 64)
                .unwrap();
            state
                .constrain(Cond::Ls, byte, &Term::constant(57), 64)
                .unwrap();
        }
        state
            .constrain(Cond::Eq, &input[13], &Term::constant(0), 64)
            .unwrap();
        let report = state.explore(&binary, &options).unwrap();
        assert!(report.found, "{arch}: {report:?}");
        let inputs = report.inputs.unwrap();
        let mut text = String::new();
        for index in 0..13 {
            let byte = inputs.memory[&format!("0x{:x}", 0x10000000 + index)];
            text.push(char::from(byte));
        }
        assert_eq!(text, "0123456780123");
        assert!(
            native("native-libc", &["scan_relations", &text], b"")
                .status
                .success()
        );
        let replay = serde_json::from_value(json!({
            "arguments":["0x10000000"],
            "memory":[{"address":"0x10000000", "bytes":text.bytes().chain([0]).collect::<Vec<_>>()}]
        }))
        .unwrap();
        let report = emulation::run(&binary, "scan_relations", &replay, None).unwrap();
        assert_eq!(report.return_value, "0x1", "{report:?}");
        let stream: vlk::emulation::Options = serde_json::from_value(json!({
            "stdin":{"text":"0 1 2 3 4 5 6 7 8 0 1 2 3"}
        }))
        .unwrap();
        let report = emulation::run(&binary, "scan_many", &stream, None).unwrap();
        assert_eq!(report.return_value, "0x1", "{arch}: {report:?}");
    }
    assert!(
        native("native-libc", &["scan_many"], b"0 1 2 3 4 5 6 7 8 0 1 2 3")
            .status
            .success()
    );
}

#[test]
fn ten_digit_scan_preserves_signed_int_limits() {
    if !solver_available() {
        return;
    }
    for arch in ["i386", "x86_64", "aarch64"] {
        let binary = binary(arch, 2);
        let options: Options = serde_json::from_value(json!({
            "stdin": 11, "returns": {"eq": 1}, "pathLimit": 256
        }))
        .unwrap();
        let report = symbolic::solve(&binary, "scan_signed_min", &options, None)
            .expect("signed int scan succeeds");
        assert!(report.found, "{arch}: {report:?}");
        let inputs = report.inputs.expect("successful scan returns input");
        assert_eq!(&inputs.stdin, b"-2147483648");
        let replay = serde_json::from_value(json!({
            "stdin":{"hex": common::hex(&inputs.stdin)}
        }))
        .expect("scan replay options");
        let report = emulation::run(&binary, "scan_signed_min", &replay, None)
            .expect("concrete scan replay");
        assert_eq!(report.return_value, "0x1", "{arch}: {report:?}");
        assert!(
            native("native-libc", &["scan_signed_min"], &inputs.stdin)
                .status
                .success()
        );
    }
}

#[test]
fn scanf_integer_does_not_stop_before_a_digit() {
    if !solver_available() {
        return;
    }
    let binary = binary("x86_64", 0);
    let options: Options = serde_json::from_value(json!({
        "stdin": 12, "returns": {"eq": 1}, "pathLimit": 128
    }))
    .expect("symbolic scanf options");
    let report = symbolic::solve(&binary, "scan_digit_after_no_eof", &options, None)
        .expect("scanf search succeeds");
    assert!(!report.found, "{report:?}");
}

#[test]
fn stack_switch_and_branch_proofs() {
    if !solver_available() {
        return;
    }
    for arch in ["x86_64", "aarch64"] {
        for opt in [0, 2] {
            let binary = binary(arch, opt);
            for (name, options) in [
                (
                    "stack_check",
                    json!({"arguments":[9], "argumentValues":[1,2,3,4,5,6,7,8,9,0], "returns":{"eq":1}}),
                ),
                (
                    "switch_check",
                    json!({"arguments":[0],"returns":{"eq":1},"addressLimit":16}),
                ),
            ] {
                let options = serde_json::from_value(options).expect("search options");
                let report =
                    symbolic::solve(&binary, name, &options, None).expect("scalar return search");
                assert!(report.found, "{arch} O{opt} {name}: {report:?}");
                let inputs = report.inputs.expect("scalar inputs");
                let count = inputs.arguments.keys().max().copied().unwrap_or(0) + 1;
                let values: Vec<String> = (0..count)
                    .map(|index| {
                        inputs
                            .arguments
                            .get(&index)
                            .cloned()
                            .unwrap_or_else(|| "0x0".into())
                    })
                    .collect();
                let options =
                    serde_json::from_value(json!({"arguments":values})).expect("scalar replay");
                let concrete =
                    emulation::run(&binary, name, &options, None).expect("scalar concrete replay");
                assert_eq!(concrete.return_value, "0x1", "{concrete:?}");
            }
            for name in [
                "even_predicate",
                "square_predicate",
                "normal_predicate",
                "repeated_branch",
            ] {
                let options: Options =
                    serde_json::from_value(json!({"arguments":[0,1]})).expect("branch options");
                let report = symbolic::branch_feasibility(&binary, name, &options, None)
                    .expect("branch proof");
                assert!(report.complete, "{arch} O{opt} {name}: {report:?}");
                assert!(report.branches.iter().all(|b| b.status == "unsat"));
                if opt == 0 && matches!(name, "even_predicate" | "square_predicate") {
                    assert!(!report.branches.is_empty(), "{arch} {name}");
                }
                if matches!(name, "normal_predicate" | "repeated_branch") {
                    assert!(report.branches.is_empty(), "{report:?}");
                }
            }
        }
    }
}

#[test]
#[cfg_attr(
    not(target_os = "linux"),
    ignore = "compares ASCII C locale and strtol behavior with Linux libc"
)]
fn integer_and_case_models_match_native_edges() {
    if !solver_available() {
        return;
    }
    let cases = [
        "",
        "0",
        "+",
        "-",
        "  -42rest",
        "+42",
        "0x",
        "0x2a",
        "0XFF!",
        "-8000000000000000",
        "9223372036854775807",
        "9223372036854775808",
        "-9223372036854775809",
        "18446744073709551615",
        "9999999999999999999999999999999999999999",
    ];
    for arch in ["x86_64", "aarch64"] {
        let binary = binary(arch, 2);
        for base in [10, 16] {
            for text in cases {
                for name in ["integer_value", "integer_end"] {
                    let reference = native("native-libc", &[name, text, &base.to_string()], b"");
                    assert!(reference.status.success());
                    let expected =
                        String::from_utf8(reference.stdout).expect("native ASCII result");
                    let options: Options = serde_json::from_value(
                        json!({"argumentValues":["0x10000000",base],"returns":{"eq":expected}}),
                    )
                    .expect("integer options");
                    let mut state = State::new(&binary, name, &options).expect("integer state");
                    let bytes: Vec<Term> = text
                        .bytes()
                        .chain([0])
                        .map(|byte| Term::constant(u64::from(byte)))
                        .collect();
                    state
                        .write_memory(&binary, 0x10000000, &bytes)
                        .expect("conversion input");
                    let report = state.explore(&binary, &options).expect("integer solve");
                    assert!(report.found, "{arch} {name} {base} {text:?}: {report:?}");
                    let setup = serde_json::from_value(json!({"arguments":["0x10000000",base],"memory":[{"address":"0x10000000","bytes":text.bytes().chain([0]).collect::<Vec<_>>()}]})).expect("integer replay options");
                    let concrete =
                        emulation::run(&binary, name, &setup, None).expect("integer replay");
                    assert_eq!(
                        concrete.return_value, expected,
                        "{arch} {name} {base} {text:?}"
                    );
                }
            }
        }
        for c in [0, 1, 32, 64, 65, 90, 91, 96, 97, 122, 123, 127, 128, 255] {
            let reference = native("native-libc", &["case_value", &c.to_string(), "0"], b"");
            let expected = String::from_utf8(reference.stdout).expect("case result");
            let options: Options =
                serde_json::from_value(json!({"argumentValues":[c],"returns":{"eq":expected}}))
                    .expect("case options");
            let report =
                symbolic::solve(&binary, "case_value", &options, None).expect("case solve");
            assert!(report.found, "{arch} {c}: {report:?}");
            let setup =
                serde_json::from_value(json!({"arguments":[c]})).expect("case replay options");
            let concrete =
                emulation::run(&binary, "case_value", &setup, None).expect("case replay");
            assert_eq!(concrete.return_value, expected);
        }
    }
}

#[test]
fn a_loop_without_unknown_values_is_one_path() {
    if !solver_available() {
        return;
    }
    for arch in ["i386", "x86_64", "aarch64"] {
        for opt in [0, 2] {
            let binary = binary(arch, opt);
            let options: Options = serde_json::from_value(
                json!({"argumentValues":[2000],"returns":{"eq":3000},"stepLimit":1000000}),
            )
            .expect("loop options");
            let report =
                symbolic::solve(&binary, "counted_loop", &options, None).expect("loop search");
            assert!(report.found, "{arch} O{opt}: {report:?}");
            assert_eq!(report.paths, 1, "{arch} O{opt}");
        }
    }
}

#[test]
fn a_conditional_move_does_not_split_the_path() {
    if !solver_available() {
        return;
    }
    for arch in ["i386", "x86_64", "aarch64"] {
        let binary = binary(arch, 2);
        let mask = 0b1010_0110_0101u32;
        let mut expected = 1u32;
        for bit in 0..12 {
            expected = if mask >> bit & 1 == 1 {
                expected.wrapping_mul(7).wrapping_add(1)
            } else {
                expected + 3
            };
        }
        let options: Options =
            serde_json::from_value(json!({"arguments":[0],"returns":{"eq":expected}}))
                .expect("selection options");
        let report =
            symbolic::solve(&binary, "selected", &options, None).expect("selection search");
        assert!(report.found, "{arch}: {report:?}");
        assert_eq!(report.paths, 1, "{arch}");
        let inputs = report.inputs.expect("selection inputs");
        let setup = serde_json::from_value(json!({"arguments":[inputs.arguments[&0]]}))
            .expect("replay options");
        let concrete = emulation::run(&binary, "selected", &setup, None).expect("replay");
        assert_eq!(
            vlk::addr::parse(&concrete.return_value),
            Some(u64::from(expected)),
            "{arch}"
        );
    }
}

#[test]
fn incomplete_branch_search_does_not_claim_unsat() {
    if !solver_available() {
        return;
    }
    let binary = binary("x86_64", 0);
    let options: Options =
        serde_json::from_value(json!({"arguments":[0],"pathLimit":1})).expect("bounded options");
    // Its only branch goes one way, so one path is the whole search.
    let report = symbolic::branch_feasibility(&binary, "even_predicate", &options, None)
        .expect("whole proof");
    assert!(report.complete, "{report:?}");
    let report = symbolic::branch_feasibility(&binary, "even_then_equal", &options, None)
        .expect("bounded proof");
    assert!(!report.complete, "{report:?}");
    assert!(!report.branches.is_empty());
    assert!(report.branches.iter().all(|b| {
        b.status == "unknown"
            && b.reason
                .as_deref()
                .is_some_and(|s| s.contains("path budget"))
    }));
    for condition in [
        json!({"eq":1}),
        json!({"ne":0}),
        json!({"lt":2}),
        json!({"gt":0}),
    ] {
        let options: Options = serde_json::from_value(json!({"arguments":[0],"returns":condition}))
            .expect("return condition");
        let report =
            symbolic::solve(&binary, "normal_predicate", &options, None).expect("comparison solve");
        assert!(report.found, "{report:?}");
        let inputs = report.inputs.expect("comparison inputs");
        let setup = serde_json::from_value(json!({"arguments":[inputs.arguments[&0]]}))
            .expect("comparison replay options");
        let concrete =
            emulation::run(&binary, "normal_predicate", &setup, None).expect("comparison replay");
        let value = u64::from_str_radix(concrete.return_value.trim_start_matches("0x"), 16)
            .expect("returned integer");
        assert!(match condition
            .as_object()
            .expect("condition")
            .keys()
            .next()
            .expect("operator")
            .as_str()
        {
            "eq" => value == 1,
            "ne" => value != 0,
            "lt" => (value as i64) < 2,
            "gt" => (value as i64) > 0,
            _ => false,
        });
    }
}

#[test]
fn signed_return_constants_accept_numbers_and_strings() {
    if !solver_available() {
        return;
    }
    for arch in ["x86_64", "aarch64"] {
        let binary = binary(arch, 2);
        for condition in [
            json!({"eq":-1}),
            json!({"ne":"-1"}),
            json!({"lt":-1}),
            json!({"gt":"-2"}),
        ] {
            let options: Options =
                serde_json::from_value(json!({"arguments":[0],"returns":condition}))
                    .expect("signed condition");
            let report =
                symbolic::solve(&binary, "signed_identity", &options, None).expect("signed solve");
            assert!(report.found, "{report:?}");
            let inputs = report.inputs.expect("signed inputs");
            let setup = serde_json::from_value(json!({"arguments":[inputs.arguments[&0]]}))
                .expect("signed replay options");
            let concrete =
                emulation::run(&binary, "signed_identity", &setup, None).expect("signed replay");
            let value = u64::from_str_radix(concrete.return_value.trim_start_matches("0x"), 16)
                .expect("return bits") as i64;
            let op = condition
                .as_object()
                .expect("condition")
                .keys()
                .next()
                .expect("operator");
            assert!(match op.as_str() {
                "eq" => value == -1,
                "ne" => value != -1,
                "lt" => value < -1,
                "gt" => value > -2,
                _ => false,
            });
        }
    }
    let output = common::command_line()
        .args([
            "--solve",
            "signed_identity",
            "--returns",
            "lt:-1",
            "--symbolic-options",
            "{\"arguments\":[0]}",
            "--json",
        ])
        .arg(fixtures().join("x86_64-O2.elf"))
        .output()
        .expect("signed CLI");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let report: serde_json::Value =
        serde_json::from_slice(&output.stdout).expect("signed CLI report");
    let setup = serde_json::from_value(json!({"arguments":[report["inputs"]["arguments"]["0"]]}))
        .expect("signed CLI replay");
    let concrete = emulation::run(&binary("x86_64", 2), "signed_identity", &setup, None)
        .expect("signed CLI concrete replay");
    let value = u64::from_str_radix(concrete.return_value.trim_start_matches("0x"), 16)
        .expect("signed CLI return") as i64;
    assert!(value < -1);
}

#[test]
fn solve_rejects_address_goals_in_options() {
    if solver_available() {
        let binary = binary("x86_64", 0);
        let options: Options =
            serde_json::from_value(json!({"find":[1],"returns":{"eq":1}})).expect("mixed goals");
        let state = State::new(&binary, "normal_predicate", &options).expect("mixed goal state");
        let error = state
            .explore(&binary, &options)
            .expect_err("mixed goals must be rejected");
        assert!(error.to_string().contains("mutually exclusive"));
    }

    let path = fixtures().join("x86_64-O0.elf");
    let output = common::command_line()
        .args([
            "--solve",
            "normal_predicate",
            "--returns",
            "eq:1",
            "--symbolic-options",
            "{\"find\":[1]}",
        ])
        .arg(path)
        .output()
        .expect("invalid goal CLI");
    assert!(!output.status.success());
    assert!(
        String::from_utf8_lossy(&output.stderr)
            .contains("solve requires returns and no find addresses"),
        "{output:?}"
    );
}

#[test]
fn unreachable_conditional_instructions_are_reported() {
    if !solver_available() {
        return;
    }
    for arch in ["x86_64", "aarch64"] {
        let binary = binary(arch, 0);
        let options =
            serde_json::from_value(json!({"arguments":[0]})).expect("unreachable options");
        let report = symbolic::branch_feasibility(&binary, "unreachable_branches", &options, None)
            .expect("unreachable proof");
        assert!(report.complete, "{report:?}");
        assert!(report.branches.iter().all(|b| b.status == "unsat"));
        let unreachable: Vec<_> = report
            .branches
            .iter()
            .filter(|b| {
                b.reason
                    .as_deref()
                    .is_some_and(|s| s.contains("instruction is unreachable"))
            })
            .collect();
        assert_eq!(unreachable.len(), 2, "{arch}: {report:?}");
        assert_eq!(unreachable[0].address, unreachable[1].address);
        assert_ne!(unreachable[0].taken, unreachable[1].taken);
    }
}

#[test]
fn tail_calls_preserve_returns_and_require_exact_library_evidence() {
    use vlk::service::SignatureOptions;
    use vlk::sigs::{self, Database};

    if !solver_available() {
        return;
    }
    for arch in ["x86_64", "aarch64"] {
        let path = fixtures().join(format!("{arch}-O0.elf"));
        let mut database =
            sigs::build(&path.as_path().into(), None).expect("build instruction signatures");
        database
            .entries
            .retain(|entry| entry.name == "local_length");
        assert_eq!(database.entries.len(), 1);
        database.entries[0].name = "_strlen".into();
        for ambiguous in [false, true] {
            let mut entries = database.entries.clone();
            if ambiguous {
                let mut alias = entries[0].clone();
                alias.name = "other_length".into();
                entries.push(alias);
            }
            let database_path = fixtures().join(format!(
                "{arch}-{ambiguous}-budget-unsupported-address enumeration bound.json"
            ));
            std::fs::write(
                &database_path,
                serde_json::to_vec(&Database::new(entries)).expect("serialize signatures"),
            )
            .expect("write signatures");
            let signatures = SignatureOptions {
                defaults: false,
                files: vec![database_path],
            };
            let mut binary = Binary::open_with(
                &path,
                &vlk::service::OpenOptions {
                    signatures,
                    ..vlk::service::OpenOptions::default()
                },
            )
            .expect("open with signatures");
            let target = binary
                .find_address("local_length")
                .expect("local length entry");
            let stop_options: Options =
                serde_json::from_value(json!({"find":[target], "argumentValues":["0x10000000"]}))
                    .expect("static entry stop options");
            for name in ["tail_length", "nested_tail"] {
                let report = symbolic::explore(&binary, name, &stop_options, None)
                    .expect("stop at static entry");
                assert!(report.found, "{arch} {name}: {report:?}");
                assert_eq!(report.path.last(), Some(&format!("0x{target:x}")));
                assert!(
                    report
                        .diagnostics
                        .iter()
                        .all(|message| !message.contains("exact signature"))
                );
            }
            for (name, expected) in [("tail_length", 3), ("tail_import", 3), ("nested_tail", 10)] {
                let options: Options = serde_json::from_value(json!({
                    "argumentValues":["0x10000000"],
                    "memory":[{"address":"0x10000000","size":4}],
                    "returns":{"eq":expected}
                }))
                .expect("tail options");
                let report =
                    symbolic::solve(&binary, name, &options, None).expect("solve tail call");
                assert!(report.found, "{arch} {ambiguous} {name}: {report:?}");
                let modeled = report
                    .diagnostics
                    .iter()
                    .any(|message| message.contains("exact signature"));
                assert_eq!(modeled, !ambiguous && name != "tail_import", "{report:?}");
                assert!(
                    report
                        .diagnostics
                        .iter()
                        .filter(|message| message.starts_with("libc model at "))
                        .count()
                        <= 1,
                    "{report:?}"
                );
                let inputs = report.inputs.expect("tail inputs");
                let bytes: Vec<_> = inputs.memory.values().copied().collect();
                assert!(bytes[..3].iter().all(|byte| *byte != 0));
                assert_eq!(bytes[3], 0);
                // The program is assembled for Linux alone.
                if cfg!(target_os = "linux") {
                    assert!(native("native-calls", &[], &bytes).status.success());
                }
            }
            if !ambiguous {
                let options: Options = serde_json::from_value(json!({
                    "argumentValues":["0x10000000"],
                    "memory":[{"address":"0x10000000","size":4}],
                    "returns":{"eq":"0xffffffffffffffff"}
                }))
                .expect("impossible return options");
                let report = symbolic::solve(&binary, "tail_length", &options, None)
                    .expect("search with identified model");
                assert!(!report.found, "{arch}: {report:?}");
                assert_eq!(report.reason, "paths exhausted", "{arch}: {report:?}");
                assert!(report.diagnostics.iter().any(|message| {
                    message.starts_with("libc model at ") && message.contains("budget-unsupported")
                }));

                let options: Options = serde_json::from_value(json!({
                    "argumentValues":["0x10000000"],
                    "memory":[{"address":"0x10000000","size":4}],
                    "returns":{"eq":3}
                }))
                .expect("return options");
                let state = State::new(&binary, "tail_length", &options).expect("symbolic state");
                let mut priming = state.clone();
                assert!(matches!(
                    priming.step(&binary, &[]).expect("prime identification"),
                    Step::Branch(_)
                ));
                let disabled = Binary::open_with(
                    &path,
                    &vlk::service::OpenOptions {
                        signatures: SignatureOptions {
                            defaults: false,
                            files: Vec::new(),
                        },
                        ..vlk::service::OpenOptions::default()
                    },
                )
                .expect("open without signatures");
                let report = state
                    .clone()
                    .explore(&disabled, &options)
                    .expect("search without signatures");
                assert!(report.found, "{arch}: {report:?}");
                assert!(
                    report
                        .diagnostics
                        .iter()
                        .all(|message| !message.starts_with("libc model at ")),
                    "{arch}: {report:?}"
                );

                let mut alias = database.entries[0].clone();
                alias.name = "other_length".into();
                binary
                    .identify(&Database::new(vec![alias]), None)
                    .expect("add ambiguous signature");
                assert_eq!(
                    binary.image().functions[&target]
                        .library
                        .as_ref()
                        .expect("library evidence")
                        .certainty,
                    vlk::loader::library::Certainty::Ambiguous
                );
                let report = state
                    .explore(&binary, &options)
                    .expect("search with ambiguous signatures");
                assert!(report.found, "{arch}: {report:?}");
                assert!(
                    report
                        .diagnostics
                        .iter()
                        .all(|message| !message.starts_with("libc model at ")),
                    "{arch}: {report:?}"
                );
            }
        }
    }
}

#[test]
fn text_reports_show_bytes_and_bounded_path_summaries() {
    if !solver_available() {
        return;
    }
    let path = fixtures().join("x86_64-O0.elf");
    for (operation, name, options) in [
        (
            "--solve",
            "tail_length",
            json!({"argumentValues":["0x10000000"], "memory":[{"address":"0x10000000","size":4}], "returns":{"eq":3}}),
        ),
        (
            "--explore",
            "getchar_password",
            json!({"stdin":4,"find":[binary("x86_64",0).find("success").expect("success").addr]}),
        ),
        (
            "--explore",
            "arguments",
            json!({"argv":[1,3],"find":[binary("x86_64",0).find("success").expect("success").addr]}),
        ),
    ] {
        let mut command = common::command_line();
        if operation == "--solve" {
            command.args(["--returns", "eq:3"]);
        } else {
            command.args([
                "--find",
                &format!("0x{:x}", options["find"][0].as_u64().expect("find address")),
            ]);
        }
        let output = command
            .args([operation, name, "--symbolic-options", &options.to_string()])
            .arg(&path)
            .output()
            .expect("text report");
        assert!(output.status.success(), "{:?}", output);
        let text = String::from_utf8(output.stdout).expect("UTF-8 text report");
        let expected = match name {
            "tail_length" => "memory[0x10000000]:",
            "arguments" => "argv[1]: \"yes\" (hex: 79 65 73)",
            _ => "stdin: \"test\" (hex: 74 65 73 74)",
        };
        assert!(text.contains(expected), "{text}");
        if name == "tail_length" {
            assert!(text.contains("\\x00\" (hex:"), "{text}");
        }
        let path_line = text
            .lines()
            .find(|line| line.starts_with("Path:"))
            .expect("path summary");
        assert!(path_line.contains(" addresses (0x"), "{path_line}");
        assert_eq!(path_line.matches(" -> ").count(), 1);
    }
}

#[test]
fn symbolic_narrow_pack_and_leading_zeros_match_scalar_values() {
    use vlk::ir::{Expr, Operation};

    if !solver_available() {
        return;
    }
    let values = [0, 1, u64::MAX, 0x8000_7fff_0080_007f, 0xffff_0100_00ff_0000];
    for arch in ["x86_64", "aarch64"] {
        let binary = binary(arch, 0);
        let mut state =
            State::new(&binary, "password", &Options::default()).expect("expression state");
        let a = state.symbolic().expect("first input");
        let b = state.symbolic().expect("second input");
        state.write_register(0, a.clone()).expect("first register");
        state.write_register(1, b.clone()).expect("second register");
        for bits in [16u8, 32, 64] {
            for (index, &first) in values.iter().enumerate() {
                let second = values[(index + 2) % values.len()];
                let mut sample = state.clone();
                sample
                    .constrain(Cond::Eq, &a, &Term::constant(first), 64)
                    .expect("first value");
                sample
                    .constrain(Cond::Eq, &b, &Term::constant(second), 64)
                    .expect("second value");
                for op in [
                    Operation::Narrow(bits),
                    Operation::Pack {
                        from: bits,
                        unsigned: false,
                    },
                    Operation::Pack {
                        from: bits,
                        unsigned: true,
                    },
                    Operation::CountLeadingZeros(bits),
                ] {
                    let mut args = vec![Expr::reg(0, 64), Expr::reg(1, 64)];
                    args.truncate(op.arity().expect("a fixed count"));
                    let expression = Expr::Apply {
                        op,
                        args: args.into(),
                    };
                    let term = sample
                        .expression(&binary, &expression)
                        .expect("symbolic operation");
                    let mut expected = 0;
                    if matches!(op, Operation::CountLeadingZeros(_)) {
                        let value = first & (u64::MAX >> (64 - bits));
                        expected = u64::from(value.leading_zeros() - (64 - u32::from(bits)));
                    } else {
                        for lane in 0..128 / u32::from(bits) {
                            let half = if lane < 64 / u32::from(bits) {
                                first
                            } else {
                                second
                            };
                            let shift = (lane % (64 / u32::from(bits))) * u32::from(bits);
                            let value = ((half >> shift) << (64 - bits)) as i64 >> (64 - bits);
                            let narrow = bits / 2;
                            let value = match op {
                                Operation::Pack { unsigned: true, .. } => {
                                    value.clamp(0, (1i64 << narrow) - 1)
                                }
                                Operation::Pack {
                                    unsigned: false, ..
                                } => {
                                    value.clamp(-(1i64 << (narrow - 1)), (1i64 << (narrow - 1)) - 1)
                                }
                                _ => value,
                            };
                            expected |= (value as u64 & ((1u64 << narrow) - 1))
                                << (lane * u32::from(narrow));
                        }
                    }
                    let mut mismatch = sample.clone();
                    mismatch
                        .constrain(Cond::Ne, &term, &Term::constant(expected), 64)
                        .expect("operation comparison");
                    assert!(
                        !mismatch.satisfiable().expect("operation equality"),
                        "{arch} {op:?} {first:x} {second:x}"
                    );
                }
            }
        }
    }
}

#[test]
fn symbolic_lanes_match_concrete_values() {
    use vlk::ir::LaneOp::*;
    use vlk::ir::{Expr, Operation, semantics};

    if !solver_available() {
        return;
    }
    let binary = binary("x86_64", 0);
    let mut state = State::new(&binary, "password", &Options::default()).unwrap();
    let a = state.symbolic().unwrap();
    let b = state.symbolic().unwrap();
    state.write_register(0, a.clone()).unwrap();
    state.write_register(1, b.clone()).unwrap();
    let mut operations = Vec::new();
    for bits in [8, 16, 32, 64] {
        operations.push(Operation::LaneMask(bits));
        for op in [
            Add,
            Sub,
            Mul,
            Equal,
            GreaterSigned,
            GreaterUnsigned,
            GreaterEqualSigned,
            GreaterEqualUnsigned,
            MinSigned,
            MinUnsigned,
            MaxSigned,
            MaxUnsigned,
            ShiftLeft,
            ShiftRight,
            ShiftRightSigned,
            ShiftVariableUnsigned,
            ShiftVariableSigned,
            AddSaturatingSigned,
            AddSaturatingUnsigned,
            SubSaturatingSigned,
            SubSaturatingUnsigned,
            Average,
            MulHighSigned,
            MulHighUnsigned,
            PopCount,
            CountLeadingZeros,
        ] {
            operations.push(Operation::Lanes(op, bits));
        }
    }
    for bits in [8, 16, 32] {
        operations.push(Operation::SignBits(bits));
        for signed in [false, true] {
            operations.push(Operation::SumLanesLong { bits, signed });
        }
    }
    for (first, second) in [
        (0x8000_7fff_0080_ff7f, 0x7fff_8000_0080_017f),
        (0x0123_4567_89ab_cdef, 5),
        (u64::MAX, 0xfff8_0001_00ff_80f9),
    ] {
        let mut sample = state.clone();
        for (term, value) in [(&a, first), (&b, second)] {
            sample
                .constrain(Cond::Eq, term, &Term::constant(value), 64)
                .unwrap();
        }
        for &op in &operations {
            let count = op.arity().expect("a fixed count");
            let mut args = vec![Expr::reg(0, 64), Expr::reg(1, 64)];
            args.truncate(count);
            let term = sample
                .expression(
                    &binary,
                    &Expr::Apply {
                        op,
                        args: args.into(),
                    },
                )
                .unwrap();
            assert_eq!(
                sample.evaluate(&term, 2).unwrap(),
                [semantics::apply(op, &[first, second][..count])],
                "{op:?} {first:x} {second:x}"
            );
        }
    }
}

#[test]
fn tail_libc_models_read_stack_arguments_at_function_entry_offsets() {
    if !solver_available() {
        return;
    }
    for arch in ["x86_64", "aarch64"] {
        let binary = binary(arch, 0);
        let mut arguments = vec![
            json!("0x10000000"),
            json!(
                binary
                    .image()
                    .data_symbols
                    .iter()
                    .find(|(_, name)| name.as_str() == "scan_format")
                    .map(|(address, _)| *address)
                    .expect("scan format")
            ),
        ];
        for index in 0..7 {
            arguments.push(json!(0x10000020u64 + index));
        }
        let options: Options = serde_json::from_value(json!({
            "argumentValues":arguments,
            "memory":[{"address":"0x10000000","size":7}],
            "returns":{"eq":7}
        }))
        .expect("stack scan options");
        let report = symbolic::solve(&binary, "tail_scan", &options, None).expect("tail scan");
        assert!(report.found, "{arch}: {report:?}");
        let inputs = report.inputs.expect("scan inputs");
        let bytes: Vec<_> = inputs.memory.values().copied().collect();
        assert!(bytes.iter().all(|byte| *byte != 0));
        // The program is assembled for Linux alone.
        if cfg!(target_os = "linux") {
            assert!(native("native-calls", &[], &bytes).status.success());
        }
    }
}

#[test]
fn i386_strtol_limits_and_end_pointers_replay() {
    if !solver_available() {
        return;
    }
    for opt in [0, 2] {
        let binary = binary("i386", opt);
        for (text, base, value, end) in [
            ("", 10, 0u64, 0u64),
            ("+", 10, 0, 0),
            ("  -42rest", 10, 0xffffffd6, 5),
            ("2147483647", 10, 0x7fffffff, 10),
            ("2147483648", 10, 0x7fffffff, 10),
            ("-2147483648", 10, 0x80000000, 11),
            ("-2147483649", 10, 0x80000000, 11),
            ("99999999999999999999", 10, 0x7fffffff, 20),
            ("0x", 16, 0, 1),
            ("0x2arest", 16, 42, 4),
            ("7fffffff", 16, 0x7fffffff, 8),
            ("80000000", 16, 0x7fffffff, 8),
            ("-80000000", 16, 0x80000000, 9),
            ("-80000001", 16, 0x80000000, 9),
        ] {
            for (name, expected) in [("integer_value", value), ("integer_end", end)] {
                let options: Options = serde_json::from_value(json!({
                    "argumentValues":["0x10000000",base], "returns":{"eq":expected}
                }))
                .expect("conversion options");
                let mut state = State::new(&binary, name, &options).expect("conversion state");
                let bytes: Vec<Term> = text
                    .bytes()
                    .chain([0])
                    .map(|byte| Term::constant(u64::from(byte)))
                    .collect();
                state
                    .write_memory(&binary, 0x10000000, &bytes)
                    .expect("conversion text");
                let report = state.explore(&binary, &options).expect("conversion solve");
                assert!(report.found, "O{opt} {name} {text:?}: {report:?}");
                let setup = serde_json::from_value(json!({"arguments":["0x10000000",base],"memory":[{"address":"0x10000000","bytes":text.bytes().chain([0]).collect::<Vec<_>>()}]})).expect("conversion replay");
                let concrete =
                    emulation::run(&binary, name, &setup, None).expect("conversion replay");
                assert!(concrete.error.is_none(), "{concrete:?}");
                assert_eq!(
                    concrete.return_value,
                    format!("0x{expected:x}"),
                    "O{opt} {name} {text:?}"
                );
            }
        }
    }
}

#[test]
fn symbolic_integer_bases_and_errno_overflow_replay() {
    if !solver_available() {
        return;
    }
    let binary = binary("x86_64", 2);
    let address = 0x1000_0000u64;
    let base36: Options = serde_json::from_value(json!({
        "argumentValues":[format!("0x{address:x}"),36],
        "memory":[{"address":format!("0x{address:x}"),"size":4}],
        "returns":{"eq":42}
    }))
    .expect("base-36 options");
    let state = State::new(&binary, "integer_value", &base36).expect("base-36 state");
    let report = state.explore(&binary, &base36).expect("base-36 search");
    assert!(report.found, "base 36: {report:?}");
    let inputs = report.inputs.expect("base-36 input");
    let mut bytes = Vec::new();
    for offset in 0..4u64 {
        let at = vlk::addr::format(address + offset);
        bytes.push(inputs.memory[&at]);
    }
    bytes.push(0);
    let text = String::from_utf8_lossy(
        &bytes[..bytes
            .iter()
            .position(|byte| *byte == 0)
            .unwrap_or(bytes.len())],
    );
    let reference = native("native-libc", &["integer_value", text.as_ref(), "36"], b"");
    assert!(reference.status.success(), "{reference:?}");
    assert_eq!(String::from_utf8_lossy(&reference.stdout), "0x2a");
    let concrete: emulation::Options = serde_json::from_value(json!({
        "arguments":[format!("0x{address:x}"),36],
        "memory":[{"address":format!("0x{address:x}"),"bytes":bytes}]
    }))
    .expect("base-36 replay options");
    let replay = emulation::run(&binary, "integer_value", &concrete, None).expect("base-36 replay");
    assert_eq!(replay.return_value, "0x2a");

    let overflow: Options = serde_json::from_value(json!({
        "argumentValues":[format!("0x{address:x}")],
        "memory":[{"address":format!("0x{address:x}"),"size":24}],
        "returns":{"eq":1}
    }))
    .expect("overflow options");
    let state = State::new(&binary, "integer_overflow_errno", &overflow).expect("overflow state");
    let report = state.explore(&binary, &overflow).expect("overflow search");
    assert!(report.found, "symbolic overflow: {report:?}");
    let inputs = report.inputs.expect("overflow input");
    let mut bytes = Vec::new();
    for offset in 0..24u64 {
        bytes.push(inputs.memory[&vlk::addr::format(address + offset)]);
    }
    let terminator = bytes
        .iter()
        .position(|byte| *byte == 0)
        .unwrap_or(bytes.len());
    let text = String::from_utf8_lossy(&bytes[..terminator]);
    let reference = native(
        "native-libc",
        &["integer_overflow_errno", text.as_ref()],
        b"",
    );
    assert!(reference.status.success(), "{reference:?}");
    assert_eq!(String::from_utf8_lossy(&reference.stdout), "0x1");
    bytes.push(0);
    let replay_options: emulation::Options = serde_json::from_value(json!({
        "arguments":[format!("0x{address:x}")],
        "memory":[{"address":format!("0x{address:x}"),"bytes":bytes}]
    }))
    .expect("overflow replay options");
    let replay = emulation::run(&binary, "integer_overflow_errno", &replay_options, None)
        .expect("overflow replay");
    assert_eq!(replay.return_value, "0x1");
}

#[test]
fn symbolic_string_searches_and_duplicate_reallocation_replay() {
    if !solver_available() {
        return;
    }
    let binary = binary("x86_64", 2);
    let address = 0x1000_0000u64;
    for name in ["symbolic_string_search", "symbolic_duplicate"] {
        let options: Options = serde_json::from_value(json!({
            "argumentValues":[format!("0x{address:x}")],
            "memory":[{"address":format!("0x{address:x}"),"size":5}],
            "returns":{"eq":1}
        }))
        .expect("symbolic string options");
        let state = State::new(&binary, name, &options).expect("symbolic string state");
        let report = state
            .explore(&binary, &options)
            .expect("symbolic string search");
        assert!(report.found, "{name}: {report:?}");
        let inputs = report.inputs.expect("symbolic string input");
        let mut bytes = Vec::new();
        for offset in 0..5u64 {
            bytes.push(inputs.memory[&vlk::addr::format(address + offset)]);
        }
        let terminator = bytes
            .iter()
            .position(|byte| *byte == 0)
            .expect("symbolic string has a terminator");
        let text =
            String::from_utf8(bytes[..terminator].to_vec()).expect("symbolic string is UTF-8");
        let reference = native("native-libc", &[name, &text], b"");
        assert!(reference.status.success(), "{reference:?}");
        assert_eq!(
            String::from_utf8_lossy(&reference.stdout),
            "0x1",
            "{name}: {text:?}"
        );
        let replay: emulation::Options = serde_json::from_value(json!({
            "arguments":[format!("0x{address:x}")],
            "memory":[{"address":format!("0x{address:x}"),"bytes":bytes}]
        }))
        .expect("concrete string replay options");
        let concrete =
            emulation::run(&binary, name, &replay, None).expect("concrete string replay");
        assert!(concrete.error.is_none(), "{name}: {concrete:?}");
        assert_eq!(concrete.return_value, "0x1", "{name}: {text:?}");
    }
}

#[test]
fn i386_tail_library_returns_use_eax() {
    if !solver_available() {
        return;
    }
    for opt in [0, 2] {
        let binary = binary("i386", opt);
        let options: Options =
            serde_json::from_value(json!({"returns":{"eq":"0xffffffff"}})).expect("EOF options");
        let report =
            symbolic::solve(&binary, "tail_getchar", &options, None).expect("tail input model");
        assert!(report.found, "O{opt}: {report:?}");
        let replay = emulation::run(
            &binary,
            "tail_getchar",
            &emulation::Options::default(),
            None,
        )
        .expect("tail EOF replay");
        assert_eq!(replay.return_value, "0xffffffff");
        let reference = native("native-libc", &["tail_getchar"], b"");
        assert!(reference.status.success(), "O{opt}: {reference:?}");
    }
}

#[test]
fn import_diagnostics_preserve_all_paths_avoided() {
    if !solver_available() {
        return;
    }
    for arch in ["i386", "x86_64", "aarch64"] {
        let binary = binary(arch, 0);
        let options: Options = serde_json::from_value(json!({
            "stdin":4,
            "find":[binary.find("password").expect("unreached target").addr],
            "avoid":[binary.find("success").expect("success").addr, binary.find("failure").expect("failure").addr]
        })).expect("avoided paths options");
        let report =
            symbolic::explore(&binary, "getchar_password", &options, None).expect("avoid search");
        assert!(!report.found, "{arch}: {report:?}");
        assert_eq!(report.reason, "all paths avoided", "{arch}: {report:?}");
        assert!(
            report
                .diagnostics
                .iter()
                .any(|message| message.contains("import symbol")),
            "{arch}: {report:?}"
        );
    }
}

#[test]
fn a_search_ends_at_its_deadline() {
    if !solver_available() {
        return;
    }
    let binary = binary("x86_64", 0);
    let mut search = options(&binary, "recurse");
    let past = Some(Instant::now());
    let error = symbolic::explore(&binary, "recurse", &search, past).expect_err("no time is left");
    assert!(matches!(error, vlk::error::Error::TimedOut), "{error}");
    search.find.clear();
    search.avoid.clear();
    let error = symbolic::branch_feasibility(&binary, "recurse", &search, past)
        .expect_err("no time is left");
    assert!(matches!(error, vlk::error::Error::TimedOut), "{error}");
}
