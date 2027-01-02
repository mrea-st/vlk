use crate::common;

use serde_json::{Value, json};
use std::path::PathBuf;
use std::process::Command;
use vlk::project::{self, Annotation, Project, Storage, Target};
use vlk::service::Binary;

struct Fixture {
    directory: common::Scratch,
    binary: PathBuf,
}
impl Fixture {
    fn new() -> Self {
        Self::of("arm64.o")
    }
    fn of(name: &str) -> Self {
        let directory = common::scratch("project");
        let binary = directory.join("app.o");
        std::fs::copy(common::fixtures_dir().join(name), &binary)
            .expect("test binary can be copied");
        Self { directory, binary }
    }
    fn native() -> Self {
        Self::of_source(
            &["-g"],
            r#"
#include <stdint.h>
struct pair { int32_t first; int32_t second; };
__attribute__((noinline)) int32_t add_pair(struct pair *p) { return p->first + p->second; }
int32_t relay_pair(struct pair *p) { return add_pair(p); }
__attribute__((noinline)) int32_t triple(int32_t x) { return x * 3; }
int32_t invoke(int32_t x) { return triple(x) + 5; }
int32_t accumulate(int32_t *values, int32_t count) { int32_t sum = 0, combined = 0; for (int32_t i=0;i<count;i++) { sum += values[i]; combined ^= sum; } return sum + combined; }
__attribute__((noinline)) int32_t ninth(int32_t a, int32_t b, int32_t c, int32_t d, int32_t e, int32_t f, int32_t g, int32_t h, int32_t i) { return a+b+c+d+e+f+g+h+i; }
int32_t invoke_ninth(int32_t x) { return ninth(x,x+1,x+2,x+3,x+4,x+5,x+6,x+7,x+8); }
int32_t total;
int32_t global_add(int32_t x) { return total + x; }
__attribute__((noinline)) void touch(int32_t *p) { *p += 7; }
__attribute__((nodebug)) int32_t stack_work(int32_t x) { int32_t slots[4]; slots[0]=x; slots[1]=x+1; touch(slots); return slots[0] + slots[1]; }
"#,
        )
    }
    fn of_source(options: &[&str], text: &str) -> Self {
        let fixture = Self::new();
        let source = fixture.directory.join("input.c");
        std::fs::write(&source, text).expect("test source can be written");
        let result = common::compiler::run(
            Command::new("clang")
                .args([
                    "-O1",
                    "-fPIC",
                    if cfg!(target_os = "macos") {
                        "-dynamiclib"
                    } else {
                        "-shared"
                    },
                ])
                .args(options)
                // These tests annotate definitions and their direct data accesses.
                .args(if cfg!(target_os = "linux") {
                    &["-Wl,-Bsymbolic"][..]
                } else {
                    &[]
                })
                .arg(&source)
                .arg("-o")
                .arg(&fixture.binary),
            None,
        );
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        fixture
    }
    fn set(&self, value: Value) {
        let annotation: Annotation =
            serde_json::from_value(value).expect("test annotation is valid JSON");
        project::update(&self.binary, |project| {
            project.set(annotation);
            Ok(())
        })
        .expect("test annotation can be saved");
    }
    fn cli(&self, args: &[&str]) -> std::process::Output {
        Command::new(env!("CARGO_BIN_EXE_vlk"))
            .arg(match args[0] {
                "set" => "--annotate",
                "get" => "--annotation",
                "list" => "--annotations",
                "remove" => "--unannotate",
                "export" => "--export-project",
                "import" => "--import-project",
                "origins" => "--origins",
                other => other,
            })
            .arg(&self.binary)
            .args(&args[1..])
            .output()
            .expect("annotation command can be launched")
    }
    fn compile_and_run(&self, code: &str) {
        let source = self.directory.join("output.c");
        let executable = self.directory.join("verify");
        std::fs::write(&source, code).expect("rendered source can be written");
        let result = common::compiler::run(
            Command::new("clang")
                .args([
                    "-std=c11",
                    "-Werror=implicit-function-declaration",
                    "-include",
                    "stdint.h",
                ])
                .arg(&source)
                .arg(&self.binary)
                .arg("-o")
                .arg(&executable),
            None,
        );
        assert!(
            result.status.success(),
            "{}\n{code}",
            String::from_utf8_lossy(&result.stderr)
        );
        assert!(
            Command::new(executable)
                .status()
                .expect("compiled verification program can run")
                .success(),
            "{code}"
        );
    }
}
#[test]
fn cli_round_trip_persistence_and_json_errors() {
    let fixture = Fixture::new();
    let annotation = json!({"target":{"kind":"function","address":"0x0"},"name":"sum_values"});
    assert!(
        fixture
            .cli(&["set", &annotation.to_string()])
            .status
            .success()
    );
    let found: Value = serde_json::from_slice(
        &fixture
            .cli(&["get", &annotation["target"].to_string()])
            .stdout,
    )
    .unwrap();
    assert_eq!(found, annotation);
    let exported = fixture.cli(&["export"]);
    let project: Project = serde_json::from_slice(&exported.stdout).unwrap();
    assert_eq!(project.version, 1);
    assert_eq!(project.binary_sha256.len(), 64);
    let imported = fixture.directory.join("import.json");
    std::fs::write(&imported, &exported.stdout).unwrap();
    assert!(
        fixture
            .cli(&["remove", &annotation["target"].to_string()])
            .status
            .success()
    );
    assert!(
        fixture
            .cli(&["import", imported.to_str().unwrap()])
            .status
            .success()
    );
    assert_eq!(project::load(&fixture.binary).unwrap().unwrap(), project);
    let output = Command::new(env!("CARGO_BIN_EXE_vlk"))
        .arg("-D")
        .arg(&fixture.binary)
        .arg("sum_values")
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(String::from_utf8_lossy(&output.stdout).contains("sum_values(uint32_t"));
    let failure = fixture.cli(&["set", "{}"]);
    assert!(!failure.status.success());
    assert_eq!(
        serde_json::from_slice::<Value>(&failure.stderr).unwrap()["code"],
        "project_json"
    );
    assert_eq!(project::load(&fixture.binary).unwrap().unwrap(), project);
}

#[test]
fn different_binary_and_version_are_rejected_without_writes() {
    let fixture = Fixture::new();
    fixture.set(json!({"target":{"kind":"comment","address":0},"text":"reviewed"}));
    let before = std::fs::read(project::path(&fixture.binary)).unwrap();
    let other = Fixture::native();
    std::fs::copy(project::path(&fixture.binary), project::path(&other.binary)).unwrap();
    let error = project::load(&other.binary).unwrap_err();
    assert!(error.to_string().contains("binary_mismatch"));
    assert!(
        Binary::open(&other.binary)
            .err()
            .unwrap()
            .to_string()
            .contains("binary_mismatch")
    );
    let mut imported: Project = serde_json::from_slice(&before).unwrap();
    imported.version = 99;
    assert!(
        project::update(&fixture.binary, |project| {
            *project = imported;
            Ok(())
        })
        .unwrap_err()
        .to_string()
        .contains("project_version")
    );
    assert_eq!(
        std::fs::read(project::path(&fixture.binary)).unwrap(),
        before
    );
}

#[test]
fn concurrent_process_writers_preserve_every_edit() {
    let fixture = Fixture::new();
    let mut children = Vec::new();
    for address in 0..12 {
        children.push(Command::new(env!("CARGO_BIN_EXE_vlk")).arg("--annotate").arg(&fixture.binary)
            .arg(json!({"target":{"kind":"comment","address":address},"text":format!("comment {address}")}).to_string())
            .stdout(std::process::Stdio::null()).spawn().unwrap());
    }
    let reader_path = fixture.binary.clone();
    let reader = std::thread::spawn(move || {
        for _ in 0..200 {
            project::load(&reader_path).unwrap();
            std::thread::yield_now();
        }
    });
    for mut child in children {
        assert!(child.wait().unwrap().success());
    }
    reader.join().unwrap();
    assert_eq!(
        project::load(&fixture.binary)
            .unwrap()
            .unwrap()
            .annotations
            .len(),
        12
    );
    assert_eq!(std::fs::read_dir(&*fixture.directory).unwrap().count(), 2);
}

#[test]
fn names_comments_and_parameters_preserve_computation() {
    let fixture = Fixture::native();
    let mut binary = Binary::open(&fixture.binary).unwrap();
    let address = binary.find("triple").unwrap().addr;
    let ir = &binary.analysis(address, None).unwrap().ir;
    assert_eq!(
        ir.declaration.params[0].ty.integer(),
        Some((32, cfg!(target_os = "linux")))
    );
    let origins = project::origins(ir);
    let parameter = origins
        .into_iter()
        .find(|row| matches!(row.target, Target::Parameter { .. }))
        .unwrap();
    let parameter_type = &parameter.declared.as_ref().unwrap().c_type;
    fixture.set(json!({"target":{"kind":"function","address":address},"name":"multiply_three"}));
    fixture.set(json!({"target":parameter.target,"name":"input"}));
    fixture.set(json!({"target":{"kind":"comment","address":address},"text":"checked */ *??/\n/ return 99; /* \\\nreturn 99; /*"}));
    let instructions = binary.disasm(address, usize::MAX).unwrap();
    let last = instructions.last().unwrap().addr;
    fixture.set(json!({"target":{"kind":"comment","address":last},"text":"returns */ *\\\n/ return 98; /* C:\\"}));
    let code = binary.decompile(address, None).unwrap();
    assert!(code.contains("    /* returns * / * \\\n       / return 98; /* C:\\ */\n    return "));
    assert!(
        code.contains(&format!("multiply_three({parameter_type} input)")),
        "{code}"
    );
    assert!(code.contains("checked * /"));
    fixture.compile_and_run(&format!("{code}\nint32_t triple(int32_t);\nint main(void) {{ for (int32_t i=-100;i<100;i++) if (multiply_three(i)!=triple(i)) return 1; return 0; }}"));
    project::update(&fixture.binary, |project| {
        project.annotations.clear();
        Ok(())
    })
    .unwrap();
    assert!(binary.decompile(address, None).unwrap().contains("triple("));
}

#[test]
fn a_comment_stands_above_the_first_line_read_from_its_instruction() {
    let fixture = Fixture::native();
    let mut binary = Binary::open(&fixture.binary).unwrap();
    let address = binary.find("invoke").unwrap().addr;
    let plain = binary.decompile(address, None).unwrap();
    let mut listing = binary.listing(address, None).unwrap();
    listing.lines[listing.heading].origin = Some(address);
    let origins: Vec<_> = listing.lines.iter().map(|line| line.origin).collect();
    let instructions = binary.disasm(address, usize::MAX).unwrap();
    let mut inside = 0;
    for at in instructions.iter().map(|line| line.addr) {
        let annotation = json!({"target":{"kind":"comment","address":at},"text":"0x10\nlooked at"});
        fixture.set(annotation);
        let code = binary.decompile(address, None).unwrap();
        project::update(&fixture.binary, |project| {
            project.annotations.clear();
            Ok(())
        })
        .unwrap();
        let end = origins.iter().flatten().filter(|end| **end >= at).min();
        let line = end.map(|end| origins.iter().position(|own| own == &Some(*end)).unwrap());
        let (before, after) = code.split_once("looked at */\n").unwrap();
        let (before, opening) = before.rsplit_once("/* ").unwrap();
        let words: String = match line {
            Some(line) => {
                let tokens = listing.lines[line].tokens.iter();
                tokens.map(|token| token.text.as_str()).collect()
            }
            None => plain
                .lines()
                .find(|line| line.contains("invoke("))
                .unwrap()
                .to_owned(),
        };
        assert_eq!(
            after.lines().next().unwrap().trim(),
            words.trim(),
            "{at:#x}\n{code}"
        );
        assert_eq!(
            opening.starts_with(&format!("{at:#x}: ")),
            line.is_none(),
            "{code}"
        );
        assert_eq!(format!("{}{after}", before.trim_end_matches(' ')), plain);
        assert!(
            vlk::render::instruction_addresses(&code).is_empty(),
            "{code}"
        );
        inside += usize::from(line.is_some_and(|line| line > listing.heading));
    }
    assert!(inside > 0);
}

#[test]
fn functions_printed_before_an_annotation_changed_are_printed_anew() {
    let fixture = Fixture::native();
    let mut binary = Binary::open(&fixture.binary).unwrap();
    let functions = ["triple", "invoke", "add_pair", "relay_pair", "global_add"]
        .map(|name| binary.find(name).unwrap().addr);
    let [triple, _, add_pair, _, global_add] = functions;
    let total = *(binary.image().data_symbols.iter())
        .find(|(_, name)| name.ends_with("total"))
        .unwrap()
        .0;
    let print = |binary: &mut Binary| functions.map(|addr| binary.decompile(addr, None).unwrap());
    let mut before = print(&mut binary);
    let mut check = |binary: &mut Binary, change: &str| {
        let after = print(binary);
        assert_eq!(
            after,
            print(&mut Binary::open(&fixture.binary).unwrap()),
            "{change}"
        );
        assert_ne!(after, before, "{change}");
        before = after;
    };
    let annotations = [
        json!({"target":{"kind":"function","address":triple},"name":"multiply_three"}),
        json!({"target":{"kind":"comment","address":add_pair},"text":"adds both"}),
        json!({"target":{"kind":"signature","function":triple},"text":"int32_t (uint32_t value)"}),
        json!({"target":{"kind":"global","address":total},"name":"sum","c_type":"uint32_t"}),
        json!({"target":{"kind":"comment","address":global_add},"text":"adds the sum"}),
    ];
    for annotation in &annotations {
        binary
            .annotate(serde_json::from_value(annotation.clone()).unwrap())
            .unwrap();
        check(&mut binary, &format!("set {annotation}"));
    }
    for annotation in &annotations {
        let target: Target = serde_json::from_value(annotation["target"].clone()).unwrap();
        project::update(&fixture.binary, |project| {
            project.remove(&target);
            Ok(())
        })
        .unwrap();
        check(&mut binary, &format!("removed by another {annotation}"));
    }
}

#[test]
fn structures_typedefs_enums_and_signatures_apply_and_compile() {
    let fixture = Fixture::native();
    let mut binary = Binary::open(&fixture.binary).unwrap();
    let address = binary.find("add_pair").unwrap().addr;
    let parameter = project::origins(&binary.analysis(address, None).unwrap().ir)
        .into_iter()
        .find(|row| matches!(row.target, Target::Parameter { .. }))
        .unwrap()
        .target;
    fixture.set(json!({"target":{"kind":"declaration","name":"struct record"},"text":"struct record { int32_t left; int32_t right; };"}));
    fixture.set(
        json!({"target":{"kind":"declaration","name":"count"},"text":"typedef uint64_t count;"}),
    );
    fixture.set(json!({"target":{"kind":"declaration","name":"enum mode"},"text":"enum mode { idle, ready = 2 };"}));
    fixture.set(json!({"target":parameter,"name":"record","c_type":"struct record *"}));
    fixture.set(json!({"target":{"kind":"function","address":address},"name":"record_sum"}));
    let code = binary.decompile(address, None).unwrap();
    assert!(
        code.contains("record->left") && code.contains("record->right"),
        "{code}"
    );
    assert!(code.contains("typedef uint64_t count;") && code.contains("enum mode"));
    fixture.compile_and_run(&format!("{code}\nint32_t add_pair(void *);\nint main(void) {{ struct record r={{17,-5}}; return record_sum(&r)!=add_pair(&r); }}"));
    let triple = binary.find("triple").unwrap().addr;
    let invoke = binary.find("invoke").unwrap().addr;
    fixture.set(
        json!({"target":{"kind":"signature","function":triple},"text":"int32_t (int32_t value)"}),
    );
    let caller = binary.decompile(invoke, None).unwrap();
    assert!(
        caller.contains("int32_t triple(int32_t value);"),
        "{caller}"
    );
    let callee = binary.decompile(triple, None).unwrap();
    assert!(callee.contains("triple(int32_t value)"), "{callee}");
    assert_eq!(
        common::json(&binary.summary(triple, None).unwrap())["signatureSource"],
        "annotation"
    );
}

#[test]
fn classification_is_persistent_and_reversible() {
    let fixture = Fixture::new();
    let binary = Binary::open(&fixture.binary).unwrap();
    let address = binary.find("sum3").unwrap().addr;
    fixture.set(json!({"target":{"kind":"classification","address":address},"text":"data"}));
    assert!(
        Binary::open(&fixture.binary)
            .unwrap()
            .function(address)
            .is_err()
    );
    fixture.set(json!({"target":{"kind":"classification","address":address},"text":"code"}));
    assert!(
        Binary::open(&fixture.binary)
            .unwrap()
            .decompile(address, None)
            .unwrap()
            .contains("return")
    );
}

#[test]
fn unsupported_types_fail_explicitly() {
    let fixture = Fixture::new();
    fixture.set(json!({"target":{"kind":"comment","address":0},"text":"keep"}));
    let before = std::fs::read(project::path(&fixture.binary)).unwrap();
    let failure = fixture.cli(&["set", &json!({"target":{"kind":"parameter","function":0,"storage":{"kind":"register","register":0}},"c_type":"int; return 99;"}).to_string()]);
    assert!(!failure.status.success());
    assert_eq!(
        std::fs::read(project::path(&fixture.binary)).unwrap(),
        before
    );
}

#[test]
fn annotations_of_variables_that_are_gone_are_told_and_left_out() {
    let fixture = Fixture::new();
    let mut binary = Binary::open(&fixture.binary).unwrap();
    let address = binary.find("sum3").unwrap().addr;
    let before = binary.decompile(address, None).unwrap();
    let signature = json!(binary.signature(address, None).unwrap());
    let storages = [
        (
            "parameter",
            "register",
            json!({"kind":"register","register":60}),
        ),
        ("parameter", "slot", json!({"kind":"stack","offset":4096})),
        (
            "local",
            "value",
            json!({"kind":"register","register":65535}),
        ),
        ("local", "frame", json!({"kind":"stack","offset":-4096})),
        (
            "local",
            "sum",
            json!({"kind":"definition","register":0,"block":address,"statement":999}),
        ),
    ];
    for (kind, name, storage) in &storages {
        fixture.set(json!({"target":{"kind":kind,"function":address,"storage":storage},"name":format!("old_{name}")}));
    }
    let output = fixture.cli(&["-D", "sum3"]);
    let code = String::from_utf8(output.stdout).unwrap();
    assert!(output.status.success(), "{code}");
    for (kind, name, _) in &storages {
        let told =
            format!("/* `old_{name}` is not applied: sum3 at 0x{address:x} has no {kind} at {{");
        assert_eq!(code.matches(&told).count(), 1, "{code}");
    }
    let lines = code.lines().filter(|line| !line.contains("is not applied"));
    assert_eq!(
        lines.collect::<Vec<_>>(),
        before.lines().collect::<Vec<_>>()
    );
    assert_eq!(json!(binary.signature(address, None).unwrap()), signature);
}

#[test]
fn globals_and_local_definition_names_apply() {
    let fixture = Fixture::native();
    let mut binary = Binary::open(&fixture.binary).unwrap();
    let global = *binary
        .image()
        .data_symbols
        .iter()
        .find(|(_, name)| name.ends_with("total"))
        .unwrap()
        .0;
    let address = binary.find("global_add").unwrap().addr;
    fixture.set(json!({"target":{"kind":"global","address":global},"name":"running_total"}));
    let code = binary.decompile(address, None).unwrap();
    assert!(code.contains("running_total"), "{code}");
    let stack = binary.find("stack_work").unwrap().addr;
    let origins = project::origins(&binary.analysis(stack, None).unwrap().ir);
    let target = origins
        .iter()
        .find(|row| {
            matches!(
                &row.target,
                Target::Local {
                    storage: Storage::Stack { .. },
                    ..
                }
            ) && row
                .declared
                .as_ref()
                .is_some_and(|declared| declared.name.contains(".f_4"))
        })
        .expect("a frame field")
        .target
        .clone();
    fixture.set(json!({"target":target,"name":"saved_input","c_type":"int32_t"}));
    let code = binary.decompile(stack, None).unwrap();
    assert!(code.contains("int32_t saved_input"), "{code}");
}

#[test]
fn high_addresses_round_trip_without_javascript_precision_loss() {
    let fixture = Fixture::new();
    fixture.set(
        json!({"target":{"kind":"comment","address":"0xfffffffffffffff0"},"text":"high address"}),
    );
    let project = project::load(&fixture.binary).unwrap().unwrap();
    assert_eq!(
        project.annotations[0].target,
        Target::Comment {
            address: u64::MAX - 15
        }
    );
    assert_eq!(
        serde_json::to_value(&project.annotations[0]).unwrap()["target"]["address"],
        "0xfffffffffffffff0"
    );
}

#[test]
fn definition_origins_rename_locals_without_changing_results() {
    let fixture = Fixture::native();
    let mut binary = Binary::open(&fixture.binary).unwrap();
    let address = binary.find("accumulate").unwrap().addr;
    let origins = project::origins(&binary.analysis(address, None).unwrap().ir);
    fixture
        .set(json!({"target":{"kind":"function","address":address},"name":"annotated_accumulate"}));
    let mut renamed = None;
    for row in origins.iter().filter(|row| {
        matches!(
            &row.target,
            Target::Local {
                storage: Storage::Definition { .. },
                ..
            }
        )
    }) {
        fixture.set(json!({"target":row.target,"name":"partial_sum"}));
        let code = binary.decompile(address, None).unwrap();
        if code.contains("partial_sum") {
            renamed = Some(code);
            break;
        }
        project::update(&fixture.binary, |project| {
            project.remove(&row.target);
            Ok(())
        })
        .unwrap();
    }
    let code = renamed.expect("a visible local with a definition origin");
    fixture.compile_and_run(&format!("{code}\nint32_t accumulate(int32_t *,int32_t);\nint main(void) {{ int32_t a[8]={{1,2,3,4,5,6,7,8}}; for(int32_t n=0;n<=8;n++) if(annotated_accumulate(a,n)!=accumulate(a,n)) return 1; return 0; }}"));
}

#[test]
fn parse_errors_are_human_readable() {
    let help = Command::new(env!("CARGO_BIN_EXE_vlk"))
        .arg("--help")
        .output()
        .unwrap();
    assert_eq!(help.status.code(), Some(0));
    assert!(help.stderr.is_empty());
    assert!(String::from_utf8_lossy(&help.stdout).contains("JSON errors after argument parsing"));
    let empty = Command::new(env!("CARGO_BIN_EXE_vlk")).output().unwrap();
    assert_eq!(empty.status.code(), Some(2));
    assert!(empty.stderr.is_empty());
    assert_eq!(empty.stdout, help.stdout);
    for args in [
        vec!["--unknown"],
        vec!["--decompile"],
        vec!["--functions", "--sections", "binary"],
        vec!["--annotations"],
        vec!["--functions", "binary", "--limit", "invalid"],
    ] {
        let failure = Command::new(env!("CARGO_BIN_EXE_vlk"))
            .args(args)
            .output()
            .unwrap();
        assert_eq!(failure.status.code(), Some(2));
        assert!(failure.stdout.is_empty());
        let message = String::from_utf8_lossy(&failure.stderr);
        assert!(message.starts_with("error:"), "{message}");
        assert!(message.contains("Usage:"), "{message}");
        assert!(message.contains("--help"), "{message}");
    }
}

#[test]
fn project_failures_and_duplicate_targets_are_machine_readable() {
    let fixture = Fixture::new();
    let failure = fixture.cli(&["unknown"]);
    assert_eq!(failure.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&failure.stderr).starts_with("error:"));
    let failure = fixture.cli(&["origins", "missing_function"]);
    assert!(!failure.status.success());
    assert_eq!(
        serde_json::from_slice::<Value>(&failure.stderr).unwrap()["code"],
        "analysis_error"
    );
    fixture.set(json!({"target":{"kind":"comment","address":0},"text":"keep"}));
    let before = std::fs::read(project::path(&fixture.binary)).unwrap();
    let error = project::update(&fixture.binary, |project| {
        project.annotations.push(project.annotations[0].clone());
        Ok(())
    })
    .unwrap_err();
    assert!(error.to_string().contains("duplicate_target"));
    assert_eq!(
        std::fs::read(project::path(&fixture.binary)).unwrap(),
        before
    );
}

#[test]
fn malformed_c_declarations_fail_without_panics_or_writes() {
    let fixture = Fixture::new();
    for declaration in [
        json!({"target":{"kind":"declaration","name":"label"},"text":"typedef int élabel;"}),
        json!({"target":{"kind":"declaration","name":"struct bad"},"text":"struct bad { uint8_t first; uint64_t gap_0x1; };"}),
        json!({"target":{"kind":"declaration","name":"struct bad"},"text":"struct bad { int32_t first; int32_t first; };"}),
        json!({"target":{"kind":"declaration","name":"enum bad"},"text":"enum bad { first = 2147483648 };"}),
    ] {
        let failure = fixture.cli(&["set", &declaration.to_string()]);
        assert!(!failure.status.success());
        let detail: Value = serde_json::from_slice(&failure.stderr).unwrap();
        assert_eq!(detail["code"], "invalid_declaration");
        assert!(!project::path(&fixture.binary).exists());
    }
}

#[test]
fn renaming_to_a_library_function_cannot_enable_library_assumptions() {
    let fixture = Fixture::native();
    let mut binary = Binary::open(&fixture.binary).unwrap();
    let address = binary.find("triple").unwrap().addr;
    fixture.set(json!({"target":{"kind":"function","address":address},"name":"malloc"}));
    let code = binary.decompile(address, None).unwrap();
    assert!(code.contains(" malloc_2("), "{code}");
    assert!(!code.contains("malloc("), "{code}");
}

#[test]
fn a_name_that_is_taken_is_printed_with_a_suffix() {
    let fixture = Fixture::native();
    let mut binary = Binary::open(&fixture.binary).unwrap();
    let address = binary.find("triple").unwrap().addr;
    let other = binary.find("add_pair").unwrap().addr;
    let other = binary.symbols().functions[&other].clone();
    fixture.set(json!({"target":{"kind":"function","address":address},"name":other}));
    let code = binary.decompile(address, None).unwrap();
    assert!(code.contains(&format!(" {other}_2(")), "{code}");
}

#[test]
fn an_annotated_signature_goes_before_the_known_one_of_a_runtime_function() {
    let fixture = Fixture::of("compilers/rust_probe.rust1.75");
    let mut binary = Binary::open(&fixture.binary).unwrap();
    let address = binary.find("__rust_dealloc").unwrap().addr;
    fixture.set(json!({"target":{"kind":"signature","function":address},"text":"void (uint64_t *block, uint64_t bytes, uint64_t alignment)"}));
    let code = binary.decompile(address, None).unwrap();
    assert!(
        code.contains("void __rust_dealloc(uint64_t *block, uint64_t bytes, uint64_t alignment) {"),
        "{code}"
    );
    let code = binary.decompile(0x6ee0, None).unwrap();
    assert!(
        code.contains("void __rust_dealloc(uint64_t *block, uint64_t bytes, uint64_t alignment);"),
        "{code}"
    );
}

#[test]
fn stack_parameter_types_and_signatures_propagate_to_callers() {
    let fixture = Fixture::native();
    let mut binary = Binary::open(&fixture.binary).unwrap();
    let address = binary.find("ninth").unwrap().addr;
    let caller = binary.find("invoke_ninth").unwrap().addr;
    let ir = &binary.analysis(address, None).unwrap().ir;
    assert_eq!(ir.declaration.ret_type.integer(), Some((32, true)));
    assert_eq!(
        ir.declaration.params.len() + ir.declaration.stack_params.len(),
        9
    );
    let origins = project::origins(ir);
    let target = origins
        .iter()
        .rfind(|row| {
            matches!(
                &row.target,
                Target::Parameter {
                    storage: Storage::Stack { .. },
                    ..
                }
            )
        })
        .expect("a stack parameter")
        .target
        .clone();
    fixture.set(json!({"target":target,"name":"last_value","c_type":"uint32_t"}));
    let code = binary.decompile(address, None).unwrap();
    assert!(code.contains("uint32_t last_value"), "{code}");
    let code = binary.decompile(caller, None).unwrap();
    assert!(
        code.lines()
            .any(|line| line.contains("ninth(") && line.ends_with(", uint32_t last_value);")),
        "{code}"
    );
    fixture.set(json!({"target":{"kind":"signature","function":address},"text":"int32_t (int32_t first, int32_t second, int32_t third, int32_t fourth, int32_t fifth, int32_t sixth, int32_t seventh, int32_t eighth, uint32_t ninth_value)"}));
    let code = binary.decompile(address, None).unwrap();
    assert!(
        code.contains("int32_t first") && code.contains("uint32_t last_value"),
        "{code}"
    );
}

#[test]
fn global_types_apply_and_compile_with_the_renamed_object() {
    let fixture = Fixture::native();
    let mut binary = Binary::open(&fixture.binary).unwrap();
    let address = binary.find("global_add").unwrap().addr;
    let global = *binary
        .image()
        .data_symbols
        .iter()
        .find(|(_, name)| name.ends_with("total"))
        .unwrap()
        .0;
    fixture.set(json!({"target":{"kind":"global","address":global},"name":"running_total","c_type":"int32_t"}));
    fixture
        .set(json!({"target":{"kind":"function","address":address},"name":"annotated_global_add"}));
    let code = binary.decompile(address, None).unwrap();
    assert!(code.contains("extern int32_t running_total;"), "{code}");
    fixture.compile_and_run(&format!("{code}\nint32_t running_total; extern int32_t total; int32_t global_add(int32_t);\nint main(void) {{ total=running_total=17; for(int32_t i=-20;i<20;i++) if(annotated_global_add(i)!=global_add(i)) return 1; return 0; }}"));
}

#[test]
fn typedef_expansion_cannot_bypass_pointer_depth_limit() {
    let fixture = Fixture::new();
    for depth in 1..=16 {
        let previous = if depth == 1 {
            "int32_t".to_owned()
        } else {
            format!("level{}", depth - 1)
        };
        fixture.set(json!({"target":{"kind":"declaration","name":format!("level{depth}")},"text":format!("typedef {previous} *level{depth};")}));
    }
    let before = std::fs::read(project::path(&fixture.binary)).unwrap();
    let failure = fixture.cli(&["set", &json!({"target":{"kind":"declaration","name":"level17"},"text":"typedef level16 *level17;"}).to_string()]);
    assert!(!failure.status.success());
    assert_eq!(
        serde_json::from_slice::<Value>(&failure.stderr).unwrap()["code"],
        "unsupported_type"
    );
    assert_eq!(
        std::fs::read(project::path(&fixture.binary)).unwrap(),
        before
    );
}

#[test]
fn generated_function_and_macro_names_are_reserved() {
    let fixture = Fixture::new();
    for name in [
        "sub_401000",
        "VLK_ADD_LANES32",
        "vlk_entry_stack_pointer",
        "va_arg",
    ] {
        let result = fixture.cli(&[
            "set",
            &json!({"target":{"kind":"function","address":0},"name":name}).to_string(),
        ]);
        assert!(!result.status.success());
        assert_eq!(
            serde_json::from_slice::<Value>(&result.stderr).unwrap()["code"],
            "invalid_identifier"
        );
        assert!(!project::path(&fixture.binary).exists());
    }
}

#[test]
fn a_name_like_an_operation_helper_is_kept_apart_from_it() {
    let fixture = Fixture::new();
    std::fs::copy(
        common::fixtures_dir().join("calls_a64.elf"),
        &fixture.binary,
    )
    .unwrap();
    let mut binary = Binary::open(&fixture.binary).unwrap();
    let address = binary.find("factorial").unwrap().addr;
    assert!(
        binary
            .decompile(address, None)
            .unwrap()
            .contains("static inline uint64_t vlk_add_lanes32(")
    );
    fixture.set(json!({"target":{"kind":"function","address":address},"name":"add_lanes32"}));
    let code = binary.decompile(address, None).unwrap();
    assert!(code.contains(" add_lanes32("), "{code}");
    assert!(code.contains("vlk_add_lanes32("), "{code}");
}

#[test]
fn shared_declarations_compile_once_across_callees_and_callers() {
    let program = common::Program::default();
    let fixture = Fixture::native();
    let mut binary = Binary::open(&fixture.binary).unwrap();
    let add = binary.find("add_pair").unwrap().addr;
    let relay = binary.find("relay_pair").unwrap().addr;
    fixture.set(json!({"target":{"kind":"declaration","name":"struct record"},"text":"struct record {\n\n int32_t left;\n int32_t right;\n};"}));
    for (address, name) in [(add, "user_add"), (relay, "user_relay")] {
        let target = project::origins(&binary.analysis(address, None).unwrap().ir)
            .into_iter()
            .find(|row| matches!(row.target, Target::Parameter { .. }))
            .unwrap()
            .target;
        fixture.set(json!({"target":target,"name":"record","c_type":"struct record *"}));
        fixture.set(json!({"target":{"kind":"function","address":address},"name":name}));
    }
    let first = program.decompile(&mut binary, add, None).unwrap();
    let second = program.decompile(&mut binary, relay, None).unwrap();
    let combined = program.joined(&format!("{first}{second}"));
    assert_eq!(combined.matches("struct record {").count(), 1, "{combined}");
    fixture.compile_and_run(&format!("{combined}\nstruct pair {{int32_t first; int32_t second;}}; int32_t add_pair(struct pair *); int32_t relay_pair(struct pair *);\nint main(void) {{ struct record r={{17,-5}}; struct pair expected={{17,-5}}; return user_add(&r)!=add_pair(&expected) || user_relay(&r)!=relay_pair(&expected); }}"));
}

#[test]
fn custom_project_path_supports_read_only_binary_directories() {
    let fixture = Fixture::new();
    let directory = fixture.directory.join("read-only");
    std::fs::create_dir(&directory).unwrap();
    let binary = directory.join("app.o");
    std::fs::copy(&fixture.binary, &binary).unwrap();
    let destination = fixture.directory.join("annotations.json");
    let mut permissions = std::fs::metadata(&directory).unwrap().permissions();
    let original = permissions.clone();
    permissions.set_readonly(true);
    std::fs::set_permissions(&directory, permissions).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_vlk"))
        .arg("--annotate")
        .arg(&binary)
        .arg(r#"{"target":{"kind":"function","address":"0x0"},"name":"renamed"}"#)
        .arg("--project")
        .arg(&destination)
        .output()
        .unwrap();
    std::fs::set_permissions(&directory, original).unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(destination.exists());
    assert!(!project::path(&binary).exists());
    let mut loaded = Binary::open_with(
        &binary,
        &vlk::service::OpenOptions {
            project: Some(destination),
            ..vlk::service::OpenOptions::default()
        },
    )
    .unwrap();
    let address = loaded.find("renamed").unwrap().addr;
    assert!(
        loaded
            .decompile(address, None)
            .unwrap()
            .contains("renamed(")
    );
}

/// What the functions of [`GIVEN`] give for values of either sign, and what they leave.
const CALLS: &str = r#"
#include <stdint.h>
#include <stdio.h>
#include <string.h>
extern int32_t total;
extern const char *name;
static const char text[] = "a\xc3z\xff bcdef";
static const int32_t numbers[] = {-9, 1 << 30, 1 << 30, 7};
static const int32_t values[] = {0, 1, 2, 5, 6, 77, 127, 128, 200, 255, 256, 40000, 70000, -1, -2, -7, -129, -70000, INT32_MIN, INT32_MAX};
#define EACH for (size_t i = 0; i < sizeof values / sizeof *values; i++)
#define SHOW(value) printf("%lld ", (long long)(value))
void call_length(int (*f)(const char *)) { SHOW(f(text)); SHOW(f("")); }
void call_signs(int (*f)(const signed char *, int)) { for (int n = -1; n < 9; n++) SHOW(f((const signed char *)text, n)); }
void call_letters(int (*f)(const unsigned char *)) { SHOW(f((const unsigned char *)text)); }
void call_sum(int (*f)(const int *, int)) { for (int n = -1; n < 4; n++) SHOW(f(numbers, n)); }
void call_half(int (*f)(int)) { EACH SHOW(f(values[i])); }
void call_shift(unsigned (*f)(unsigned)) { EACH SHOW(f((unsigned)values[i])); }
void call_wide(uint64_t (*f)(uint64_t)) { EACH SHOW(f((uint64_t)values[i] * 3)); }
void call_look(int (*f)(unsigned)) { EACH SHOW(f((unsigned)values[i])); }
void call_first(int (*f)(void)) { total = -44; SHOW(f()); name = "\xf0"; SHOW(f()); name = "abc"; }
void call_word(const char *(*f)(unsigned)) { EACH printf("%s ", f((unsigned)values[i])); }
void call_flag(int (*f)(int)) { EACH SHOW(f(values[i])); }
void call_scale(double (*f)(double, const int *, int)) { printf("%a ", f(1.5, numbers, 4)); }
void call_slots(int (*f)(int)) { EACH { total = 5; SHOW(f(values[i])); SHOW(total); } }
void call_frame(int (*f)(int)) { EACH SHOW(f(values[i])); }
void call_letter(int (*f)(int)) { EACH SHOW(f(values[i])); }
void call_both(int (*f)(int)) { EACH SHOW(f(values[i])); }
void call_part(int (*f)(int)) { EACH { SHOW(f(values[i])); SHOW(total); } }
void call_fill(void (*f)(char *, int)) { char b[8] = "abcdefg"; f(b, 6); EACH if (i < 8) SHOW(b[i]); }
void call_reads(int (*f)(int *)) { int v = -3; SHOW(f(&v)); }
"#;

const GIVEN: &str = r#"
#include <stdint.h>
#define KEEP __attribute__((noinline))
int32_t total;
const char *name = "abc";
int32_t numbers[4] = {3, -7, 9, 90};
const int32_t table[5] = {3, -1, 4, 1, -5};
const char *const words[3] = {"one", "two", "three"};
KEEP int length(const char *s) { int n = 0; while (*s != '/' && *s) s++, n += *s == 'b'; return n; }
KEEP int signs(const signed char *s, int n) { int t = 0; for (int i = 0; i < n; i++) t += s[i]; return t; }
KEEP int letters(const unsigned char *s) { int t = 0; for (unsigned char c; (c = *s); s++) if (c > 'a') t += c / 2; return t; }
KEEP int sum(const int *v, int n) { int t = 0; for (int i = 0; i < n; i++) t += v[i]; return t; }
KEEP int half(int x) { return x / 2 + (x > 3); }
KEEP unsigned shift(unsigned x) { return x / 7 + (x >> 3) + (x > 100); }
KEEP uint64_t wide(uint64_t x) { return x / 5 + (x >> 3); }
KEEP int look(unsigned i) { return table[i % 5] / 2 + numbers[i % 4] / 3; }
KEEP int first(void) { return name[0] + total / 3; }
KEEP const char *word(unsigned i) { return words[i % 3]; }
KEEP void touch(int *p) { *p += 7; }
KEEP int flag(int x) { int f = 0; for (int i = 0; i < 9; i++) f = (x >> i & 1) ^ f; return f ? half(x) : 3; }
KEEP double scale(double f, const int *v, int n) { double t = 0; for (int i = 0; i < n; i++) t += v[i] * f; return t; }
KEEP int slots(int n) { int k = n; touch(&k); total += k / 3; return k; }
KEEP void fill(char *p, int n) { for (int i = 0; i < n; i++) p[i] = (char)(i * 3); }
KEEP void bump(char *p, int n) { for (int i = 0; i < n; i++) p[i] += 3; }
KEEP int frame(int n) { struct { int a; float f; short s; signed char c, d; } k = {n, (float)n, (short)n, (signed char)n, 1}; bump((char *)&k, sizeof k); return (k.a & 255) + (k.f > 5) + k.s + k.c; }
KEEP int letter(int n) { char c = (char)n; bump(&c, 1); return c == 'P' ? 7 : c & 15; }
KEEP int both(int n) { union { int i; char b[4]; } u; u.i = n; bump(&u.b[1], 1); return (u.i & 0xffffff) + u.b[2]; }
KEEP int part(int n) { char b[16]; int k = n; fill(b, 16); total = k; bump((char *)&k, 1); return b[3] + (k & 255); }
KEEP int reads(int *p) { return half(*p) + (int)scale(2.0, p, 1); }
"#;

/// Whether `code` declares something of the type `given`, as the printer spells it.
fn shows(code: &str, given: &str) -> bool {
    let known = [
        ("int", "int32_t"),
        ("unsigned char", "uint8_t"),
        ("long", "int64_t"),
    ];
    let (base, stars) = given.split_at(given.find(" *").unwrap_or(given.len()));
    let words: Vec<_> = base.split(' ').filter(|word| *word != "const").collect();
    let name = words.join(" ");
    let name = known
        .iter()
        .find(|(c, _)| *c == name)
        .map_or(&*name, |(_, printed)| printed);
    let constant = if base.contains("const") { "const " } else { "" };
    let declared = format!("{constant}{name}{stars}");
    code.match_indices(&declared).any(|(at, _)| {
        !code[..at].ends_with(|before: char| before.is_ascii_alphanumeric())
            && !code[at + declared.len()..].starts_with('*')
    })
}

#[test]
fn a_given_type_shows_or_is_told_and_changes_nothing_of_what_is_computed() {
    const TYPES: [&str; 16] = [
        "char",
        "int8_t",
        "unsigned char",
        "int",
        "uint32_t",
        "long",
        "uint64_t",
        "bool",
        "float",
        "double",
        "char *",
        "const char *",
        "int const *",
        "void *",
        "const struct stat *",
        "struct timeval *",
    ];
    let fixture = Fixture::of_source(&[], GIVEN);
    let mut binary = Binary::open(&fixture.binary).unwrap();
    let functions = GIVEN.lines().filter_map(|line| {
        let (head, _) = line.strip_prefix("KEEP ")?.split_once('(')?;
        Some(head.rsplit([' ', '*']).next().unwrap())
    });
    let calls = fixture.directory.join("calls.c");
    let mut sources = vec![calls.clone(), fixture.binary.clone()];
    let mut main = CALLS.to_owned();
    let mut body = String::new();
    let (mut variants, mut count) = (Vec::new(), 0);
    for function in functions.filter(|function| !["touch", "bump"].contains(function)) {
        let address = binary.find(function).unwrap().addr;
        let listing = binary.listing(address, None).unwrap();
        let variables = binary.variables(address, &listing, None).unwrap();
        let plain = binary.decompile(address, None).unwrap();
        let data = binary.image().data_symbols.iter();
        let data = data.map(|(at, name)| (name.trim_start_matches('_'), *at));
        let data = data.filter(|(name, _)| {
            let named = |word: &str| word == *name;
            GIVEN.contains(&format!(" {name}"))
                && plain.split(|c: char| !c.is_alphanumeric()).any(named)
        });
        let data = data.map(|(name, at)| (name.to_owned(), Target::Global { address: at }));
        let mut targets: Vec<_> = data.chain(variables).collect();
        let own = targets.len();
        // What it calls is given types too.
        for callee in ["half", "scale"].iter().filter(|_| function == "reads") {
            let address = binary.find(callee).unwrap().addr;
            let listing = binary.listing(address, None).unwrap();
            targets.extend(binary.variables(address, &listing, None).unwrap());
        }
        let mut seen: Vec<String> = Vec::new();
        let mut print = |name: String, what: String, target: Option<(&Target, &str)>| {
            let mut annotations =
                vec![json!({"target":{"kind":"function","address":address},"name":name})];
            annotations.extend(target.map(|(target, ty)| json!({"target":target,"c_type":ty})));
            project::update(&fixture.binary, |project| {
                project.annotations = serde_json::from_value(json!(annotations)).unwrap();
                Ok(())
            })
            .unwrap();
            let code = binary.decompile(address, None).unwrap();
            let listing = binary.listing(address, None).unwrap();
            let told: Vec<_> = listing
                .unapplied
                .iter()
                .map(|(_, told)| format!("/* {told} */"))
                .collect();
            let comments = code
                .lines()
                .filter(|line| line.contains(" is not applied: "));
            assert_eq!(comments.collect::<Vec<_>>(), told);
            let lines = code.lines().filter(|line| !line.starts_with("/*"));
            let computed = lines.collect::<Vec<_>>().join("\n").replace(&name, "");
            if seen.contains(&computed) {
                assert!(told.is_empty() || seen[0] == computed, "{what}\n{code}");
                return code;
            }
            assert!(told.is_empty(), "{what}\n{code}");
            seen.push(computed);
            variants.push(what);
            let source = fixture.directory.join(format!("{name}.c"));
            std::fs::write(&source, &code).unwrap();
            sources.push(source);
            main.push_str(&format!("void {name}(void);\n"));
            body.push_str(&format!("call_{function}((void *){name}); puts(\"\");\n"));
            code
        };
        print(
            format!("plain_{function}"),
            format!("{function} as it is"),
            None,
        );
        for (at, (variable, target)) in targets.iter().enumerate() {
            for ty in TYPES {
                let what = format!("{ty} for {variable} of {function}");
                count += 1;
                let code = print(format!("given_{count}"), what.clone(), Some((target, ty)));
                assert!(
                    at >= own || code.contains(" is not applied: ") || shows(&code, ty),
                    "{what}\n{code}"
                );
            }
        }
    }
    std::fs::write(
        &calls,
        format!("{main}int main(void) {{\n{body}return 0; }}\n"),
    )
    .unwrap();
    let program = fixture.directory.join("verify");
    let result = common::compiler::run(
        Command::new("clang")
            .args(["-std=c11", "-O1", "-fno-strict-aliasing", "-w"])
            .args([
                "-Werror=incompatible-pointer-types",
                "-Werror=int-conversion",
            ])
            .args(&sources)
            .arg("-o")
            .arg(&program),
        None,
    );
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let output = Command::new(program).output().unwrap();
    assert!(output.status.success(), "{output:?}");
    let output = String::from_utf8(output.stdout).unwrap();
    let mut expected = "";
    for (line, what) in output.lines().zip(&variants) {
        if what.ends_with(" as it is") {
            expected = line;
        }
        assert_eq!(line, expected, "{what}");
    }
    assert_eq!(output.lines().count(), variants.len());
}

#[test]
fn main_keeps_its_types_and_parameters_on_the_stack_take_others() {
    let mut fixture = Fixture::new();
    let source = fixture.directory.join("input.c");
    let text = "__attribute__((noinline)) int half(int x) { return x / 2; }
int main(int argc, char **argv) { return half(argc) + argv[0][0]; }
";
    std::fs::write(&source, text).unwrap();
    for target in ["i386-linux-gnu", "x86_64-linux-gnu"] {
        fixture.binary = fixture.directory.join(format!("{target}.o"));
        let result = common::compiler::run(
            Command::new("clang")
                .args([&format!("--target={target}"), "-O1", "-c"])
                .arg(&source)
                .arg("-o")
                .arg(&fixture.binary),
            None,
        );
        assert!(result.status.success(), "{result:?}");
        let mut binary = Binary::open(&fixture.binary).unwrap();
        let [half, main] = ["half", "main"].map(|name| binary.find(name).unwrap().addr);
        let mut parameters = |address| {
            let listing = binary.listing(address, None).unwrap();
            let variables = binary.variables(address, &listing, None).unwrap();
            let is_parameter = |target: &Target| matches!(target, Target::Parameter { .. });
            let mut found: Vec<_> = variables.into_iter().collect();
            found.retain(|(_, target)| is_parameter(target));
            found
        };
        let (of_half, of_main) = (parameters(half), parameters(main));
        for (name, target) in &of_main {
            let given = format!("given_{name}");
            fixture.set(json!({"target":target,"name":given,"c_type":"uint32_t"}));
        }
        fixture.set(json!({"target":of_half[0].1,"name":"whole","c_type":"uint32_t"}));
        let code = binary.decompile(main, None).unwrap();
        assert!(
            code.contains("main(int given_argc, char **given_argv)"),
            "{code}"
        );
        assert_eq!(
            code.matches("`uint32_t` is not applied: C declares")
                .count(),
            2,
            "{code}"
        );
        let code = binary.decompile(half, None).unwrap();
        assert!(code.contains("half(uint32_t whole)"), "{code}");
        assert!(code.contains("(int32_t)whole"), "{code}");
    }
}
