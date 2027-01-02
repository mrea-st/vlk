use crate::common;

use std::fs;

use clap::ValueEnum as _;
use serde_json::{Value, json};
use vlk::addr::Word;
use vlk::emulation::{self, MemoryWrite, Options};
use vlk::loader::{ByteOrder, RawArchitecture, RawOptions};
use vlk::service::OpenOptions;
use vlk::service::{Binary, Session};
use vlk::symbolic;

fn mapped(raw: RawOptions) -> OpenOptions {
    OpenOptions {
        raw: Some(raw),
        ..OpenOptions::default()
    }
}

fn at_0x7000(arch: RawArchitecture, byte_order: ByteOrder) -> OpenOptions {
    mapped(RawOptions {
        arch,
        base: 0x7000,
        entries: Vec::new(),
        byte_order,
    })
}

/// An architecture, the byte order asked for and a file with `add3`.
#[rustfmt::skip]
const CASES: [(RawArchitecture, ByteOrder, &str); 15] = [
    (RawArchitecture::X86_64, ByteOrder::Little, "../raw_fixtures/l0_arith_x64.nodebug.o"),
    (RawArchitecture::I386, ByteOrder::Little, "metrics/l0_arith.i386.O2.stripped.elf"),
    (RawArchitecture::Aarch64, ByteOrder::Little, "../raw_fixtures/l0_arith_a64.nodebug.o"),
    (RawArchitecture::Arm32, ByteOrder::Little, "../raw_fixtures/l0_arith.arm.O2.nodebug.elf"),
    (RawArchitecture::Thumb, ByteOrder::Little, "../raw_fixtures/l0_arith.thumb.O2.nodebug.elf"),
    (RawArchitecture::Riscv32, ByteOrder::Little, "riscv32/l0_arith.O2.nodebug.elf"),
    (RawArchitecture::Riscv64, ByteOrder::Little, "riscv64/l0_arith.O2.nodebug.elf"),
    (RawArchitecture::Mips32, ByteOrder::Little, "mips32/l0_arith.O2.nodebug.elf"),
    (RawArchitecture::Mips32, ByteOrder::Big, "mips32be/l0_arith.O2.nodebug.elf"),
    (RawArchitecture::Mips64, ByteOrder::Little, "mips64/l0_arith.O2.nodebug.elf"),
    (RawArchitecture::Mips64, ByteOrder::Big, "mips64be/l0_arith.O2.nodebug.elf"),
    // Always big-endian, whichever order is asked for.
    (RawArchitecture::PowerPc, ByteOrder::Big, "powerpc/l0_arith.O2.nodebug.elf"),
    (RawArchitecture::PowerPc, ByteOrder::Little, "powerpc/l0_arith.O2.nodebug.elf"),
    (RawArchitecture::PowerPc64, ByteOrder::Little, "powerpc64/l0_arith.O2.nodebug.elf"),
    (RawArchitecture::PowerPc64, ByteOrder::Big, "powerpc64/l0_arith.O2.nodebug.elf"),
];

fn normalized(code: &str, name: &str, address: u64) -> String {
    code.replace(name, "add3")
        .replace(&format!("0x{address:x}"), "ADDRESS")
}

#[test]
fn extracted_functions_print_and_run_like_the_original_on_every_architecture() {
    let scratch = common::scratch("raw-code");
    let path = scratch.join("code.bin");
    for (arch, byte_order, fixture) in CASES {
        let mut original = common::fixture(fixture);
        let function = original.find("add3").expect("add3").clone();
        let mut bytes = original
            .image()
            .read_vaddr(function.addr, function.size.expect("a size"))
            .expect("the code")
            .to_vec();
        if arch == RawArchitecture::PowerPc64 && byte_order == ByteOrder::Big {
            for word in bytes.as_chunks_mut::<4>().0 {
                word.reverse();
            }
        }
        fs::write(&path, &bytes).expect("the raw file");
        let options = at_0x7000(arch, byte_order);
        let mut raw = Binary::open_with(&path, &options).expect("raw code");
        let code = raw.decompile(0x7000, None).expect("raw code");
        assert_eq!(
            normalized(&code, "sub_7000", 0x7000),
            normalized(
                &original
                    .decompile(function.addr, None)
                    .expect("the original"),
                "add3",
                function.addr
            ),
            "{arch:?} {byte_order:?}"
        );
        if matches!(
            arch,
            RawArchitecture::Mips32 | RawArchitecture::Mips64 | RawArchitecture::PowerPc64
        ) {
            // Read the other way round the same bytes are other instructions.
            let other = match byte_order {
                ByteOrder::Little => ByteOrder::Big,
                ByteOrder::Big => ByteOrder::Little,
            };
            let other = Binary::open_with(&path, &at_0x7000(arch, other))
                .expect("raw code")
                .decompile(0x7000, None);
            assert!(other.is_err() || other.is_ok_and(|other| other != code));
        }
        let start = |options: &Options| emulation::run(&raw, "0x7000", options, None);
        let write = Options {
            memory: vec![MemoryWrite {
                address: Word::Integer(0x7000),
                bytes: Some(vec![0]),
                value: None,
                width: None,
            }],
            ..Options::default()
        };
        let protected = start(&write).expect_err("a write to the code");
        assert!(
            protected.to_string().contains("protected section raw"),
            "{arch:?}: {protected}"
        );
        let arguments = [0x8000_0001_u32, u32::MAX, 7];
        let report = start(&Options {
            arguments: arguments
                .map(|word| Word::Integer(u64::from(word)))
                .to_vec(),
            ..Options::default()
        })
        .expect("a run");
        assert_eq!(report.reason, "return", "{arch:?}: {report:?}");
        assert_eq!(
            vlk::addr::parse(&report.return_value).expect("a number") as u32,
            0x8000_0007,
            "{arch:?}: {report:?}"
        );
    }
}

/// The command line, a script and an MCP tool read one mapping alike; each
/// architecture has one name in all of them.
#[test]
fn every_interface_takes_a_mapping() {
    for arch in RawArchitecture::value_variants() {
        assert_eq!(
            json!(arch),
            arch.to_possible_value().expect("a name").get_name(),
            "{arch:?}"
        );
    }
    let scratch = common::scratch("raw-interfaces");
    let path = scratch.join("code.bin");
    // `lea eax, [rdi + rsi]` and `ret`.
    fs::write(&path, [0x8d, 0x04, 0x37, 0xc3]).expect("the raw file");
    let options = at_0x7000(RawArchitecture::X86_64, ByteOrder::Little);
    let expected = Binary::open_with(&path, &options)
        .expect("raw code")
        .decompile(0x7000, None)
        .expect("raw code");
    let printed = common::command_line()
        .args(["-D", "--raw-arch", "x86_64", "--load-address", "0x7000"])
        .arg(&path)
        .arg("0x7000")
        .output()
        .expect("the command line runs");
    assert!(printed.status.success(), "{printed:?}");
    let printed = String::from_utf8(printed.stdout).expect("UTF-8");
    assert_eq!(printed.trim_end(), expected.trim_end());
    let raw = json!(options.raw);
    let printed = common::script(&format!(
        "vlk.open({path:?}, {{raw: {raw}}}).getFunction('0x7000').decompile()"
    ));
    assert_eq!(printed.trim_end(), expected.trim_end());
    let answers = common::mcp(&[common::tool_call(
        1,
        "vlk_emulate",
        &json!({"path": path, "raw": raw, "start": "0x7000", "options": {"arguments": [1, 2]}}),
    )]);
    let report: Value = serde_json::from_str(common::tool_text(&answers[0])).expect("a report");
    assert_eq!(report["returnValue"], "0x3");
}

/// A caller that no prototype tells what its callee leaves on the x87 stack.
#[test]
fn a_run_takes_the_x87_result_its_callee_left() {
    let scratch = common::scratch("raw-x87-result");
    let path = scratch.join("code.bin");
    #[rustfmt::skip]
    let code = [
        0xe8, 14, 0, 0, 0,      // call 19
        0x83, 0xec, 8,          // sub esp, 8
        0xdd, 0x1c, 0x24,       // fstp qword [esp]
        0x8b, 0x44, 0x24, 4,    // mov eax, [esp + 4]
        0x83, 0xc4, 8,          // add esp, 8
        0xc3,                   // ret
        0xd9, 0xe8, 0xc3,       // fld1; ret
    ];
    fs::write(&path, code).unwrap();
    let options = at_0x7000(RawArchitecture::I386, ByteOrder::Little);
    let binary = Binary::open_with(&path, &options).unwrap();
    let report = emulation::run(&binary, "0x7000", &Options::default(), None).unwrap();
    assert_eq!(report.error, None);
    assert_eq!(report.return_value, "0x3ff00000");
}

/// A function may give its caller the carry, as the decoders of packed programs do.
#[test]
fn a_run_takes_the_flags_its_callee_left() {
    let scratch = common::scratch("raw-returned-flags");
    let path = scratch.join("code.bin");
    #[rustfmt::skip]
    let code = [
        0x89, 0xf8,             // mov eax, edi
        0xe8, 15, 0, 0, 0,      // call 22
        0x11, 0xd2,             // adc edx, edx
        0xe8, 8, 0, 0, 0,       // call 22
        0x11, 0xd2,             // adc edx, edx
        0x89, 0xd0,             // mov eax, edx
        0x83, 0xe0, 3,          // and eax, 3
        0xc3,                   // ret
        0x01, 0xc0,             // add eax, eax
        0x75, 6,                // jne 32
        0xb8, 1, 0, 0, 0,       // mov eax, 1
        0xf9,                   // stc
        0xc3,                   // ret
    ];
    fs::write(&path, code).unwrap();
    let options = at_0x7000(RawArchitecture::X86_64, ByteOrder::Little);
    let binary = Binary::open_with(&path, &options).unwrap();
    for (argument, result) in [
        (0xc000_0001, "0x3"),
        (0x8000_0001, "0x2"),
        (0x4000_0001, "0x1"),
        (1, "0x0"),
        (0, "0x2"),
    ] {
        let options = Options {
            arguments: [argument, 0, 0].map(Word::Integer).into(),
            ..Options::default()
        };
        let report = emulation::run(&binary, "0x7000", &options, None).unwrap();
        assert_eq!(report.error, None, "{argument:x}");
        assert_eq!(report.return_value, result, "{argument:x}");
    }
    let options = serde_json::from_value(json!({
        "arguments": [0], "argumentValues": [0, 0, 0], "returns": {"eq": 1}
    }));
    let solved = symbolic::solve(&binary, "0x7000", &options.unwrap(), None).unwrap();
    let inputs = solved.inputs.expect("an argument with the result");
    let argument = u64::from_str_radix(&inputs.arguments[&0][2..], 16).unwrap();
    assert_eq!(argument as u32 >> 30, 1, "{argument:x}");
}

#[test]
fn raw_strings_search_annotations_and_cached_mappings_work() {
    let directory = common::scratch("raw-navigation");
    let path = directory.join("code.bin");
    fs::write(&path, b"\xb8\x2a\x00\x00\x00\xc3hello raw world\0").unwrap();
    let options = mapped(RawOptions {
        arch: RawArchitecture::X86_64,
        base: 0x7000,
        entries: vec![0x7000],
        byte_order: ByteOrder::Little,
    });
    let mut session = Session::default();
    assert_eq!(
        session.open_with(&path, &options).unwrap().image().entry,
        Some(0x7000)
    );
    let mut alternate = options.clone();
    alternate.raw.as_mut().unwrap().base = 0x8000;
    alternate.raw.as_mut().unwrap().entries = vec![0x8000];
    assert_eq!(
        session.open_with(&path, &alternate).unwrap().image().entry,
        Some(0x8000)
    );
    assert_eq!(
        session.open_with(&path, &options).unwrap().image().entry,
        Some(0x7000)
    );
    let project = directory.join("analysis.json");
    let code = format!(
        r#"
const b = vlk.open({}, {{raw:{}, project:{}}});
if (!b.strings({{decode:false}}).strings.some(s => s.text === 'hello raw world')) throw Error('strings');
if (b.search('hello raw world', {{encoding:'ascii'}}).matches.length !== 1) throw Error('search');
b.projectSet({{target:{{kind:'function',address:'0x7000'}}, name:'answer'}});
b.getFunction('answer').decompile()
"#,
        json!(path),
        json!(options.raw),
        json!(project)
    );
    common::script(&code);
    let mut reopened = Binary::open_with(
        &path,
        &OpenOptions {
            project: Some(project.clone()),
            ..OpenOptions::default()
        },
    )
    .unwrap();
    assert_eq!(reopened.image().entry, Some(0x7000));
    assert!(
        reopened
            .decompile(0x7000, None)
            .unwrap()
            .contains("answer(")
    );
    assert!(
        Binary::open_with(
            &path,
            &OpenOptions {
                project: Some(project.clone()),
                ..alternate.clone()
            }
        )
        .is_err()
    );
    let other = directory.join("other.bin");
    fs::copy(&path, &other).unwrap();
    let other_project = directory.join("other.json");
    let code = format!(
        "const a=vlk.open({},{{project:{}}}); const b=vlk.open({},{{project:{},raw:{}}}); a.compare(b,{{carryAnnotations:true}})",
        json!(path),
        json!(project),
        json!(other),
        json!(other_project),
        json!(alternate.raw)
    );
    common::script(&code);
    let reopened = Binary::open_with(
        &other,
        &OpenOptions {
            project: Some(other_project),
            ..OpenOptions::default()
        },
    )
    .unwrap();
    assert_eq!(reopened.image().entry, Some(0x8000));
    assert_eq!(reopened.find("answer").unwrap().addr, 0x8000);
}

#[test]
fn a_session_follows_a_mapping_corrected_in_the_project_file() {
    let directory = common::scratch("raw-corrected");
    let path = directory.join("code.bin");
    fs::write(&path, b"\xb8\x2a\x00\x00\x00\xc3").unwrap();
    let options = at_0x7000(RawArchitecture::X86_64, ByteOrder::Little);
    let mut binary = Binary::open_with(&path, &options).unwrap();
    binary
        .annotate(
            serde_json::from_value(
                json!({"target":{"kind":"comment","address":"0x7000"},"text":"start"}),
            )
            .unwrap(),
        )
        .unwrap();
    let mut session = Session::default();
    let base = |session: &mut Session| {
        let opened = session
            .open(&path)
            .map(|binary| binary.sections().next().unwrap().vaddr);
        opened.map_err(|error| error.to_string())
    };
    assert_eq!(base(&mut session), Ok(0x7000));
    let project = vlk::project::path(&path);
    let mut document: Value = serde_json::from_slice(&fs::read(&project).unwrap()).unwrap();
    document["raw"]["base"] = json!("0x8000");
    document["annotations"] = json!([]);
    fs::write(&project, document.to_string()).unwrap();
    assert_eq!(base(&mut session), Ok(0x8000));
}

#[test]
fn the_documented_big_endian_architectures_are_the_accepted_ones() {
    let directory = common::scratch("raw-byte-order");
    let path = directory.join("empty.bin");
    fs::write(&path, []).unwrap();
    let accepted: Vec<String> = RawArchitecture::value_variants()
        .iter()
        .filter(|arch| {
            let error = Binary::open_with(
                &path,
                &mapped(RawOptions {
                    arch: **arch,
                    base: 0,
                    entries: Vec::new(),
                    byte_order: ByteOrder::Big,
                }),
            )
            .err()
            .unwrap();
            !error.to_string().contains("big-endian code is supported")
        })
        .map(|arch| format!("`{}`", arch.to_possible_value().unwrap().get_name()))
        .collect();
    let (last, rest) = accepted.split_last().unwrap();
    let sentence = format!(
        "`--raw-byte-order big` is accepted for {} and {last}.",
        rest.join(", ")
    );
    let docs = fs::read_to_string(common::root().join("docs/INPUT.md")).unwrap();
    assert!(
        docs.split_whitespace()
            .collect::<Vec<_>>()
            .join(" ")
            .contains(&sentence),
        "{sentence}"
    );
}

#[test]
fn malformed_mappings_fail_without_guessing_an_architecture() {
    let directory = common::scratch("raw-invalid");
    let path = directory.join("code.bin");
    fs::write(&path, [0xc3]).unwrap();
    assert!(Binary::open(&path).is_err());
    let valid = RawOptions {
        arch: RawArchitecture::X86_64,
        base: 0x7000,
        entries: Vec::new(),
        byte_order: ByteOrder::Little,
    };
    for raw in [
        RawOptions {
            base: u64::MAX,
            ..valid.clone()
        },
        RawOptions {
            arch: RawArchitecture::I386,
            base: 1 << 32,
            ..valid.clone()
        },
        RawOptions {
            arch: RawArchitecture::Arm32,
            base: 3,
            ..valid.clone()
        },
        RawOptions {
            entries: vec![0x7001],
            ..valid.clone()
        },
        RawOptions {
            arch: RawArchitecture::Arm32,
            entries: vec![0x7000, 0x7001],
            ..valid.clone()
        },
        RawOptions {
            byte_order: ByteOrder::Big,
            ..valid.clone()
        },
    ] {
        let error = Binary::open_with(&path, &mapped(raw)).err().unwrap();
        assert!(error.to_string().contains("raw input:"), "{error}");
    }
    fs::write(&path, []).unwrap();
    assert!(Binary::open_with(&path, &mapped(valid)).is_err());
}

#[test]
fn entries_references_and_full_precision_addresses_survive_script_handles() {
    let directory = common::scratch("raw-entries");
    let path = directory.join("calls.bin");
    fs::write(&path, [0xe8, 1, 0, 0, 0, 0xc3, 0xb8, 42, 0, 0, 0, 0xc3]).unwrap();
    for arch in ["x86_64", "i386"] {
        let code = format!(
            r#"
const b = vlk.open({}, {{raw:{{arch:{},base:'0x7000',entries:['0x7000','0x7006']}}}});
if (b.xrefs('0x7006').xrefs.length !== 1) throw Error('call reference');
if (b.emulate('0x7000').returnValue !== '0x2a') throw Error('execution');
if (b.readMemory('0x7000','u8').values[0] !== 232) throw Error('memory');
b.getFunction('0x7000').decompile()
"#,
            json!(path),
            json!(arch)
        );
        common::script(&code);
    }
    let code = format!(
        r#"
const b = vlk.open({}, {{raw:{{arch:'x86_64',base:'0x20000000007000',entries:['0x20000000007000','0x20000000007006']}}}});
b.getFunction('0x20000000007000').emulate().returnValue
"#,
        json!(path)
    );
    assert_eq!(common::script(&code), "0x2a");
}
