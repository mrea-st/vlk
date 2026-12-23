use std::process::Command;

use serde_json::{Value, json};
use vlk::service::Binary;
use vlk::symbolic;

use super::matrix;
use crate::common;

#[test]
#[cfg_attr(not(target_os = "linux"), ignore = "rand reference requires glibc")]
fn random_sequence_matches_native() {
    for architecture in matrix::ARCHITECTURES {
        for optimization in ["O0", "O2"] {
            let path =
                matrix::fixtures().join(format!("{architecture}.{optimization}.runtime.elf"));
            let binary = Binary::open(&path).expect("runtime fixture");
            for seed in [0u32, 1, 42, 0x7fff_ffff, 0x8000_0000, u32::MAX] {
                for count in [1, 2, 31, 64, 127] {
                    let native = Command::new(matrix::fixtures().join("host.runtime.native"))
                        .args([seed.to_string(), count.to_string()])
                        .output()
                        .expect("native random reference");
                    assert!(native.status.success(), "{native:?}");
                    let expected: u32 = String::from_utf8(native.stdout)
                        .expect("reference text")
                        .parse()
                        .expect("reference integer");
                    let report =
                        matrix::run(&binary, "random_values", json!({"arguments":[seed, count]}));
                    assert_eq!(
                        matrix::value(&report),
                        expected,
                        "{architecture} {seed} {count}"
                    );
                }
            }
            let report = matrix::run(&binary, "random_default", json!({}));
            assert_eq!(matrix::value(&report), 1804289383);
        }
    }
}

#[test]
fn clock_and_process_state() {
    for architecture in matrix::ARCHITECTURES {
        for optimization in ["O0", "O2"] {
            let path =
                matrix::fixtures().join(format!("{architecture}.{optimization}.runtime.elf"));
            let binary = Binary::open(&path).expect("runtime fixture");
            for value in [0, 42, u32::MAX as u64, 0x1234_5678_9abc_def0] {
                let report = matrix::run(
                    &binary,
                    "clock_value",
                    json!({"time":format!("0x{value:x}")}),
                );
                assert_eq!(matrix::value(&report), value as u32);
            }
            for (name, expected) in [("signal_values", 7), ("alarm_values", 7)] {
                let report = matrix::run(&binary, name, json!({}));
                assert_eq!(matrix::value(&report), expected);
            }
            for number in [0, 9, 19, 32, 33, 65, u32::MAX] {
                let report = matrix::run(&binary, "signal_number", json!({"arguments":[number]}));
                assert_eq!(report["reason"], "error");
            }
            let report = matrix::run(&binary, "signal_error_handler", json!({}));
            assert_eq!(report["reason"], "error");
            let report = matrix::run(&binary, "clock_pointer", json!({"arguments":[1]}));
            assert_eq!(report["reason"], "error");
        }
    }
}

#[test]
fn anti_analysis_defaults_and_overrides() {
    for architecture in matrix::ARCHITECTURES {
        for optimization in ["O0", "O2"] {
            let path =
                matrix::fixtures().join(format!("{architecture}.{optimization}.runtime.elf"));
            let binary = Binary::open(&path).expect("runtime fixture");
            let once = matrix::run(&binary, "ptrace_once", json!({}));
            assert_eq!(matrix::value(&once), 1);
            let twice = matrix::run(&binary, "ptrace_twice", json!({}));
            assert_eq!(matrix::value(&twice), 3);
            assert!(
                twice["antiAnalysis"]
                    .as_array()
                    .unwrap()
                    .contains(&json!("ptrace(PTRACE_TRACEME)"))
            );
            if matches!(architecture, "x86_64" | "i386" | "aarch64") {
                let raw = matrix::run(&binary, "raw_ptrace_twice", json!({}));
                assert_eq!(matrix::value(&raw), 3);
            }
            let parent = matrix::run(&binary, "parent_process", json!({}));
            assert_eq!(matrix::value(&parent), 1);
            let traced = matrix::run(
                &binary,
                "ptrace_once",
                json!({"antiAnalysis":{"ptraceTracemeSucceeds":false}}),
            );
            assert_eq!(matrix::value(&traced), 0);
            let preload = matrix::run(
                &binary,
                "preload_unset",
                json!({"antiAnalysis":{"preload":"/lib/example.so"}}),
            );
            assert_eq!(matrix::value(&preload), 0);
            let debugger = matrix::run(&binary, "debugger_apis_clear", json!({}));
            assert_eq!(matrix::value(&debugger), 1);
            let debugger = matrix::run(
                &binary,
                "debugger_apis_clear",
                json!({"antiAnalysis":{"debuggerPresent":true}}),
            );
            assert_eq!(matrix::value(&debugger), 0);
            let status = matrix::run(&binary, "status_tracer_clear", json!({}));
            assert_eq!(matrix::value(&status), 1);
            let status = matrix::run(
                &binary,
                "status_tracer_clear",
                json!({"antiAnalysis":{"debuggerPresent":true}}),
            );
            assert_eq!(matrix::value(&status), 0);
            let clock = matrix::run(&binary, "clock_advances", json!({}));
            assert_eq!(matrix::value(&clock), 1);
            assert!(
                clock["antiAnalysis"]
                    .as_array()
                    .unwrap()
                    .contains(&json!("clock_gettime"))
            );
            for name in [
                "sleep_clock",
                "usleep_clock",
                "long_usleep_clock",
                "nanosleep_clock",
            ] {
                let report = matrix::run(&binary, name, json!({}));
                assert_eq!(matrix::value(&report), 1, "{architecture} {name}");
            }
            let invalid = matrix::run(&binary, "invalid_sleep_arguments", json!({}));
            assert_eq!(
                matrix::value(&invalid),
                1,
                "{architecture} invalid sleep arguments"
            );
            let limits = matrix::run(&binary, "resource_limit_state", json!({}));
            assert_eq!(matrix::value(&limits), 1, "{architecture} resource limits");
            let invalid = matrix::run(&binary, "invalid_resource_limit", json!({}));
            assert_eq!(
                matrix::value(&invalid),
                1,
                "{architecture} invalid resource limit"
            );
            let locale = matrix::run(&binary, "locale_c", json!({}));
            assert_eq!(matrix::value(&locale), 1, "{architecture} C locale");
            for name in ["network_client", "network_server"] {
                let network = matrix::run(&binary, name, json!({"socketPeer":{"text":"PONG"}}));
                assert_eq!(matrix::value(&network), 1, "{architecture} {name}");
            }
            let network = matrix::run(
                &binary,
                "network_after_open",
                json!({"files":{"/input":[]},"socketPeer":{"text":"PONG"}}),
            );
            assert_eq!(
                matrix::value(&network),
                1,
                "{architecture} socket and file descriptors"
            );
        }
    }
    let path = matrix::fixtures().join("x86_64.O2.runtime.elf");
    let binary = Binary::open(&path).expect("runtime fixture");
    let trap = matrix::run(&binary, "sigtrap_handler", json!({}));
    assert_eq!(matrix::value(&trap), 1);
}

#[test]
fn symbolic_runtime_state() {
    if !common::solver_available("the runtime searches") {
        return;
    }
    for architecture in ["i386", "x86_64", "aarch64"] {
        for optimization in ["O0", "O2"] {
            let path =
                matrix::fixtures().join(format!("{architecture}.{optimization}.runtime.elf"));
            let binary = Binary::open(&path).expect("runtime fixture");
            for (name, options) in [
                (
                    "random_values",
                    json!({"argumentValues":[1,1],"returns":{"eq":1804289383}}),
                ),
                ("random_repeat", json!({"arguments":[0],"returns":{"eq":1}})),
                ("random_branch", json!({"arguments":[0],"returns":{"eq":1}})),
                ("clock_value", json!({"time":42,"returns":{"eq":42}})),
                ("signal_values", json!({"returns":{"eq":7}})),
                ("alarm_values", json!({"returns":{"eq":7}})),
                ("ptrace_twice", json!({"returns":{"eq":3}})),
                ("parent_process", json!({"returns":{"eq":1}})),
                (
                    "ptrace_once",
                    json!({"antiAnalysis":{"ptraceTracemeSucceeds":false},"returns":{"eq":0}}),
                ),
            ] {
                let parsed: symbolic::Options =
                    serde_json::from_value(options.clone()).expect("search options");
                let report = symbolic::solve(&binary, name, &parsed, None).expect("runtime solve");
                assert!(report.found, "{architecture} {name}: {report:?}");
                let inputs = report.inputs.expect("satisfying inputs");
                let arguments = if parsed.arguments.is_empty() {
                    parsed.argument_values.clone()
                } else {
                    vec![vlk::addr::Word::Text(inputs.arguments[&0].clone())]
                };
                let replay = vlk::emulation::Options {
                    arguments,
                    time: parsed.time,
                    anti_analysis: parsed.anti_analysis.clone(),
                    ..Default::default()
                };
                let actual =
                    vlk::emulation::run(&binary, name, &replay, None).expect("runtime replay");
                let actual: Value = serde_json::to_value(actual).expect("replay JSON");
                let expected = options["returns"]["eq"].as_u64().expect("expected return") as u32;
                assert_eq!(matrix::value(&actual), expected, "{name} {inputs:?}");
            }
        }
    }
}

#[test]
fn modeled_network_and_unsupported_process_state_have_clear_results() {
    for architecture in matrix::ARCHITECTURES {
        for optimization in ["O0", "O2"] {
            let path =
                matrix::fixtures().join(format!("{architecture}.{optimization}.runtime.elf"));
            let binary = Binary::open(&path).expect("runtime fixture");
            let socket = matrix::run(&binary, "network_socket", json!({}));
            assert_eq!(socket["reason"], "return", "{socket}");
            assert_eq!(
                matrix::value(&socket),
                3,
                "{architecture} socket descriptor"
            );
            let overridden = matrix::run(
                &binary,
                "network_socket",
                json!({"callReturns":{"socket":7}}),
            );
            assert_eq!(matrix::value(&overridden), 7, "{overridden}");

            let message = "unsupported prctl operation 38";
            let report = matrix::run(&binary, "process_control", json!({}));
            assert_eq!(report["reason"], "error", "{report}");
            assert!(
                report["error"]
                    .as_str()
                    .expect("diagnostic")
                    .contains(message),
                "{report}"
            );
            let skipped = matrix::run(&binary, "process_control", json!({"skipCalls":true}));
            assert_eq!(skipped["reason"], "return", "{skipped}");
            assert_eq!(matrix::value(&skipped), 0);
            let overridden = matrix::run(
                &binary,
                "process_control",
                json!({"callReturns":{"prctl":7}}),
            );
            assert_eq!(matrix::value(&overridden), 7, "{overridden}");
            if matches!(architecture, "i386" | "x86_64" | "aarch64") {
                let options =
                    serde_json::from_value(json!({"returns":{"eq":0}})).expect("search options");
                let report = symbolic::solve(&binary, "process_control", &options, None)
                    .expect("unsupported process state search");
                assert!(format!("{report:?}").contains(message), "{report:?}");
            }
        }
    }
}
