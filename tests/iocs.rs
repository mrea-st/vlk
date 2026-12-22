use crate::common;

use std::process::Command;

use serde_json::{Value, json};

fn fixtures() -> &'static std::path::Path {
    static DIRECTORY: std::sync::OnceLock<std::path::PathBuf> = std::sync::OnceLock::new();
    DIRECTORY.get_or_init(|| common::built("make_iocs_fixtures.sh", &[]))
}

fn names(value: &Value) -> Vec<&str> {
    value
        .as_array()
        .expect("indicator array")
        .iter()
        .map(|indicator| indicator["kind"].as_str().expect("indicator kind"))
        .collect()
}

fn assert_indicator_data(value: &Value) {
    let indicators = value.as_array().expect("indicator array");
    let kinds: Vec<_> = names(value);
    for kind in [
        "url",
        "domain",
        "ip",
        "email",
        "windowsPath",
        "posixPath",
        "registryKey",
        "userAgent",
    ] {
        assert!(kinds.contains(&kind), "missing {kind}: {value}");
    }
    for indicator in indicators {
        assert_eq!(
            indicator
                .as_object()
                .expect("indicator object")
                .keys()
                .cloned()
                .collect::<Vec<_>>(),
            ["kind", "references", "sources", "value"]
        );
        assert!(
            indicator["sources"]
                .as_array()
                .expect("source array")
                .iter()
                .any(|source| source == "staticString")
        );
    }
    let urls: Vec<_> = indicators
        .iter()
        .filter(|item| item["kind"] == "url")
        .collect();
    assert!(
        urls.iter()
            .any(|item| item["value"] == "https://bad.example.com/path")
    );
    assert!(
        urls.iter()
            .any(|item| item["value"] == "http://bad.example.org/path")
    );
    assert!(
        urls.iter()
            .any(|item| item["value"] == "ftp://files.example.org/a")
    );
    assert!(
        urls.iter()
            .any(|item| item["value"] == "ws://socket.example.info/")
    );
    assert!(
        urls.iter()
            .any(|item| item["value"] == "wss://socket.example.net/")
    );
    for rejected in [
        "1.2.3.4",
        "1.2.3.999",
        "notes.example.com.txt",
        "Zm9vYmFyMTIzNDU2",
    ] {
        assert!(
            !indicators.iter().any(|item| item["value"] == rejected
                && ["ip", "domain", "email"]
                    .contains(&item["kind"].as_str().expect("indicator kind"))),
            "unexpected classification for {rejected}: {value}"
        );
    }
    assert!(
        indicators.iter().any(|item| {
            item["kind"] == "domain"
                && item["value"] == "example.com"
                && item["sources"]
                    .as_array()
                    .expect("source array")
                    .contains(&json!("decodedString"))
        }),
        "decoded string source was not retained: {value}"
    );
    for (kind, expected) in [
        ("url", "https://bad.example.com/path"),
        ("domain", "example.com"),
        ("ip", "8.8.8.8"),
        ("email", "analyst@example.org"),
        ("windowsPath", "C:\\Windows\\Temp\\bad.exe"),
        ("posixPath", "/usr/local/bin/bad"),
        ("registryKey", "HKLM\\Software\\Bad"),
        ("userAgent", "Mozilla/5.0 (X11; Linux x86_64"),
    ] {
        assert!(
            indicators.iter().any(|item| {
                item["kind"] == kind
                    && item["value"] == expected
                    && !item["references"]
                        .as_array()
                        .expect("reference array")
                        .is_empty()
            }),
            "missing reference for {kind} {expected}: {value}"
        );
    }
}

fn parse_script_result(code: &str) -> Value {
    let outcome = vlk::script::Engine::new()
        .expect("create script engine")
        .run(code, None);
    assert!(outcome.error.is_none(), "{:?}", outcome.error);
    serde_json::from_str(&outcome.output).expect("JSON script result")
}

#[test]
fn elf_and_pe_match_in_cli_and_javascript() {
    let directory = fixtures();
    for file in ["iocs.elf", "iocs.exe", "iocs.macho"] {
        let path = directory.join(file);
        let cli = Command::new(env!("CARGO_BIN_EXE_vlk"))
            .arg("--iocs")
            .arg("--json")
            .arg(&path)
            .output()
            .expect("run IOC CLI");
        assert!(cli.status.success(), "{cli:?}");
        let cli: Value = serde_json::from_slice(&cli.stdout).expect("JSON CLI output");
        assert_indicator_data(&cli);
        let javascript_result = json!({"indicators": cli.clone()});
        let code = format!("JSON.stringify(vlk.open({path:?}).iocs())");
        let javascript = parse_script_result(&code);
        assert_eq!(javascript, javascript_result);
        let short_code =
            format!("JSON.stringify(vlk.open({path:?}).iocs().indicators.slice(0, 2))");
        let short_result = parse_script_result(&short_code);
        let expected_short = Value::Array(cli.as_array().unwrap()[..2].to_vec());
        assert_eq!(short_result, expected_short);

        let text = Command::new(env!("CARGO_BIN_EXE_vlk"))
            .arg("--iocs")
            .arg(&path)
            .output()
            .expect("run text CLI");
        assert!(text.status.success());
        let text = String::from_utf8(text.stdout).expect("UTF-8 text output");
        assert!(text.contains("url\n") && text.contains("https://bad.example.com/path"));
    }
}

#[test]
fn crypto_constant_names_come_from_the_existing_detector() {
    let path = common::fixtures_dir().join("go_probe");
    let result = parse_script_result(&format!("JSON.stringify(vlk.open({path:?}).iocs())"));
    assert!(
        result["indicators"]
            .as_array()
            .expect("indicator array")
            .iter()
            .any(|item| {
                item["kind"] == "cryptoConstant"
                    && item["value"] == "chacha_salsa_constants"
                    && item["sources"]
                        .as_array()
                        .expect("source array")
                        .contains(&json!("staticConstant"))
                    && !item["references"]
                        .as_array()
                        .expect("reference array")
                        .is_empty()
            }),
        "crypto constant was not retained: {result}"
    );
}
