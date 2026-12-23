use crate::common;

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
        ("ip", "2001:db8::1"),
        ("email", "analyst@example.org"),
        ("windowsPath", "C:\\Windows\\Temp\\bad.exe"),
        ("posixPath", "/usr/local/bin/bad"),
        ("registryKey", "HKLM\\Software\\Bad"),
        ("userAgent", "Mozilla/5.0 (X11; Linux x86_64)"),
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

#[test]
fn elf_pe_and_macho_files_give_the_same_indicators() {
    for file in ["iocs.elf", "iocs.exe", "iocs.macho"] {
        let path = fixtures().join(file);
        let listed = common::script(&format!("vlk.open({path:?}).iocs().indicators"));
        assert_indicator_data(&serde_json::from_str(&listed).expect("the indicators"));
    }
}

#[test]
fn crypto_constant_names_come_from_the_existing_detector() {
    let path = common::fixtures_dir().join("go_probe");
    let result: Value =
        serde_json::from_str(&common::script(&format!("vlk.open({path:?}).iocs()")))
            .expect("the indicators");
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
    let script = format!(
        r#"const b = vlk.open({path:?});
        b.iocs().indicators.filter(i => i.kind === "cryptoConstant").flatMap(i => i.references)
            .filter(r => {{
                const f = b.getFunction(r.function), at = Number(r.address) - Number(f.addr);
                return at < 0 || at >= f.size;
            }})"#
    );
    let outside: Value = serde_json::from_str(&common::script(&script)).expect("the references");
    assert_eq!(outside, json!([]), "a reference is a place in its function");
}
