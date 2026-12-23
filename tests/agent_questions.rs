//! Questions an agent asks about a binary, each answered by one MCP tool
//! call against a program whose answers are known.

use crate::common;

use serde_json::{Value, json};

const PROGRAM: &str = r#"
int puts(const char *);
int strcmp(const char *, const char *);

__attribute__((noinline)) int report(const char *message, int code) {
    puts(message);
    return code;
}

__attribute__((noinline)) int check_password(const char *given) {
    if (strcmp(given, "hunter2") != 0)
        return report("bad password", 3);
    return report("welcome back", 0);
}

__attribute__((noinline)) int checksum(const unsigned char *data, int length) {
    int total = 0;
    for (int i = 0; i < length; i++)
        total = total * 31 + data[i];
    return total;
}

__attribute__((noinline)) int dispatch(int argc, char **argv) {
    if (argc < 2)
        return report("usage: tool PASSWORD", 2);
    return check_password(argv[1]) + checksum((const unsigned char *)argv[1], 4);
}

int main(int argc, char **argv) { return dispatch(argc, argv); }
"#;

#[test]
fn each_question_is_answered_correctly_in_one_call() {
    let path = common::compiler::object_file(
        "agent-questions",
        &["--target=x86_64-unknown-linux-gnu", "-O1", "-fno-pic"],
        PROGRAM,
    );
    let Some(path) = path else { return };
    let path = &*path;
    let open = format!("const b = vlk.open({path:?});");
    let questions = [
        // Which function prints "bad password"?
        format!(
            "{open} b.strings({{contains: 'bad password'}}).strings.flatMap(s => s.xrefs).map(x => b.getFunction(x.function).name)"
        ),
        // Who calls report, and with which messages and codes?
        format!(
            "{open} b.callSites('report').sites.map(s => [s.name, s.args[0].values.map(v => v.string), s.args[1].values.map(v => v.value)]).sort()"
        ),
        // Which functions does dispatch call?
        format!("{open} b.callees('dispatch').functions.map(f => f.name).sort()"),
        // How does main reach report through check_password?
        format!(
            "{open} [b.callPath('main', 'check_password').path, b.callPath('check_password', 'report').path].map(p => p.map(a => b.getFunction(a).name))"
        ),
        // What does checksum compute? Decompile it.
        format!("{open} b.getFunction('checksum').decompile()"),
        // Is everything in check_password accounted for, and is its signature recovered?
        format!(
            "{open} (s => [s.status, s.signatureSource, s.signature.params.length])(b.getFunction('check_password').summary())"
        ),
        // Which string does check_password compare its argument with?
        format!("{open} b.callSites('strcmp').sites.map(s => [s.name, s.args[1].string])"),
    ];
    let requests: Vec<Value> = questions
        .iter()
        .enumerate()
        .map(|(id, code)| {
            common::tool_call(
                id,
                "vlk_run_script",
                &json!({"code": code, "timeout_ms": 120000}),
            )
        })
        .collect();
    let answers: Vec<Value> = common::mcp(&requests)
        .iter()
        .map(|answer| {
            let text = common::tool_text(answer);
            serde_json::from_str(text).unwrap_or_else(|_| Value::String(text.to_owned()))
        })
        .collect();
    assert_eq!(answers[0], json!(["check_password"]));
    assert_eq!(
        answers[1],
        json!([
            [
                "check_password",
                ["bad password", "welcome back"],
                ["0x0", "0x3"]
            ],
            ["dispatch", ["usage: tool PASSWORD"], ["0x2"]]
        ])
    );
    assert_eq!(answers[2], json!(["check_password", "checksum", "report"]));
    assert_eq!(
        answers[3],
        json!([
            ["main", "dispatch", "check_password"],
            ["check_password", "report"]
        ])
    );
    let checksum = answers[4].as_str().expect("C text");
    assert!(!checksum.contains("unsupported"), "{checksum}");
    let expected = b"pass".iter().fold(0i32, |total, byte| {
        total.wrapping_mul(31).wrapping_add(i32::from(*byte))
    });
    common::compiler::run_c(
        "agent-questions-checksum",
        &format!(
            "{checksum}\nint main(void) {{ return (int)checksum((uint8_t *)\"pass\", 4) != {expected}; }}\n"
        ),
    );
    assert_eq!(answers[5], json!(["complete", "recovered", 1]));
    assert_eq!(answers[6], json!([["check_password", "hunter2"]]));
}
