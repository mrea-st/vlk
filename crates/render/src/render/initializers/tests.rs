use super::{Body, Code, Declaration};
use crate::render::int::{ALL, Form, Int, Printed};
use crate::render::stmt::Assignment;

/// The value of `text`, where that assigns to one name.
fn assignment(text: &str) -> Option<Assignment> {
    let (target, value) = text.split_once(" = ")?;
    target
        .bytes()
        .all(|byte| byte.is_ascii_alphanumeric())
        .then(|| {
            let form = if value.starts_with(|c: char| c.is_ascii_digit()) {
                Form::Number
            } else if value.starts_with('&') {
                Form::Address
            } else {
                Form::Plain
            };
            let value = Printed {
                form,
                ..Printed::new(value.to_owned(), Int::INT, ALL, 0)
            };
            Assignment::plain(target.to_owned(), value)
        })
}

/// The lines of `text`, whose labels are the names of `labels` by their position there.
fn parsed(text: &str, labels: &[&str]) -> Body {
    let label = |name: &str| labels.iter().position(|label| *label == name);
    let mut body = Body::of_text(text);
    for line in &mut body.lines {
        let text = line.code.text().into_owned();
        if let Some((_, target)) = text.split_once("goto ") {
            let target = label(target.trim_end_matches(';')).expect("a label");
            line.jumps = vec![target as u64];
        }
        if let Some(name) = text.strip_suffix(':') {
            line.code = match label(name) {
                Some(label) => Code::Label(label as u64),
                None => Code::Case(name.to_owned()),
            };
        } else if let Some((init, rest)) = text
            .strip_prefix("for (")
            .and_then(|header| header.split_once("; "))
        {
            line.code = Code::For {
                init: assignment(init).expect("an initializer"),
                rest: rest.to_owned(),
            };
        } else if let Some((statement, comment)) = text.split_once(';')
            && let Some(assignment) = assignment(statement)
        {
            line.code = Code::Assignment(assignment, comment.to_owned());
        }
    }
    body
}

fn fold(declarations: &mut String, body: &str) -> String {
    const LABELS: [&str; 4] = ["label", "later", "inner", "loop_body"];
    let mut lines: Vec<_> = declarations
        .lines()
        .map(|line| {
            let text = line.trim().trim_end_matches(';').to_owned();
            if text.contains('=') {
                Declaration::Fixed(format!("{text};"))
            } else {
                let name = text.rsplit([' ', '*']).next().unwrap().to_owned();
                Declaration::Variable { name, text }
            }
        })
        .collect();
    let mut body = parsed(body, &LABELS);
    super::fold(&mut lines, &mut body);
    *declarations = lines.iter().map(Declaration::line).collect();
    let mut text = body.text();
    for (at, label) in LABELS.iter().enumerate() {
        text = text.replace(&format!("L_{at:x}:"), &format!("{label}:"));
    }
    text
}

#[test]
fn unused_constant_assignments_keep_addresses_reads_and_effects() {
    let mut body = parsed(
        "    unused = 0x1000;\n    table = &data;\n    used = 1;\n    keep(&used);\n    effect = call();\n    read = 2;\n    return read;\n",
        &[],
    );
    super::drop_unused_constants(
        &mut body,
        ["unused", "table", "used", "effect", "read"]
            .into_iter()
            .map(str::to_owned),
    );
    let body = body.text();
    assert!(!body.contains("unused"));
    assert!(!body.contains("table"));
    assert!(body.contains("used = 1;"));
    assert!(body.contains("effect = call();"));
    assert!(body.contains("read = 2;"));
}

#[test]
fn additional_return_values_keep_their_initialization() {
    let mut body = parsed(
        "    extra = 0;\n    return 1; /* also returns extra */\n",
        &[],
    );
    let original = body.text();
    super::drop_unused_constants(&mut body, std::iter::once("extra".to_owned()));
    assert_eq!(body.text(), original);
}

#[test]
fn initializers_preserve_order_and_prior_uses() {
    let mut declarations = "    int x;\n    int y;\n    int z;\n".to_owned();
    let body = "    consume(&x);\n    x = 3;\n    y = x;\n    z = z + 1;\n    if (x) {\n        x = 4;\n    }\n";
    let actual = fold(&mut declarations, body);
    assert_eq!(declarations, "    int x;\n    int z;\n");
    assert_eq!(actual, body.replace("    y = x;", "    int y = x;"));
}

#[test]
fn nested_initializers_keep_uses_in_other_scopes_and_following_labels() {
    let body = "    if (flag) {\n        x = 3;\n        consume(x);\n        y = 4;\n    }\n    consume(y);\nlabel:\n    y = 5;\n    z = 6;\n    consume(z);\n";
    let mut declarations = "    int x;\n    int y;\n    int z;\n".to_owned();
    let actual = fold(&mut declarations, body);
    assert_eq!(declarations, "    int y;\n");
    assert_eq!(
        actual,
        body.replace("        x = 3;", "        int x = 3;")
            .replace("    z = 6;", "    int z = 6;")
    );
}

#[test]
fn guards_allow_later_initializers_but_nested_uses_keep_declarations() {
    let body =
        "    if (flag) {\n        consume(&x);\n        return;\n    }\n    x = 3;\n    y = 4;\n";
    let mut declarations = "    int x;\n    int y;\n".to_owned();
    let actual = fold(&mut declarations, body);
    assert_eq!(declarations, "    int x;\n");
    assert_eq!(actual, body.replace("    y = 4;", "    int y = 4;"));
}

#[test]
fn one_variable_is_declared_at_its_assignment_only_when_every_use_stays_in_scope() {
    for (name, declarations, body, folded) in [
        (
            "an initializer of another declaration takes its address",
            "    int x;\n    int *p = &x;\n",
            "    x = 3;\n",
            false,
        ),
        (
            "a jump past the assignment reaches a use",
            "    int x;\n",
            "    if (flag) goto later;\nlabel:\n    x = 3;\nlater:\n    use(x);\n",
            false,
        ),
        (
            "a use follows the block of the assignment",
            "    int x;\n",
            "    if (flag) {\n        x = 3;\n    }\n    use(x);\n",
            false,
        ),
        (
            "an address escapes the block",
            "    int x;\n",
            "    if (flag) {\n        x = 3;\n        save(&x);\n    }\n    use_saved();\n",
            false,
        ),
        (
            "a jump reenters the block at a use",
            "    int x;\n",
            "    if (flag) {\n        x = 3;\n    inner:\n        consume(x);\n    }\n    goto inner;\n",
            false,
        ),
        (
            "a jump reenters a nested block at a use",
            "    int x;\n",
            "    if (flag) {\n        x = 3;\n        if (other) {\n        inner:\n            consume(x);\n        }\n    }\n    goto inner;\n",
            false,
        ),
        (
            "a pointer to it is read after the block",
            "    int x;\n",
            "    if (flag) {\n        x = 3;\n        pointer = &x;\n    }\n    use(*pointer);\n",
            false,
        ),
        (
            "every use is inside the if block",
            "    int x;\n",
            "    if (flag) {\n        x = 3;\n        use(x);\n    }\n",
            true,
        ),
        (
            "every use is inside the while block",
            "    int x;\n",
            "    while (flag) {\n        x = next();\n        use(x);\n    }\n",
            true,
        ),
        (
            "a goto bypasses the assignment",
            "    int x;\n",
            "    if (flag) goto label;\n    x = 3;\nlabel:\n    use(x);\n",
            false,
        ),
        (
            "a case label bypasses the assignment",
            "    int x;\n",
            "    switch (flag) {\n    case 1:\n        x = 3;\n    case 2:\n        use(x);\n    }\n",
            false,
        ),
        (
            "a backward goto stays after the assignment",
            "    int x;\n",
            "    x = 3;\nlabel:\n    use(x);\n    if (flag) goto label;\n",
            true,
        ),
        (
            "a member address through the pointer does not take its address",
            "    struct item *x;\n",
            "    if (flag) {\n        x = object;\n        pointer = &x->field;\n    }\n    use(pointer);\n",
            true,
        ),
        (
            "an output comment follows the assignment",
            "    int x;\n",
            "    x = result; /* also returned by the call */\n    use(x);\n",
            true,
        ),
        (
            "a member has the same name",
            "    int x;\n",
            "    x = item->x;\n    use(x);\n",
            true,
        ),
        (
            "a string before the assignment has the name in it",
            "    int x;\n",
            "    puts(\"x y\");\n    x = 3;\n    use(x);\n",
            true,
        ),
        (
            "every use is inside the for loop",
            "    int x;\n",
            "    for (x = 0; x < n; ++x) {\n        use(x);\n    }\n",
            true,
        ),
        (
            "a use follows the for loop",
            "    int x;\n",
            "    for (x = 0; x < n; ++x) {\n        use(x);\n    }\n    use(x);\n",
            false,
        ),
        (
            "the for initializer reads the variable",
            "    int x;\n",
            "    for (x = x + 1; x < n; ++x) {\n        use(x);\n    }\n",
            false,
        ),
        (
            "a jump enters the for loop",
            "    int x;\n",
            "    if (flag) goto loop_body;\n    for (x = 0; x < n; ++x) {\nloop_body:\n        use(x);\n    }\n",
            false,
        ),
    ] {
        let declaration = declarations
            .lines()
            .next()
            .unwrap()
            .trim()
            .trim_end_matches(';');
        let mut actual_declarations = declarations.to_owned();
        let actual = fold(&mut actual_declarations, body);
        let (expected_declarations, expected) = if folded {
            (
                String::new(),
                body.replacen("x = ", &format!("{declaration} = "), 1),
            )
        } else {
            (declarations.to_owned(), body.to_owned())
        };
        assert_eq!(
            actual_declarations, expected_declarations,
            "{name}: {actual}"
        );
        assert_eq!(actual, expected, "{name}");
    }
}
