/// One line of a function's body, without its indentation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Line {
    pub(super) depth: usize,
    pub(super) text: String,
    /// The instruction the line is read from.
    pub(super) origin: Option<u64>,
}

/// The body of a function as printed.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct Body {
    pub(super) lines: Vec<Line>,
    /// The calls, by address, that stand in the lines with their comments.
    pub(super) commented: Vec<u64>,
}

impl Body {
    pub(super) fn line(&mut self, depth: usize, text: impl Into<String>, origin: Option<u64>) {
        self.lines.push(Line {
            depth,
            text: text.into(),
            origin,
        });
    }

    /// The lines of one statement, which indents its own by four spaces.
    pub(super) fn statement(&mut self, depth: usize, text: &str, origin: Option<u64>) {
        for line in text.lines() {
            let inner = line.trim_start_matches(' ');
            self.line(depth + (line.len() - inner.len()) / 4, inner, origin);
        }
    }

    pub(super) fn append(&mut self, mut other: Body) {
        self.lines.append(&mut other.lines);
        self.commented.append(&mut other.commented);
    }

    pub(super) fn text(&self) -> String {
        let mut text = String::new();
        for line in &self.lines {
            text.extend(std::iter::repeat_n("    ", line.depth));
            text.push_str(&line.text);
            text.push('\n');
        }
        text
    }

    pub(super) fn casts(&self) -> usize {
        self.lines
            .iter()
            .map(|line| super::cost::casts(&line.text))
            .sum()
    }

    pub(super) fn gotos(&self) -> usize {
        self.lines
            .iter()
            .map(|line| line.text.matches("goto ").count())
            .sum()
    }

    #[cfg(test)]
    pub(super) fn parsed(text: &str) -> Self {
        let mut body = Self::default();
        body.statement(0, text, None);
        body
    }
}

/// `code`, which ends in `body` and its closing brace, with the address each
/// line of the body is read from as a comment, aligned where they fit.
pub(super) fn with_addresses(code: &str, body: &Body) -> String {
    const LIMIT: usize = 100;
    let lines: Vec<&str> = code.lines().collect();
    let start = lines.len() - 1 - body.lines.len();
    let comments: Vec<Option<String>> = (0..lines.len())
        .map(|at| {
            let line = body.lines.get(at.checked_sub(start)?)?;
            line.origin.map(|origin| format!(" /* 0x{origin:x} */"))
        })
        .collect();
    let column = lines
        .iter()
        .zip(&comments)
        .filter_map(|(line, comment)| Some((line.len(), comment.as_ref()?.len())))
        .filter(|(line, comment)| line + comment <= LIMIT)
        .map(|(line, _)| line)
        .max()
        .unwrap_or(0);
    let mut out = String::with_capacity(code.len());
    for (line, comment) in lines.iter().zip(&comments) {
        out.push_str(line);
        if let Some(comment) = comment {
            if column + comment.len() <= LIMIT {
                out.extend(std::iter::repeat_n(' ', column.saturating_sub(line.len())));
            }
            out.push_str(comment);
        }
        out.push('\n');
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn comments_align_when_they_fit_and_wide_statements_keep_one_space() {
        let wide = "x".repeat(100);
        let mut body = Body::default();
        body.line(1, "return 0;", Some(0));
        body.line(1, "value = 7;", Some(0xffff));
        body.line(0, format!("{wide};"), Some(8));
        body.line(1, "other();", None);
        let code = format!("int f(void) {{\n{}}}\n", body.text());
        let output = with_addresses(&code, &body);
        let lines: Vec<_> = output.lines().collect();
        assert_eq!(lines[0], "int f(void) {");
        assert_eq!(lines[1].find("/*"), lines[2].find("/*"));
        assert_eq!(lines[1], "    return 0;  /* 0x0 */");
        assert_eq!(lines[3], format!("{wide}; /* 0x8 */"));
        assert_eq!(lines[4], "    other();");
        assert_eq!(lines[5], "}");
    }

    #[test]
    fn a_statement_of_several_lines_keeps_its_own_indentation() {
        let mut body = Body::default();
        body.statement(1, "{\n    int x;\n}", Some(4));
        assert_eq!(body.text(), "    {\n        int x;\n    }\n");
        assert!(body.lines.iter().all(|line| line.origin == Some(4)));
    }
}
