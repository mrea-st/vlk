use super::listing::reads;
use super::stmt::Assignment;
use std::borrow::Cow;

/// How many characters a line takes that the printer could also break.
pub(super) const WIDTH: usize = 100;

/// What one line of a function's body says.
#[derive(Clone, Debug)]
pub(super) enum Code {
    Text(String),
    /// An assignment, and the comment after it.
    Assignment(Assignment, String),
    /// `for (init; rest`.
    For {
        init: Assignment,
        rest: String,
    },
    Label(u64),
    /// A label of a `switch`.
    Case(String),
}

impl Code {
    pub(super) fn text(&self) -> Cow<'_, str> {
        match self {
            Code::Text(text) => text.into(),
            Code::Assignment(assignment, comment) => {
                format!("{}{comment}", assignment.statement()).into()
            }
            Code::For { init, rest } => format!("for ({}; {rest}", init.clause()).into(),
            Code::Label(address) => format!("L_{address:x}:").into(),
            Code::Case(label) => format!("{label}:").into(),
        }
    }
}

impl From<String> for Code {
    fn from(text: String) -> Self {
        Code::Text(text)
    }
}

impl From<&str> for Code {
    fn from(text: &str) -> Self {
        Code::Text(text.to_owned())
    }
}

impl From<Assignment> for Code {
    fn from(assignment: Assignment) -> Self {
        Code::Assignment(assignment, String::new())
    }
}

/// One line of a function's body, without its indentation.
#[derive(Clone, Debug)]
pub(super) struct Line {
    pub(super) depth: usize,
    pub(super) code: Code,
    /// The instruction the line is read from.
    pub(super) origin: Option<u64>,
    /// The labels it jumps to.
    pub(super) jumps: Vec<u64>,
}

/// Lines of code: a statement, or the body of a function.
#[derive(Clone, Debug, Default)]
pub(super) struct Body {
    pub(super) lines: Vec<Line>,
    /// The calls, by address, that stand in the lines with their comments.
    pub(super) commented: Vec<u64>,
}

impl Body {
    pub(super) fn of(code: impl Into<Code>) -> Self {
        let mut body = Self::default();
        body.line(0, code, None);
        body
    }

    /// The lines of `text`, which indents its own by four spaces.
    pub(super) fn of_text(text: &str) -> Self {
        let mut body = Self::default();
        for line in text.lines() {
            let inner = line.trim_start_matches(' ');
            body.line((line.len() - inner.len()) / 4, inner, None);
        }
        body
    }

    pub(super) fn line(&mut self, depth: usize, code: impl Into<Code>, origin: Option<u64>) {
        self.lines.push(Line {
            depth,
            code: code.into(),
            origin,
            jumps: Vec::new(),
        });
    }

    /// The lines of one statement.
    pub(super) fn statement(&mut self, depth: usize, statement: Body, origin: Option<u64>) {
        self.lines
            .extend(statement.lines.into_iter().map(|line| Line {
                depth: depth + line.depth,
                origin,
                ..line
            }));
    }

    /// `comment` after the first line.
    pub(super) fn with_comment(mut self, comment: &str) -> Self {
        if let Some(first) = self.lines.first_mut()
            && !comment.is_empty()
        {
            match &mut first.code {
                Code::Text(text) => text.push_str(comment),
                Code::Assignment(_, after) => after.push_str(comment),
                _ => unreachable!("a comment after a statement"),
            }
        }
        self
    }

    pub(super) fn append(&mut self, mut other: Body) {
        self.lines.append(&mut other.lines);
        self.commented.append(&mut other.commented);
    }

    pub(super) fn text(&self) -> String {
        let mut text = String::new();
        for line in &self.lines {
            text.extend(std::iter::repeat_n("    ", line.depth));
            text.push_str(&line.code.text());
            text.push('\n');
        }
        text
    }

    pub(super) fn origins(&self) -> Vec<Option<u64>> {
        self.lines.iter().map(|line| line.origin).collect()
    }

    pub(super) fn cost(&self) -> super::cost::Cost {
        super::cost::Cost {
            casts: self
                .lines
                .iter()
                .map(|line| super::cost::casts(&line.code.text()))
                .sum(),
            lines: self.lines.len(),
            jumps: self.jumps(),
        }
    }

    pub(super) fn jumps(&self) -> usize {
        self.lines.iter().map(|line| line.jumps.len()).sum()
    }
}

/// `code`, which ends in a body and its closing brace, with the address each line of the
/// body is read from, in `origins`, as a comment, aligned where they fit.
pub(super) fn with_addresses(code: &str, origins: &[Option<u64>]) -> String {
    let lines: Vec<&str> = code.lines().collect();
    let start = lines.len() - 1 - origins.len();
    let comments: Vec<Option<String>> = (0..lines.len())
        .map(|at| {
            let origin = (*origins.get(at.checked_sub(start)?)?)?;
            Some(format!(" /* 0x{origin:x} */"))
        })
        .collect();
    let column = lines
        .iter()
        .zip(&comments)
        .filter_map(|(line, comment)| Some((line.len(), comment.as_ref()?.len())))
        .filter(|(line, comment)| line + comment <= WIDTH)
        .map(|(line, _)| line)
        .max()
        .unwrap_or(0);
    let mut out = String::with_capacity(code.len());
    for (line, comment) in lines.iter().zip(&comments) {
        out.push_str(line);
        if let Some(comment) = comment {
            if column + comment.len() <= WIDTH {
                out.extend(std::iter::repeat_n(' ', column.saturating_sub(line.len())));
            }
            out.push_str(comment);
        }
        out.push('\n');
    }
    out
}

/// A comment of a project in the code of a function.
#[derive(Clone, Debug)]
pub(super) struct Remark {
    /// How many lines there are from the one it stands above to the end, or more for the first.
    left: usize,
    text: String,
}

/// Each of `comments`, by the address of its instruction, above the first line of `body` read
/// from that, or above the function at `entry` with the address where no line is.
pub(super) fn remarks(
    comments: &[(u64, String)],
    instructions: &[u64],
    entry: u64,
    body: &Body,
) -> Vec<Remark> {
    let mut origins = vec![Some(entry)];
    origins.extend(body.origins());
    let read = reads(&origins, instructions);
    let remark = |(address, text): &(u64, String)| {
        let line = instructions.binary_search(address).ok().and_then(|at| {
            read.iter()
                .position(|read| read.as_ref().is_some_and(|read| read.contains(&at)))
        });
        Remark {
            left: match line {
                None | Some(0) => usize::MAX,
                Some(line) => origins.len() + 1 - line,
            },
            text: match line {
                Some(_) => text.clone(),
                None => format!("0x{address:x}: {text}"),
            },
        }
    };
    let mut remarks: Vec<Remark> = comments.iter().map(remark).collect();
    remarks.sort_by_key(|remark| std::cmp::Reverse(remark.left));
    remarks
}

/// `code`, which ends in a body and its closing brace, with `remarks` above their lines.
pub(super) fn with_remarks(code: &str, remarks: &[Remark]) -> String {
    let count = code.lines().count();
    let mut remarks = remarks.iter().peekable();
    let mut out = String::with_capacity(code.len());
    for (at, line) in code.lines().enumerate() {
        let indent = &line[..line.len() - line.trim_start().len()];
        while let Some(remark) = remarks.next_if(|remark| remark.left >= count - at) {
            let text = remark.text.replace('\n', &format!("\n{indent}   "));
            out.push_str(&format!("{indent}/* {text} */\n"));
        }
        out.push_str(line);
        out.push('\n');
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_remark_stands_above_the_first_line_read_from_its_instruction() {
        let mut body = Body::default();
        body.line(1, "int x;", None);
        body.line(1, "if (a) {", Some(0x14));
        body.line(2, "x = 1;", Some(0x1c));
        body.line(1, "}", None);
        body.line(1, "x = 2;", Some(0x1c));
        let code = format!("int f(int a)\n{{\n{}}}\n", body.text());
        let comments = [
            (0x20, "after"),
            (0x18, "one\ntwo"),
            (0x10, "entry"),
            (0x14, "same"),
            (0x15, "within"),
            (0x1c, "last"),
        ]
        .map(|(at, text)| (at, text.to_owned()));
        let instructions = [0x10, 0x12, 0x14, 0x18, 0x1c, 0x20];
        let placed = remarks(&comments, &instructions, 0x10, &body);
        assert_eq!(
            with_remarks(&code, &placed),
            "/* 0x20: after */\n/* entry */\n/* 0x15: within */\nint f(int a)\n{\n    int x;\n    \
             /* same */\n    if (a) {\n        /* one\n           two */\n        /* last */\n        \
             x = 1;\n    }\n    x = 2;\n}\n"
        );
        assert_eq!(with_remarks(&code, &[]), code);
    }

    #[test]
    fn comments_align_when_they_fit_and_wide_statements_keep_one_space() {
        let wide = "x".repeat(100);
        let mut body = Body::default();
        body.line(1, "return 0;", Some(0));
        body.line(1, "value = 7;", Some(0xffff));
        body.line(0, format!("{wide};"), Some(8));
        body.line(1, "other();", None);
        let code = format!("int f(void) {{\n{}}}\n", body.text());
        let output = with_addresses(&code, &body.origins());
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
        body.statement(1, Body::of_text("{\n    int x;\n}"), Some(4));
        assert_eq!(body.text(), "    {\n        int x;\n    }\n");
        assert!(body.lines.iter().all(|line| line.origin == Some(4)));
    }
}
