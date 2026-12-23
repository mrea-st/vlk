//! Stack pointer adjustments left in the printed body.

use super::lines::{Body, Code};

pub(super) fn drop_unused_adjustments(body: &mut Body, name: &str) {
    let search = super::variables::WordSearch::new(name);
    let adjustment = |code: &Code| {
        matches!(code, Code::Assignment(assignment, _)
            if assignment.target == name
                && matches!(assignment.operator, Some("+" | "-"))
                && assignment.value.is_literal())
    };
    if body
        .lines
        .iter()
        .all(|line| adjustment(&line.code) || !search.contains(&line.code.text()))
    {
        body.lines.retain(|line| !adjustment(&line.code));
    }
}
