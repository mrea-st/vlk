use std::io::{self, Write};

use crate::terminal::{Language, Terminal};
use serde_json::json;
use vlk::addr;
use vlk::service::Binary;
use vlk_base::text::visible;

pub(crate) fn print_code(
    out: &mut impl Write,
    binary: &Binary,
    addr: u64,
    requested_name: &str,
    code: &str,
    language: Language,
) -> io::Result<()> {
    let terminal = Terminal::stdout();
    if !terminal.interactive() {
        write!(out, "{code}")?;
        return Ok(());
    }
    let functions = binary.functions();
    let name = functions
        .iter()
        .find(|function| function.addr == addr)
        .and_then(|function| function.name.as_deref())
        .unwrap_or(requested_name);
    let title = match language {
        Language::C => "Pseudo-C",
        Language::Ir => "IR",
        Language::Disassembly => "Disassembly",
    };
    let metadata = format!(
        "{} · {} · {}",
        binary.path().display(),
        binary.image().isa,
        addr::format(addr),
    );
    write!(
        out,
        "{}",
        terminal.block(
            &format!("{title}  {}", visible(name)),
            &metadata,
            code,
            language
        )
    )?;
    Ok(())
}

fn print_functions_terminal(
    out: &mut impl Write,
    binary: &Binary,
    limit: usize,
    terminal: Terminal,
) -> io::Result<()> {
    let image = binary.image();
    let functions = binary.functions();
    print_slices(out, image)?;
    let named = functions
        .iter()
        .filter(|function| function.name.is_some())
        .count();
    writeln!(
        out,
        "{}  {}",
        terminal.heading("Functions"),
        binary.path().display()
    )?;
    writeln!(
        out,
        "{}",
        terminal.muted(&format!(
            "{} · {} · entry {} · {} sections",
            image.format,
            image.isa,
            image.entry.map_or("-".to_owned(), addr::format),
            binary.sections().count(),
        ))
    )?;
    print_unread(out, image)?;
    writeln!(
        out,
        "{}\n",
        terminal.muted(&format!("{} functions · {named} named", functions.len()))
    )?;
    writeln!(
        out,
        "{}",
        terminal.heading(&format!(
            "{:<18} {:>10}  {:<22}  Name",
            "Address", "Size", "Sources",
        ))
    )?;
    for function in functions.iter().take(limit) {
        let sources = function
            .sources
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join(",");
        writeln!(
            out,
            "{} {:>10}  {}  {}",
            terminal.address(&format!("{:<18}", addr::format(function.addr))),
            function
                .size
                .map_or("?".to_owned(), |size| size.to_string()),
            terminal.muted(&format!("{sources:<22}")),
            format_args!(
                "{}{}{}",
                visible(function.name.as_deref().unwrap_or("<unnamed>")),
                library_evidence(function),
                image
                    .module_at(function.addr)
                    .map_or(String::new(), |module| format!(
                        "  [{}]",
                        visible(&module.name)
                    ))
            ),
        )?;
    }
    writeln!(out)?;
    let shown = functions.len().min(limit);
    if shown < functions.len() {
        writeln!(
            out,
            "{}\n",
            terminal.muted(&format!("Showing {shown} of {} functions", functions.len()))
        )?;
    }
    Ok(())
}

fn print_sections_terminal(
    out: &mut impl Write,
    binary: &Binary,
    terminal: Terminal,
) -> io::Result<()> {
    let image = binary.image();
    writeln!(
        out,
        "{}  {}",
        terminal.heading("Sections"),
        binary.path().display()
    )?;
    writeln!(
        out,
        "{}\n",
        terminal.muted(&format!(
            "{} · {} · {} sections",
            image.format,
            image.isa,
            binary.sections().count()
        ))
    )?;
    writeln!(
        out,
        "{}",
        terminal.heading(&format!(
            "{:<18} {:>10} {:>14}  {:<4} Section",
            "Address", "Size", "File", "Exec",
        ))
    )?;
    for section in binary.sections() {
        writeln!(
            out,
            "{} {:>10} {:>14}  {:<4} {}",
            terminal.address(&format!("{:<18}", addr::format(section.vaddr))),
            section.size,
            section.file_offset.map_or("-".to_owned(), addr::format),
            if section.executable { "x" } else { "" },
            visible(&section.name),
        )?;
    }
    writeln!(out)?;
    Ok(())
}

pub(crate) fn print_functions_json(
    out: &mut impl Write,
    binary: &Binary,
    limit: usize,
) -> io::Result<()> {
    let image = binary.image();
    let functions = binary.functions();
    let summary = json!({
        "format": image.format,
        "arch": image.isa,
        "slices": image.slices,
        "sliceOffset": image.slice_offset,
        "container": image.container,
        "entry": image.entry.map(addr::format),
        "sections": binary.sections().count(),
        "functionCount": functions.len(),
        "unresolvedRelocations": image.unresolved_relocations.len(),
        "unread": image
            .unread
            .parts()
            .map(|(part, count, first)| {
                serde_json::json!({"part": part, "count": count, "first": first})
            })
            .collect::<Vec<_>>(),
        "functions": functions.iter().take(limit).collect::<Vec<_>>(),
    });
    writeln!(out, "{summary:#}")?;
    Ok(())
}

pub(crate) fn print_functions(
    out: &mut impl Write,
    binary: &Binary,
    limit: usize,
) -> io::Result<()> {
    let terminal = Terminal::stdout();
    if terminal.interactive() {
        print_functions_terminal(out, binary, limit, terminal)?;
        return Ok(());
    }
    let image = binary.image();
    let functions = binary.functions();
    writeln!(
        out,
        "format: {}, arch: {}, entry: {}, sections: {}, functions: {}, named: {}",
        image.format,
        image.isa,
        image.entry.map_or("-".to_owned(), addr::format),
        binary.sections().count(),
        functions.len(),
        functions.iter().filter(|f| f.name.is_some()).count(),
    )?;
    print_unread(out, image)?;
    print_slices(out, image)?;
    writeln!(out, "{:<14} {:>10} {:<26} sources", "addr", "size", "name")?;
    for function in functions.iter().take(limit) {
        let sources: Vec<String> = function.sources.iter().map(ToString::to_string).collect();
        writeln!(
            out,
            "{:<14} {:>10} {:<26} {}",
            addr::format(function.addr),
            function
                .size
                .map_or("?".to_owned(), |size| size.to_string()),
            visible(function.name.as_deref().unwrap_or("<unnamed>")),
            format_args!("{}{}", sources.join(","), library_evidence(function)),
        )?;
    }
    Ok(())
}

pub(crate) fn print_sections(out: &mut impl Write, binary: &Binary) -> io::Result<()> {
    let terminal = Terminal::stdout();
    if terminal.interactive() {
        print_sections_terminal(out, binary, terminal)?;
        return Ok(());
    }
    writeln!(
        out,
        "{:<16} {:>12} {:>10} {:>12}  exec",
        "section", "addr", "size", "file"
    )?;
    for section in binary.sections() {
        writeln!(
            out,
            "{:<16} 0x{:010x} {:>10} {:>12}  {}",
            visible(&section.name),
            section.vaddr,
            section.size,
            section.file_offset.map_or("-".to_owned(), addr::format),
            if section.executable { "x" } else { "" },
        )?;
    }
    Ok(())
}

/// What the listing lacks.
fn print_unread(out: &mut impl Write, image: &vlk::loader::Image) -> io::Result<()> {
    if !image.unresolved_relocations.is_empty() {
        writeln!(
            out,
            "relocations not applied: {}",
            image.unresolved_relocations.len()
        )?;
    }
    for (part, count, first) in image.unread.parts() {
        writeln!(out, "not read: {part}, {count} ({first})")?;
    }
    Ok(())
}

fn print_slices(out: &mut impl Write, image: &vlk::loader::Image) -> io::Result<()> {
    if !image.slices.is_empty() {
        let names: Vec<&str> = image
            .slices
            .iter()
            .map(|slice| slice.arch.as_str())
            .collect();
        writeln!(
            out,
            "slices: {}, selected offset: {:#x}",
            names.join(", "),
            image.slice_offset
        )?;
    }
    if let Some(container) = &image.container {
        writeln!(
            out,
            "{} member: {} (of {})",
            container.format,
            visible(&container.member),
            container.members.len()
        )?;
        for note in &container.notes {
            writeln!(out, "{note}")?;
        }
    }
    Ok(())
}

pub(crate) fn print_identification(
    out: &mut impl Write,
    binary: &Binary,
    identification: &vlk::service::Identification,
    limit: usize,
) -> io::Result<()> {
    let terminal = Terminal::stdout();
    if terminal.interactive() {
        writeln!(
            out,
            "{}  {}",
            terminal.heading("Identified functions"),
            binary.path().display()
        )?;
        writeln!(
            out,
            "{}\n",
            terminal.muted(&format!(
                "{} · {}",
                binary.image().format,
                binary.image().isa
            ))
        )?;
        writeln!(
            out,
            "{}",
            terminal.heading(&format!(
                "{:<18} {:>10}  Match (current name)",
                "Address", "Size"
            ))
        )?;
    }
    for hit in identification.matches.iter().take(limit) {
        if terminal.interactive() {
            writeln!(
                out,
                "{} {:>10}  {}  (currently: {})",
                terminal.address(&format!("{:<18}", addr::format(hit.addr))),
                hit.size.map_or("?".to_owned(), |size| size.to_string()),
                format_args!(
                    "{} [{}]",
                    visible(&hit.matched),
                    evidence_text(&hit.evidence)
                ),
                visible(hit.current.as_deref().unwrap_or("unnamed")),
            )?;
            continue;
        }
        writeln!(
            out,
            "{:<14} {:>6}  {}  (currently: {})",
            addr::format(hit.addr),
            hit.size.map_or("?".to_owned(), |size| size.to_string()),
            format_args!(
                "{} [{}; exact]",
                visible(&hit.matched),
                hit.evidence
                    .candidates
                    .iter()
                    .map(|candidate| candidate.set.as_str())
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            visible(hit.current.as_deref().unwrap_or("unnamed"))
        )?;
    }
    if terminal.interactive() {
        writeln!(out)?;
    }
    writeln!(
        out,
        "identified {} of {} functions",
        identification.matches.len(),
        binary.functions().len()
    )?;
    if terminal.interactive() {
        writeln!(out)?;
    }
    for (address, evidence) in identification.candidates.iter().take(limit) {
        writeln!(
            out,
            "{}: {}",
            addr::format(*address),
            evidence_text(evidence)
        )?;
    }
    Ok(())
}

fn evidence_text(evidence: &vlk::loader::library::Evidence) -> String {
    let certainty = match evidence.certainty {
        vlk::loader::library::Certainty::Exact => "exact",
        vlk::loader::library::Certainty::Ambiguous => "ambiguous",
        vlk::loader::library::Certainty::Unconfirmed => "unconfirmed",
    };
    let candidates: Vec<_> = evidence
        .candidates
        .iter()
        .map(|candidate| format!("{} ({})", candidate.name, candidate.set))
        .collect();
    format!("{certainty}: {}", candidates.join(", "))
}

fn library_evidence(function: &vlk::loader::Function) -> String {
    function
        .library
        .as_ref()
        .map(|evidence| format!(" [{}]", evidence_text(evidence)))
        .unwrap_or_default()
}
