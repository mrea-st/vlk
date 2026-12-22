//! Every printed goto sorted by the control-flow shape that leaves it;
//! `VLK_FIXTURES` selects a comma-separated subset of the fixtures with
//! recorded gotos.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use vlk::render::structure::classify::{Cause, printed_causes};
use vlk::service::Binary;

#[test]
#[ignore]
fn goto_causes() {
    let root = crate::common::root();
    let selected = std::env::var("VLK_FIXTURES");
    let fixtures = selected.clone().unwrap_or_else(|_| {
        let path = root.join("tests/golden/readability.txt");
        let text = std::fs::read_to_string(&path).expect("recorded fixture readability");
        let mut fixtures = Vec::new();
        for line in text.lines() {
            if line.starts_with('#') || line.contains(", 0 gotos,") {
                continue;
            }
            if let Some((fixture, _)) = line.split_once(": ") {
                fixtures.push(fixture);
            }
        }
        fixtures.join(",")
    });
    let examples: usize = std::env::var("VLK_EXAMPLES")
        .ok()
        .and_then(|count| count.parse().ok())
        .unwrap_or(3);
    let mut table: BTreeMap<Cause, BTreeMap<String, usize>> = BTreeMap::new();
    // Per cause, one goto of each function: its size, fixture, function,
    // target and text.
    type Example = (usize, String, String, u64, std::rc::Rc<String>);
    let mut found: BTreeMap<Cause, Vec<Example>> = BTreeMap::new();
    let mut report = String::new();
    let mut every = String::new();
    let mut texts = String::new();
    for fixture in fixtures.split(',') {
        let mut binary = Binary::open(&root.join("tests/fixtures").join(fixture))
            .unwrap_or_else(|error| panic!("{error}"));
        let addresses: Vec<u64> = binary.image().functions.keys().copied().collect();
        let (mut lines, mut printed) = (0, 0);
        let mut heaviest: Vec<(usize, String)> = Vec::new();
        for addr in addresses {
            let Ok((text, classified)) = printed_causes(|| binary.decompile(addr, None, None))
            else {
                continue;
            };
            lines += text.lines().count();
            let gotos = text.matches("goto ").count();
            printed += gotos;
            let name = binary
                .function(addr)
                .ok()
                .and_then(|function| function.name.clone())
                .unwrap_or_else(|| format!("{addr:#x}"));
            if gotos > 0 {
                write!(texts, "==== {fixture} {name}\n{text}\n").expect("writing to a String");
                heaviest.push((gotos, format!("{name} ({} lines)", text.lines().count())));
            }
            let text = std::rc::Rc::new(text);
            let mut seen = BTreeSet::new();
            for (cause, target) in classified {
                writeln!(
                    every,
                    "{fixture} {name} {} lines -> L_{target:x}: {cause:?}",
                    text.lines().count()
                )
                .expect("writing to a String");
                *table
                    .entry(cause)
                    .or_default()
                    .entry(fixture.to_owned())
                    .or_default() += 1;
                if seen.insert(cause) {
                    found.entry(cause).or_default().push((
                        text.len(),
                        fixture.to_owned(),
                        name.clone(),
                        target,
                        text.clone(),
                    ));
                }
            }
        }
        heaviest.sort_by(|a, b| b.cmp(a));
        writeln!(
            report,
            "{fixture}: {lines} lines, {printed} gotos printed; most in"
        )
        .expect("writing to a String");
        for (gotos, name) in heaviest.iter().take(8) {
            writeln!(report, "    {gotos} {name}").expect("writing to a String");
        }
        eprintln!("{fixture}: {printed} printed gotos classified");
    }
    // The shortest functions show each cause most plainly.
    for (cause, list) in &mut found {
        list.sort_by_key(|example| example.0);
        writeln!(report, "{} in {} functions:", cause.describe(), list.len())
            .expect("writing to a String");
        for (_, fixture, name, target, text) in list.iter().take(examples) {
            writeln!(report, "  {fixture} {name} -> L_{target:x}").expect("writing to a String");
            if let Ok(dir) = std::env::var("VLK_DUMP") {
                let path = std::path::Path::new(&dir).join(format!("{cause:?}.txt").to_lowercase());
                let mut file = std::fs::OpenOptions::new()
                    .create(true)
                    .append(true)
                    .open(path)
                    .expect("a dump file");
                std::io::Write::write_all(
                    &mut file,
                    format!("==== {fixture} {name} -> L_{target:x}\n{text}\n").as_bytes(),
                )
                .expect("writing the dump");
            }
        }
    }
    if let Ok(dir) = std::env::var("VLK_DUMP") {
        std::fs::write(std::path::Path::new(&dir).join("all.txt"), &every)
            .expect("writing the list");
        std::fs::write(std::path::Path::new(&dir).join("gotos.c"), &texts)
            .expect("writing the code");
    }
    println!("{report}");
    let names: Vec<&str> = fixtures.split(',').collect();
    println!("cause | {} | total", names.join(" | "));
    for (cause, counts) in &table {
        let row: Vec<String> = names
            .iter()
            .map(|name| counts.get(*name).copied().unwrap_or(0).to_string())
            .collect();
        println!(
            "{} | {} | {}",
            cause.describe(),
            row.join(" | "),
            counts.values().sum::<usize>()
        );
    }
    let mut summary = String::from(
        "# Every printed goto, counted once by the first matching control-flow shape.\n\
         # Reproduce: cargo test --release --test suite golden::goto_causes -- --ignored --nocapture\n\
         # Includes named, stripped, x86-64, AArch64 and ARM fixtures.\n\
         # These are structural classifications, not recovered source constructs.\n\
         shape | Rust | Go | C/C++ | total\n",
    );
    for (cause, counts) in &table {
        let mut groups = [0; 3];
        for (fixture, count) in counts {
            let name = fixture.rsplit('/').next().unwrap_or(fixture);
            let group = if name.starts_with("rust_") {
                0
            } else if name.starts_with("go_") {
                1
            } else {
                2
            };
            groups[group] += count;
        }
        writeln!(
            summary,
            "{} | {} | {} | {} | {}",
            cause.describe(),
            groups[0],
            groups[1],
            groups[2],
            groups.iter().sum::<usize>()
        )
        .expect("writing to a String");
    }
    summary.push_str("\n# One example per shape: fixture, function, destination.\n");
    for (cause, examples) in &found {
        if let Some((_, fixture, name, target, _)) = examples.first() {
            writeln!(
                summary,
                "{}: {fixture} {name} -> L_{target:x}",
                cause.describe()
            )
            .expect("writing to a String");
        }
    }
    println!("{summary}");
    if let Ok(dir) = std::env::var("VLK_DUMP") {
        std::fs::write(std::path::Path::new(&dir).join("report.txt"), &summary)
            .expect("writing the counts and examples");
    }
    if selected.is_err() && std::env::var("VLK_BLESS").as_deref() == Ok("1") {
        std::fs::write(root.join("tests/golden/goto_shapes.txt"), &summary)
            .expect("writing the recorded counts and examples");
    }
}
