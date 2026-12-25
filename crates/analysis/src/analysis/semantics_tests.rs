//! Each fixture function runs in the interpreter before and after the passes.
//! Known mismatches are in tests/golden/semantics.txt; bless a fix with
//! `VLK_BLESS=1 cargo test -p vlk-analysis semantics`.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

use super::{lift_function, optimize};
use vlk_eval::eval::trials::{TRIALS, initial_memory, registers, return_bits, setup};
use vlk_eval::eval::{self, Outcome};
use vlk_loader::loader::Function;
use vlk_types::types::CType;

#[test]
fn passes_preserve_behavior() {
    let root = PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."));
    let mut fixtures = Vec::new();
    collect(&root.join("tests/fixtures"), Path::new(""), &mut fixtures);
    fixtures.sort();
    let images: Vec<vlk_program::program::Program> = fixtures
        .iter()
        .map(|fixture| open(&root.join("tests/fixtures").join(fixture)))
        .collect();
    let work: Vec<(usize, &Function)> = images
        .iter()
        .enumerate()
        .flat_map(|(index, image)| {
            image
                .image()
                .functions
                .values()
                .map(move |function| (index, function))
        })
        .collect();

    let next = AtomicUsize::new(0);
    let workers = std::thread::available_parallelism().map_or(4, |count| count.get());
    let checks: Vec<Check> = std::thread::scope(|scope| {
        let handles: Vec<_> = (0..workers)
            .map(|_| {
                scope.spawn(|| {
                    let mut done = Vec::new();
                    while let Some((index, function)) =
                        work.get(next.fetch_add(1, Ordering::Relaxed))
                    {
                        done.push(check(&fixtures[*index], &images[*index], function));
                    }
                    done
                })
            })
            .collect();
        handles
            .into_iter()
            .flat_map(|handle| {
                handle
                    .join()
                    .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
            })
            .collect()
    });

    let (mut checked, mut runs) = (0, 0);
    let mut unknown: BTreeMap<String, usize> = BTreeMap::new();
    let mut mismatches: Vec<String> = Vec::new();
    for result in checks {
        checked += usize::from(result.lifted);
        runs += result.runs;
        for reason in result.unknown {
            *unknown.entry(reason).or_default() += 1;
        }
        mismatches.extend(result.mismatch);
    }
    mismatches.sort();
    let mut actual =
        format!("# {checked} functions, {runs} compared runs\n# runs left unfinished:\n");
    for (reason, count) in &unknown {
        writeln!(actual, "#   {reason}: {count}").expect("writing to a String");
    }
    for line in mismatches {
        actual.push_str(&line);
        actual.push('\n');
    }

    let path = root.join("tests/golden/semantics.txt");
    if std::env::var_os("VLK_BLESS").is_some_and(|value| value == "1") {
        std::fs::write(&path, &actual)
            .unwrap_or_else(|error| panic!("{}: {error}", path.display()));
        return;
    }
    let expected = std::fs::read_to_string(&path).unwrap_or_default();
    if expected != actual {
        let left = root.join("target/expected/tests/golden/semantics.txt");
        std::fs::create_dir_all(left.parent().expect("a directory of expected files"))
            .and_then(|()| std::fs::write(&left, &actual))
            .unwrap_or_else(|error| panic!("{}: {error}", left.display()));
        panic!(
            "behavior changes differ from {}:\n{}",
            path.display(),
            changes(&expected, &actual)
        );
    }
}

fn changes(expected: &str, actual: &str) -> String {
    let functions = |text: &str| -> BTreeMap<String, String> {
        text.lines()
            .filter(|line| !line.starts_with('#'))
            .map(|line| {
                (
                    line.split_whitespace()
                        .take(2)
                        .collect::<Vec<_>>()
                        .join(" "),
                    line.to_owned(),
                )
            })
            .collect()
    };
    let (before, after) = (functions(expected), functions(actual));
    let mut out = String::new();
    for (key, line) in &after {
        if !before.contains_key(key) {
            writeln!(out, "  new: {line}").expect("writing to a String");
        }
    }
    for (key, line) in &before {
        if !after.contains_key(key) {
            writeln!(out, "  no longer differs: {line}").expect("writing to a String");
        }
    }
    if out.is_empty() {
        out.push_str("  the same functions differ; the counts or descriptions changed\n");
    }
    out
}

/// Go and Rust executables are mostly their runtimes, so they are counted apart.
fn group(fixture: &Path) -> &'static str {
    let name = fixture.file_name().unwrap_or_default().to_string_lossy();
    if name.starts_with("go_") {
        "Go"
    } else if name.starts_with("rust_") {
        "Rust"
    } else {
        "C and C++"
    }
}

struct Check {
    lifted: bool,
    runs: usize,
    unknown: Vec<String>,
    mismatch: Option<String>,
}

fn indirect_jumps(
    program: &vlk_program::program::Program,
    function: &Function,
    lifted: &vlk_ir::ir::FunctionIr,
) -> Option<(vlk_ir::ir::FunctionIr, Vec<(u64, u64)>)> {
    use vlk_ir::ir::{Stmt, StmtKind};
    if !lifted.code.blocks.iter().any(|block| {
        matches!(
            block.stmts.last(),
            Some(Stmt {
                kind: StmtKind::Switch { .. },
                ..
            })
        )
    }) {
        return None;
    }
    let size = super::size_of(program.image(), function);
    let targets: rustc_hash::FxHashSet<u64> =
        lifted.code.blocks.iter().map(|block| block.start).collect();
    let Ok(raw) = crate::analysis::lifts::lift(program, function.addr, size, &targets) else {
        return None;
    };
    let extent = function.addr..function.addr.saturating_add(size);
    let tables =
        super::jump_table::recover(&raw, program, extent, &rustc_hash::FxHashSet::default())
            .into_iter()
            .map(|table| table.table)
            .collect();
    let mut indirect = lifted.clone();
    for block in &mut indirect.code.blocks {
        if !matches!(
            block.stmts.last(),
            Some(Stmt {
                kind: StmtKind::Switch { .. },
                ..
            })
        ) {
            continue;
        }
        let Some(original) = raw.iter().find(|other| other.start == block.start) else {
            return None;
        };
        let Some(Stmt {
            kind: StmtKind::BrIndirect { target, .. },
            ..
        }) = original.stmts.last()
        else {
            return None;
        };
        let mut stmts = original.stmts.clone();
        *stmts.last_mut().expect("a jump") = Stmt {
            at: None,
            kind: StmtKind::Switch {
                width: 64,
                index: target.clone(),
                cases: targets
                    .iter()
                    .map(|start| (*start as i64, *start))
                    .collect(),
                default: None,
                open: false,
            },
        };
        block.stmts = stmts;
    }
    Some((indirect, tables))
}

fn check(fixture: &Path, program: &vlk_program::program::Program, function: &Function) -> Check {
    let mut result = Check {
        lifted: false,
        runs: 0,
        unknown: Vec::new(),
        mismatch: None,
    };
    let Ok(lifted) = lift_function(program, function) else {
        return result;
    };
    result.lifted = true;
    let before = lifted.ir.clone();
    let after = optimize(program, lifted, None).unwrap().ir;
    for ir in [&before, &after] {
        let Some(ssa) = crate::ssa::build(ir) else {
            continue;
        };
        let broken = crate::ssa::verify(&ssa).err().or_else(|| {
            (crate::ssa::lower(ssa).render() != ir.render())
                .then(|| "lowering changes the function".to_owned())
        });
        if let Some(reason) = broken {
            result.mismatch = Some(format!("ssa: {reason}"));
            return result;
        }
    }
    let memory = initial_memory(program.image());
    // A switch a jump table became goes where the indirect jump went, with
    // the tables' bytes as the program holds them.
    let indirect = indirect_jumps(program, function, &before);
    if let Some((indirect, tables)) = &indirect {
        let mut seeded = memory.clone();
        for (start, length) in tables {
            for word in (0..length.div_ceil(8)).map(|word| start + word * 8) {
                if let Some(bytes) = program.image().read_vaddr(word, 8) {
                    let bytes = bytes.try_into().expect("8 bytes");
                    seeded.push((
                        word,
                        if program.image().byte_order() == Some(object::Endianness::Big) {
                            u64::from_be_bytes(bytes)
                        } else {
                            u64::from_le_bytes(bytes)
                        },
                    ));
                }
            }
        }
        for trial in 0..TRIALS {
            let registers = registers(program.image(), trial);
            let setup = setup(program.image(), trial, &registers, &seeded);
            let jumped = eval::run(indirect, &setup);
            let switched = eval::run(&before, &setup);
            if !matches!(jumped, Outcome::Unknown(_))
                && !matches!(switched, Outcome::Unknown(_))
                && !same(&jumped, &switched, &before.declaration.ret_type)
            {
                result.mismatch = Some(format!(
                    "{} {} {}: trial {trial}: jump table: {}",
                    fixture.display(),
                    vlk_base::addr::format(function.addr),
                    function.name.as_deref().unwrap_or("-"),
                    describe(&jumped, &switched, &before.declaration.ret_type)
                ));
                return result;
            }
        }
    }
    let structured = vlk_render::render::structure::lower::lower(
        &after,
        &vlk_render::render::structure::structure_best(&after),
    );
    let mut memory = memory;
    memory.extend(constant_reads(program, &before));
    for trial in 0..TRIALS {
        let registers = registers(program.image(), trial);
        let setup = setup(program.image(), trial, &registers, &memory);
        let old = eval::run(&before, &setup);
        let new = eval::run(&after, &setup);
        let shaped = eval::run(&structured, &setup);
        if !matches!(new, Outcome::Unknown(_))
            && !matches!(shaped, Outcome::Unknown(_))
            && !same(&new, &shaped, &after.declaration.ret_type)
        {
            result.mismatch = Some(format!(
                "{} {} {}: trial {trial}: structuring: {}",
                fixture.display(),
                vlk_base::addr::format(function.addr),
                function.name.as_deref().unwrap_or("-"),
                describe(&new, &shaped, &after.declaration.ret_type)
            ));
            break;
        }
        if let (Outcome::Unknown(reason), _) | (_, Outcome::Unknown(reason)) = (&old, &new) {
            result
                .unknown
                .push(format!("{reason} ({})", group(fixture)));
            continue;
        }
        result.runs += 1;
        if !same(&old, &new, &after.declaration.ret_type) {
            result.mismatch = Some(format!(
                "{} {} {}: trial {trial}: {}",
                fixture.display(),
                vlk_base::addr::format(function.addr),
                function.name.as_deref().unwrap_or("-"),
                describe(&old, &new, &after.declaration.ret_type)
            ));
            break;
        }
    }
    result
}

/// The fixed memory that `ir` reads at fixed addresses once its constants propagate, through
/// the frame too, as words: the passes fold such reads to the values the image holds, and
/// the runs before them read the same bytes. An address may itself come from fixed memory.
fn constant_reads(
    program: &vlk_program::program::Program,
    ir: &vlk_ir::ir::FunctionIr,
) -> Vec<(u64, u64)> {
    use vlk_ir::ir::Expr;
    fn loads(expr: &Expr, image: &vlk_loader::loader::Image, found: &mut Vec<u64>) {
        if let Expr::Load { addr, width, .. } = expr
            && let Expr::Const(address, _) = addr.as_ref()
            && crate::lift::constant_data::fixed_load(image, addr, *width, false).is_some()
        {
            found.push(*address);
        }
        for child in vlk_ir::ir::visit::children(expr) {
            loads(child, image, found);
        }
    }
    let image = program.image();
    let mut propagated = ir.clone();
    let mut bytes = BTreeMap::new();
    let mut starts = BTreeSet::new();
    loop {
        // i386 code pushes and pops the address it finds its table from.
        crate::passes::memory::forward_stored_values(&mut propagated);
        crate::ssa::ranges::simplify(&mut propagated);
        let mut found = Vec::new();
        for stmt in propagated.code.blocks.iter().flat_map(|block| &block.stmts) {
            for operand in stmt.operands() {
                loads(operand, image, &mut found);
            }
        }
        if found.is_empty() {
            break;
        }
        for address in found {
            // The data may end before eight bytes, as a table of one 32-bit entry does.
            let data = image.bytes_from(address, 8).unwrap_or_default();
            bytes.extend((address..).zip(data.iter().copied()));
            starts.insert(address);
        }
        crate::lift::constant_data::fold_constant_data(&mut propagated, image);
    }
    let word = |start: u64| {
        let byte = |at| bytes.get(&start.wrapping_add(at)).copied().unwrap_or(0);
        image.value(&[0, 1, 2, 3, 4, 5, 6, 7].map(byte))
    };
    starts
        .into_iter()
        .map(|start| (start, word(start)))
        .collect()
}

fn collect(dir: &Path, relative: &Path, found: &mut Vec<PathBuf>) {
    for entry in std::fs::read_dir(dir).unwrap_or_else(|error| panic!("{}: {error}", dir.display()))
    {
        let path = entry.unwrap_or_else(|error| panic!("{error}")).path();
        let name = relative.join(path.file_name().expect("a directory entry has a name"));
        if path.is_dir() {
            collect(&path, &name, found);
        } else if path.extension().is_none_or(|extension| {
            !matches!(
                extension.to_str(),
                Some("txt" | "pdb" | "vlk-cache" | "tmp")
            )
        }) {
            found.push(name);
        }
    }
}

fn open(path: &std::path::Path) -> vlk_program::program::Program {
    let mut program = vlk_program::program::Program::new(
        crate::lift::load(path).unwrap_or_else(|error| panic!("{error}")),
    );
    super::absorb_jump_table_cases(&mut program, None).expect("no deadline");
    program
}

/// Prints both versions of one function and their runs:
/// `VLK_FIXTURE=arm64.o VLK_FUNCTION=0x0 cargo test --release -p vlk-analysis explain_function -- --ignored --nocapture`
#[test]
#[ignore]
fn explain_function() {
    let root = PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."));
    let fixture = std::env::var("VLK_FIXTURE").expect("set VLK_FIXTURE");
    let addr = std::env::var("VLK_FUNCTION").expect("set VLK_FUNCTION");
    let addr = vlk_base::addr::parse(&addr).expect("VLK_FUNCTION is an address");
    let program = open(&root.join("tests/fixtures").join(fixture));
    let function = program
        .image()
        .functions
        .get(&addr)
        .expect("a function at that address");
    let lifted = lift_function(&program, function).unwrap_or_else(|error| panic!("{error}"));
    let before = lifted.ir.clone();
    let after = optimize(&program, lifted, None).unwrap().ir;
    let structured = vlk_render::render::structure::lower::lower(
        &after,
        &vlk_render::render::structure::structure_best(&after),
    );
    println!(
        "== before\n{}\n== after\n{}\n== structured\n{}",
        before.render(),
        after.render(),
        structured.render()
    );
    let mut memory = initial_memory(program.image());
    memory.extend(constant_reads(&program, &before));
    for trial in 0..TRIALS {
        let registers = registers(program.image(), trial);
        let setup = setup(program.image(), trial, &registers, &memory);
        let old = eval::run(&before, &setup);
        let new = eval::run(&after, &setup);
        println!("  structured {:x?}", eval::run(&structured, &setup));
        let verdict = if matches!(old, Outcome::Unknown(_)) || matches!(new, Outcome::Unknown(_)) {
            "skipped"
        } else if same(&old, &new, &after.declaration.ret_type) {
            "same"
        } else {
            "DIFFERENT"
        };
        println!(
            "trial {trial} {verdict} registers {registers:x?}\n  before {old:x?}\n  after  {new:x?}"
        );
    }
}

/// The same calls in the same order, passing the same arguments as far as
/// both name them: a call whose callee's arity is unknown passes every
/// argument register and then Go's closure, and one the analysis counted passes just those,
/// the closure after the arguments in registers.
fn calls_match(old: &[eval::Call], new: &[eval::Call]) -> bool {
    let passed = |all: &[u64], counted: &[u64]| {
        let equal = |(x, y): (&u64, &u64)| x == y;
        all.iter().zip(counted).all(equal)
            || all.split_last().is_some_and(|(closure, registers)| {
                (0..counted.len().min(registers.len())).any(|at| {
                    counted[at] == *closure
                        && registers[..at] == counted[..at]
                        && registers[at..].iter().zip(&counted[at + 1..]).all(equal)
                })
            })
    };
    old.len() == new.len()
        && old
            .iter()
            .zip(new)
            .all(|(a, b)| a.target == b.target && passed(&a.arguments, &b.arguments))
}

fn same(old: &Outcome, new: &Outcome, ret: &CType) -> bool {
    match (old, new) {
        (
            Outcome::Return {
                value: a,
                calls: ca,
                memory: ma,
            },
            Outcome::Return {
                value: b,
                calls: cb,
                memory: mb,
            },
        ) => {
            let values_match = return_bits(ret).is_none_or(|bits| {
                let mask = if bits >= 64 {
                    u64::MAX
                } else {
                    (1 << bits) - 1
                };
                a & mask == b & mask
            });
            values_match && calls_match(ca, cb) && ma == mb
        }
        (
            Outcome::Trap {
                calls: ca,
                memory: ma,
            },
            Outcome::Trap {
                calls: cb,
                memory: mb,
            },
        ) => calls_match(ca, cb) && ma == mb,
        _ => false,
    }
}

fn describe(old: &Outcome, new: &Outcome, ret: &CType) -> String {
    match (old, new) {
        (
            Outcome::Return {
                value: a,
                calls: ca,
                memory: ma,
            },
            Outcome::Return {
                value: b,
                calls: cb,
                memory: mb,
            },
        ) => {
            if !calls_match(ca, cb) {
                format!("calls differ ({} before, {} after)", ca.len(), cb.len())
            } else if ma != mb {
                "memory differs".to_owned()
            } else {
                format!("returns 0x{b:x} instead of 0x{a:x} ({ret})")
            }
        }
        (Outcome::Trap { .. }, Outcome::Trap { .. }) => {
            "memory or calls differ before the trap".to_owned()
        }
        _ => "one run returns and the other traps".to_owned(),
    }
}
