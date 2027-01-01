//! Each fixture function runs in the interpreter before and after the passes.
//! Known mismatches, and the functions that pass a register vlk finds unset on entry, are in
//! tests/golden/semantics.txt; bless a fix with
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
    let checks = of_every_function(check);
    let (mut checked, mut runs) = (0, 0);
    let mut unknown: BTreeMap<String, usize> = BTreeMap::new();
    let mut mismatches: Vec<String> = Vec::new();
    for result in checks {
        checked += usize::from(result.lifted);
        runs += result.runs;
        for reason in result.unknown {
            *unknown.entry(reason).or_default() += 1;
        }
        mismatches.extend(result.mismatch.or(result.passes_unset));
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
    passes_unset: Option<String>,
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
        let original = raw.iter().find(|other| other.start == block.start)?;
        let Some(Stmt {
            kind: StmtKind::BrIndirect { target, .. },
            ..
        }) = original.stmts.last()
        else {
            return None;
        };
        let mut stmts = original.stmts.clone();
        *stmts.last_mut().expect("a jump") = Stmt::from(StmtKind::Switch {
            width: 64,
            index: target.clone(),
            cases: targets
                .iter()
                .map(|start| (*start as i64, *start))
                .collect(),
            default: None,
            open: false,
        });
        block.stmts = stmts;
    }
    Some((indirect, tables))
}

/// Gives the calls of `before` the convention that the type declared for their pointer names,
/// which no code tells. What they were lifted to pass is in the registers of another.
fn name_conventions(before: &mut vlk_ir::ir::FunctionIr, after: &vlk_ir::ir::FunctionIr) {
    use vlk_types::types::Convention;
    for stmt in (before.code.blocks.iter_mut()).flat_map(|block| &mut block.stmts) {
        let declared = stmt.at.and_then(|at| after.calls.pointer_calls.get(&at));
        if let Some(CType::Function {
            convention: named @ (Convention::SysV | Convention::Win64),
            ..
        }) = declared
            && let Some(call) = stmt.call_mut()
            && call.convention != *named
        {
            call.convention = *named;
            call.args = None;
        }
    }
}

/// Gives the messages of `before` the arguments that `after` finds for them where a selector
/// or a declared method tells: those in the registers of another place, or on the stack.
fn place_messages(
    program: &vlk_program::program::Program,
    before: &mut vlk_ir::ir::FunctionIr,
    after: &vlk_ir::ir::FunctionIr,
) {
    use vlk_ir::ir::{BinOp, Expr};
    let sp = vlk_arch::arch::stack_pointer(after.isa);
    let calls = after.code.blocks.iter().flat_map(|block| &block.stmts);
    let passed: BTreeMap<u64, usize> = calls
        .filter_map(|stmt| Some((stmt.at?, stmt.call()?.args.as_ref()?.len())))
        .collect();
    for stmt in (before.code.blocks.iter_mut()).flat_map(|block| &mut block.stmts) {
        let Some(at) = stmt.at else {
            continue;
        };
        let Some(call) = stmt.call_mut() else {
            continue;
        };
        let Some(message) = call.message else {
            continue;
        };
        if let Some(CType::Function { params, .. }) = after.calls.pointer_calls.get(&at) {
            // The registers of a structure are not told by its type alone.
            if passed.get(&at) == Some(&params.len()) {
                let mut integers = call.convention.arguments().iter();
                let mut floats = call.convention.float_arguments().iter();
                let args = params.iter().map(|ty| {
                    let float = ty.precision().is_some();
                    let registers = if float { &mut floats } else { &mut integers };
                    Some(Expr::reg(*registers.next()?, 64))
                });
                call.args = args.collect();
            }
        } else if call.args.is_none()
            && call.convention.further_on_stack()
            && let Some(named) = crate::lift::messages::arguments(program.image(), message)
            && let Some(further) = (passed.get(&at)).and_then(|count| count.checked_sub(named))
            && further > 0
        {
            let registers = call.convention.arguments().iter().take(named);
            let stacked = (0..further as u64).map(|word| {
                Expr::load(
                    Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(8 * word)),
                    8,
                )
            });
            let registers = registers.map(|register| Expr::reg(*register, 64));
            call.args = Some(registers.chain(stacked).collect());
        }
    }
}

fn check(fixture: &Path, program: &vlk_program::program::Program, function: &Function) -> Check {
    let mut result = Check {
        lifted: false,
        runs: 0,
        unknown: Vec::new(),
        passes_unset: None,
        mismatch: None,
    };
    let Ok(lifted) = lift_function(program, function) else {
        return result;
    };
    result.lifted = true;
    let mut before = lifted.ir.clone();
    let after = optimize(program, lifted, None).unwrap().ir;
    name_conventions(&mut before, &after);
    place_messages(program, &mut before, &after);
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
            if passes_unset(&after, (&old, &new), &setup) {
                result.passes_unset = Some(format!(
                    "{} {} {}: passes a register unset on entry",
                    fixture.display(),
                    vlk_base::addr::format(function.addr),
                    function.name.as_deref().unwrap_or("-"),
                ));
                continue;
            }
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

#[test]
fn only_an_argument_may_differ_by_a_register_unset_on_entry() {
    use vlk_ir::ir::{Block, Call, Cond, Expr, FunctionIr, Operation, RegRef, Stmt, StmtKind};
    const RBX: vlk_arch::arch::RegisterIndex = 3;
    const RSI: vlk_arch::arch::RegisterIndex = 6;
    const RDI: vlk_arch::arch::RegisterIndex = 7;
    let isa = vlk_base::target::Isa::X86_64;
    let convention = vlk_types::types::Convention::SysV;
    let reg = |index| Expr::reg(index, 64);
    let call = |args: &[vlk_arch::arch::RegisterIndex]| {
        let args = args.iter().map(|index| reg(*index)).collect();
        Stmt::from(StmtKind::Call(Box::new(Call {
            args: Some(args),
            ..Call::to(0x1000, convention)
        })))
    };
    let zero = || Stmt::ret(Expr::number(0));
    let passes = vec![call(&[RDI, RSI]), zero()];
    let returns = vec![Stmt::ret(reg(RSI))];
    let stores = vec![Stmt::store(reg(RDI), reg(RSI), 8), zero()];
    let both = vec![
        Stmt::assign(RegRef::new(RBX, 64), reg(RSI)),
        call(&[RDI, RSI]),
        Stmt::ret(reg(RBX)),
    ];
    let branches = vec![Stmt::brif(Cond::Eq, reg(RSI), Expr::number(0), 0x20)];
    for (name, stmts, allowed) in [
        ("passes", passes, true),
        ("returns", returns, false),
        ("stores", stores, false),
        ("passes and returns", both, false),
        ("branches", branches, false),
    ] {
        let mut before = FunctionIr::single_block(isa, stmts);
        before.declaration.convention = convention;
        if name == "branches" {
            before.code.blocks.extend([
                Block {
                    start: 0x10,
                    stmts: vec![call(&[RDI, RSI]), zero()],
                },
                Block {
                    start: 0x20,
                    stmts: vec![zero()],
                },
            ]);
        }
        let mut after = before.clone();
        let nothing = Expr::apply(Operation::Undefined, Vec::new());
        let unset = Stmt::assign(RegRef::new(RSI, 64), nothing);
        after.code.blocks[0].stmts.insert(0, unset);
        let entered = [(RDI, 0x8000), (RSI, 0x1234_5678)];
        let setup = eval::Setup {
            seed: 0,
            convention: eval::Convention {
                arguments: convention.arguments(),
                clobbered: convention.clobbered(),
            },
            registers: &entered,
            memory: &[],
            step_limit: 100,
        };
        let [old, new] = [&before, &after].map(|ir| eval::run(ir, &setup));
        assert!(!same(&old, &new, &after.declaration.ret_type), "{name}");
        assert_eq!(
            passes_unset(&after, (&old, &new), &setup),
            allowed,
            "{name}"
        );
        let mut parameter = after.clone();
        parameter.declaration.params = vec![vlk_types::types::Param::new(RSI, "a1", CType::I64)];
        assert!(!passes_unset(&parameter, (&old, &new), &setup), "{name}");
    }
}

/// Prints both versions of one function and their runs:
/// `VLK_FIXTURE=arm64.o VLK_FUNCTION=0x0 cargo test --profile release-test -p vlk-analysis explain_function -- --ignored --nocapture`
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
    let mut before = lifted.ir.clone();
    let after = optimize(&program, lifted, None).unwrap().ir;
    name_conventions(&mut before, &after);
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
/// argument register and then Go's closure or the address of a result in memory, and one the
/// analysis counted passes just those, and it after the arguments in registers.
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

/// Whether the runs before and after the passes differ in nothing but arguments, and in those
/// only because `after` passes the undefined value for what a register that is no parameter
/// held on entry: with the registers in their places again it runs as before.
fn passes_unset(
    after: &vlk_ir::ir::FunctionIr,
    (old, new): (&Outcome, &Outcome),
    setup: &eval::Setup<'_>,
) -> bool {
    use vlk_ir::ir::{Expr, Operation, StmtKind};
    let bare = |outcome: &Outcome| {
        let mut outcome = outcome.clone();
        if let Outcome::Return { calls, .. } | Outcome::Trap { calls, .. } = &mut outcome {
            for call in calls {
                call.arguments.clear();
            }
        }
        outcome
    };
    let ret = &after.declaration.ret_type;
    if !same(&bare(old), &bare(new), ret) {
        return false;
    }
    let undefined = |value: &Expr| {
        matches!(
            value,
            Expr::Apply {
                op: Operation::Undefined,
                ..
            }
        )
    };
    let params = &after.declaration.params;
    let registers = after.declaration.convention.arguments();
    let unset = |register| !params.iter().any(|param| param.index == register);
    let mut restored = after.clone();
    for stmt in &mut restored.code.blocks[0].stmts {
        if stmt.at.is_none()
            && let StmtKind::Assign { dest, value } = &mut stmt.kind
            && undefined(value)
        {
            let register = after.code.variable_registers.get(&dest.index);
            let register = register.copied().unwrap_or(dest.index);
            if registers.contains(&register) && unset(register) {
                *value = Expr::reg(register, 64);
            }
        }
    }
    for stmt in restored
        .code
        .blocks
        .iter_mut()
        .flat_map(|block| &mut block.stmts)
    {
        let StmtKind::Call(call) = &mut stmt.kind else {
            continue;
        };
        for (arg, register) in call.args.iter_mut().flatten().zip(registers) {
            if undefined(arg) && unset(*register) {
                *arg = Expr::reg(*register, 64);
            }
        }
    }
    same(old, &eval::run(&restored, setup), ret)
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

/// What `run` gives for every function of the fixtures.
fn of_every_function<T: Send>(
    run: impl Fn(&Path, &vlk_program::program::Program, &Function) -> T + Sync,
) -> Vec<T> {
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
    std::thread::scope(|scope| {
        let handles: Vec<_> = (0..workers)
            .map(|_| {
                scope.spawn(|| {
                    let mut done = Vec::new();
                    while let Some((index, function)) =
                        work.get(next.fetch_add(1, Ordering::Relaxed))
                    {
                        done.push(run(&fixtures[*index], &images[*index], function));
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
    })
}

/// The code as it is lifted to be read, before any pass, does what the code does that is lifted
/// for a run, where no rewrite joins or leaves out instructions.
#[test]
fn lifting_preserves_behavior() {
    let results = of_every_function(compare_lifts);
    let runs: usize = results.iter().map(|(runs, _)| runs).sum();
    let wrong: Vec<&str> = (results.iter())
        .filter_map(|(_, difference)| difference.as_deref())
        .collect();
    assert!(runs > 100_000, "{runs} runs compared");
    assert!(
        wrong.is_empty(),
        "{} of {runs} runs:\n{}",
        wrong.len(),
        wrong.join("\n")
    );
}

/// How many runs of `function` agree, and the first that does not.
fn compare_lifts(
    fixture: &Path,
    program: &vlk_program::program::Program,
    function: &Function,
) -> (usize, Option<String>) {
    use vlk_ir::ir::{Block, MachineInstruction, Stmt, StmtKind};
    let Ok(lifted) = lift_function(program, function) else {
        return (0, None);
    };
    let read = lifted.ir;
    let size = super::size_of(program.image(), function);
    let targets = read.code.blocks.iter().map(|block| block.start).collect();
    let Ok(mut blocks) = crate::lift::lift_for_execution(program, function.addr, size, &targets)
    else {
        return (0, None);
    };
    // A run finds these out from the state of the machine.
    let open = |stmt: &Stmt| {
        matches!(
            stmt.kind,
            StmtKind::BrifFlags { .. } | StmtKind::BrIndirect { .. }
        )
    };
    // The interpreter gives these another place than the code does: memory taken from the
    // stack, and what a call returns on the stack or in two registers.
    let placed = |stmt: &Stmt| match &stmt.kind {
        StmtKind::Machine { instruction, .. } => *instruction == MachineInstruction::Allocate,
        StmtKind::Call(call) => {
            call.convention.go_assembly()
                || (call.outputs.iter()).any(|output| output.dest.index != output.register)
        }
        _ => false,
    };
    let any = |blocks: &[Block], found: &dyn Fn(&Stmt) -> bool| {
        blocks.iter().flat_map(|block| &block.stmts).any(found)
    };
    if any(&blocks, &open) || any(&read.code.blocks, &placed) {
        return (0, None);
    }
    crate::lift::drop_stack_probes(&mut blocks, program);
    let mut raw = read.clone();
    raw.code.blocks = blocks.into();
    let named = take_what_is_known(&mut raw, &read);
    let mut memory = initial_memory(program.image());
    memory.extend(constant_reads(program, &read));
    memory.extend(constant_reads(program, &without_addresses(&raw)));
    // Two registers hold it otherwise, which only the code to be read joins.
    let ret = if named {
        &read.declaration.ret_type
    } else {
        &CType::Void
    };
    let mut runs = 0;
    for trial in 0..TRIALS {
        let mut registers = registers(program.image(), trial);
        registers.push((vlk_ir::ir::temporaries::DIRECTION, 0));
        let setup = setup(program.image(), trial, &registers, &memory);
        let (old, new) = (eval::run(&raw, &setup), eval::run(&read, &setup));
        if matches!(old, Outcome::Unknown(_)) || matches!(new, Outcome::Unknown(_)) {
            continue;
        }
        if !same(&old, &new, ret) {
            if std::env::var("VLK_SHOW")
                .is_ok_and(|shown| shown == format!("{}@{:x}", fixture.display(), function.addr))
            {
                println!("== run\n{}\n== read\n{}", raw.render(), read.render());
                println!("registers {registers:x?}\nrun {old:x?}\nread {new:x?}");
            }
            let difference = format!(
                "{} {} {}: trial {trial}: {}",
                fixture.display(),
                vlk_base::addr::format(function.addr),
                function.name.as_deref().unwrap_or("-"),
                describe(&old, &new, ret)
            );
            return (runs, Some(difference));
        }
        runs += 1;
    }
    (runs, None)
}

/// Gives the code for a run what the declarations and the code of callees tell, which the
/// instructions do not: what each call passes, which do not return, and where the result is.
/// Whether that is in registers of the machine.
fn take_what_is_known(raw: &mut vlk_ir::ir::FunctionIr, read: &vlk_ir::ir::FunctionIr) -> bool {
    use vlk_ir::ir::{Stmt, StmtKind, is_temp, visit};
    let named = |stmt: &Stmt| {
        let mut registers = rustc_hash::FxHashSet::default();
        visit::collect_statement_reads(stmt, &mut registers);
        !registers.into_iter().any(is_temp)
    };
    let stmts = || read.code.blocks.iter().flat_map(|block| &block.stmts);
    let calls: BTreeMap<u64, &Stmt> = stmts()
        .filter(|stmt| stmt.call().is_some() && named(stmt))
        .filter_map(|stmt| Some((stmt.at?, stmt)))
        .collect();
    let ends: BTreeSet<u64> = (read.code.blocks.iter())
        .flat_map(|block| block.stmts.windows(2))
        .filter(|pair| matches!(pair[1].kind, StmtKind::Trap(_)) && pair[0].call().is_some())
        .filter_map(|pair| pair[0].at)
        .collect();
    let returned = stmts().find(|stmt| matches!(stmt.kind, StmtKind::Ret { .. }));
    let returned = returned.filter(|stmt| named(stmt));
    for block in &mut raw.code.blocks {
        for stmt in &mut block.stmts {
            if let Some(known) = stmt.at.and_then(|at| calls.get(&at))
                && stmt.call().is_some()
            {
                *stmt = (*known).clone();
            }
        }
        let end = (block.stmts.iter())
            .position(|stmt| stmt.call().is_some() && stmt.at.is_some_and(|at| ends.contains(&at)));
        if let Some(end) = end {
            block.stmts.truncate(end + 1);
            block
                .stmts
                .push(Stmt::from(StmtKind::Trap(vlk_ir::ir::Trap::Other)));
        }
        if let Some(last) = block.stmts.last_mut()
            && matches!(last.kind, StmtKind::Ret { .. })
            && let Some(returned) = returned
        {
            *last = returned.clone();
        }
    }
    returned.is_some()
}

/// `ir` without the steps that keep the address of each instruction in a register.
fn without_addresses(ir: &vlk_ir::ir::FunctionIr) -> vlk_ir::ir::FunctionIr {
    use vlk_ir::ir::{StmtKind, VALUE_BASE};
    let mut steps = ir.clone();
    for block in &mut steps.code.blocks {
        block.stmts.retain(
            |stmt| !matches!(&stmt.kind, StmtKind::Assign { dest, .. } if dest.index >= VALUE_BASE),
        );
    }
    steps
}
