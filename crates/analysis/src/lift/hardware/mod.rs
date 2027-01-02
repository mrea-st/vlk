//! Random instructions run on the processor and as lifted code in the interpreter, and
//! must leave the same registers. Each follows a flag-setting compare, so one that
//! reads the flags reads ones the lifter knows.

#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
mod aarch64;
mod arm32;
mod arm32_printed;
mod arm32_status;
mod arm32_vector;
#[cfg(unix)]
mod avx512;
mod i386;
mod mips32;
mod mips64;
mod mips_r6;
#[cfg(unix)]
mod packed;
mod pairs;
mod powerpc;
mod powerpc64;
mod riscv32;
mod riscv64;
#[cfg(any(
    all(target_arch = "aarch64", target_os = "macos"),
    all(target_arch = "x86_64", unix)
))]
mod x86_64;

use rustc_hash::FxHashSet;
use std::collections::BTreeMap;
use vlk_arch::arch::RegisterIndex;

use super::testing::setup;
use crate::analysis::lifts::lift;
use vlk_base::target::Isa;
use vlk_eval::eval::{self, hash};
use vlk_ir::ir::{FunctionIr, MachineInstruction, StmtKind};
use vlk_loader::loader::Image;

/// The program that `name`.c is the source of. Test processes running at once each compile
/// to a file of their own and rename it into place, so none runs one another still writes.
#[cfg(unix)]
fn compiled(name: &str, compiler: &str, flags: &[&str]) -> Option<std::path::PathBuf> {
    let root = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."));
    let dir = root.join("target/hardware");
    std::fs::create_dir_all(&dir).ok()?;
    let binary = dir.join(format!("{name}_runner"));
    let partial = dir.join(format!("{name}_runner.{}", std::process::id()));
    let compiled = std::process::Command::new(compiler)
        .args(flags)
        .arg("-O1")
        .arg("-o")
        .arg(&partial)
        .arg(root.join(format!("crates/analysis/src/lift/hardware/{name}.c")))
        .status()
        .is_ok_and(|status| status.success());
    if !compiled || std::fs::rename(&partial, &binary).is_err() {
        std::fs::remove_file(&partial).ok();
        return None;
    }
    Some(binary)
}

fn value(seed: u64, key: u64) -> u64 {
    const EDGES: [u64; 9] = [
        0,
        1,
        u64::MAX,
        0x7fff_ffff,
        0x8000_0000,
        0xffff_ffff,
        0x7fff_ffff_ffff_ffff,
        0x8000_0000_0000_0000,
        0x1_0000_0000,
    ];
    let pick = hash(seed, key);
    match pick % 4 {
        0 => EDGES[(pick >> 8) as usize % EDGES.len()],
        1 => (pick >> 8) % 64,
        2 => (pick >> 8) as u32 as u64,
        _ => hash(seed, key ^ 0x55),
    }
}

/// Bits of a float that reach the edges of the arithmetic often: zeros,
/// infinities, NaNs, subnormals, integers, the ends of the integer types
/// and the values beside them, and ordinary values, as a double or as a
/// single in the low half.
fn float_bits(seed: u64, key: u64) -> u64 {
    const DOUBLES: [u64; 22] = [
        0,
        1 << 63,
        0x3ff0_0000_0000_0000,
        0xbff8_0000_0000_0000,
        0x7ff0_0000_0000_0000,
        0xfff0_0000_0000_0000,
        0x7ff8_0000_0000_0000,
        0x0000_0000_0000_0001,
        0x4340_0000_0000_0000,
        0x41e0_0000_0000_0000,
        0xbfe0_0000_0000_0000,
        0x41df_ffff_ffc0_0000,
        0x41df_ffff_ffe0_0000,
        0xc1e0_0000_0000_0000,
        0xc1e0_0000_0010_0000,
        0xc1e0_0000_0020_0000,
        0x41ef_ffff_ffff_ffff,
        0x41f0_0000_0000_0000,
        0x43df_ffff_ffff_ffff,
        0x43e0_0000_0000_0000,
        0xc3e0_0000_0000_0000,
        0x43f0_0000_0000_0000,
    ];
    const SINGLES: [u32; 16] = [
        0,
        0x8000_0000,
        0x3f80_0000,
        0xbfc0_0000,
        0x7f80_0000,
        0xff80_0000,
        0x7fc0_0000,
        1,
        0x4f00_0000,
        0xbf00_0000,
        0x4eff_ffff,
        0xcf00_0000,
        0x4f80_0000,
        0x5f00_0000,
        0xdf00_0000,
        0x5f80_0000,
    ];
    let pick = hash(seed, key);
    let random = hash(seed, key ^ 0xf1);
    let ordinary = |value: f64| value.to_bits();
    match pick % 6 {
        0 => DOUBLES[(pick >> 8) as usize % DOUBLES.len()],
        1 => (random & !0xffff_ffff) | u64::from(SINGLES[(pick >> 8) as usize % SINGLES.len()]),
        2 => ordinary(((pick >> 8) % 2000) as f64 / 8.0 - 125.0),
        3 => {
            (random & !0xffff_ffff)
                | u64::from((((pick >> 8) % 2000) as f32 / 8.0 - 125.0).to_bits())
        }
        _ => random,
    }
}

/// Whether two values of a vector register's half are the same, counting
/// any two NaNs, as a double or as a single in the low half, alike: their
/// bits come from the processor either way.
fn same_float_bits(a: u64, b: u64) -> bool {
    let nan = |value: u64| f64::from_bits(value).is_nan();
    let single_nan = |value: u64| f32::from_bits(value as u32).is_nan();
    a == b || (nan(a) && nan(b)) || (single_nan(a) && single_nan(b) && a >> 32 == b >> 32)
}

fn lifted(isa: Isa, code: Vec<u8>) -> Option<FunctionIr> {
    let len = code.len() as u64;
    let program = vlk_program::program::Program::new(Image::from_code(isa, 0, code));
    let mut ir = FunctionIr::single_block(isa, Vec::new());
    *ir.code.blocks = match lift(&program, 0, len, &FxHashSet::default()) {
        Ok(blocks) => blocks,
        Err(_) => return None,
    };
    Some(ir)
}

/// What of the code cannot be compared: an instruction without a meaning, or one whose result
/// depends on the processor.
fn unsupported(ir: &FunctionIr) -> Option<String> {
    ir.code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .find_map(|stmt| match &stmt.kind {
            StmtKind::Unsupported { text, .. } => {
                Some(text.split(' ').next().unwrap_or(text).to_owned())
            }
            StmtKind::Machine {
                instruction: MachineInstruction::X86System(system),
                ..
            } => Some(format!("{system:?}")),
            _ => None,
        })
}

fn branches_on_unknown_flags(ir: &FunctionIr) -> bool {
    ir.code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| matches!(&stmt.kind, StmtKind::BrifFlags { .. }))
}

/// How the lifted code's registers differ from the processor's: None when
/// they agree or the run divides by zero, which C and the IR leave
/// undefined.
fn register_differences(
    ir: &FunctionIr,
    registers: &[(RegisterIndex, u64)],
    processor: impl Fn(RegisterIndex) -> u64,
    name: impl Fn(RegisterIndex) -> String,
    same: impl Fn(RegisterIndex, u64, u64) -> bool,
) -> Option<String> {
    state_differences(ir, &setup(registers), &[], processor, name, same)
}

/// The same with the memory of `setup`, which the processor leaves as the words of
/// `memory`.
fn state_differences(
    ir: &FunctionIr,
    setup: &eval::Setup<'_>,
    memory: &[(u64, u64)],
    processor: impl Fn(RegisterIndex) -> u64,
    name: impl Fn(RegisterIndex) -> String,
    same: impl Fn(RegisterIndex, u64, u64) -> bool,
) -> Option<String> {
    match eval::state_after(ir, setup) {
        Ok((after, written)) => {
            let mut differ: Vec<String> = setup
                .registers
                .iter()
                .filter_map(|(index, start)| {
                    let lifted = after.get(index).copied().unwrap_or(*start);
                    let real = processor(*index);
                    (!same(*index, lifted, real)).then(|| {
                        format!("{}: lifted {lifted:#x}, processor {real:#x}", name(*index))
                    })
                })
                .collect();
            differ.extend(memory.iter().filter_map(|&(address, real)| {
                let lifted = u64::from_le_bytes(std::array::from_fn(|byte| {
                    written[&(address + byte as u64)]
                }));
                (lifted != real)
                    .then(|| format!("[{address:#x}]: lifted {lifted:#x}, processor {real:#x}"))
            }));
            (!differ.is_empty()).then(|| differ.join("\n  "))
        }
        Err("division by zero") => None,
        Err(reason) => Some(reason.to_owned()),
    }
}

fn condition_differs(
    ir: &FunctionIr,
    registers: &[(RegisterIndex, u64)],
    expected: bool,
) -> Option<String> {
    match eval::run(ir, &setup(registers)) {
        eval::Outcome::Return { value, .. } if (value == 1) == expected => None,
        eval::Outcome::Unknown("division by zero") => None,
        outcome => Some(format!("processor {expected}, lifted {outcome:?}")),
    }
}

#[derive(Default)]
struct Findings {
    unsupported: BTreeMap<String, usize>,
    registers: BTreeMap<String, (usize, String)>,
    conditions: BTreeMap<String, (usize, String)>,
    tried: usize,
    /// Encodings the decoder accepts but the processor does not run.
    undefined: usize,
    /// Cases whose code was not lifted, or whose condition reads flags the
    /// lifter does not know.
    unknown: BTreeMap<String, (usize, String)>,
}

impl Findings {
    fn note(
        kinds: &mut BTreeMap<String, (usize, String)>,
        kind: String,
        example: impl FnOnce() -> String,
    ) {
        kinds.entry(kind).or_insert_with(|| (0, example())).0 += 1;
    }

    /// Fails where a case differs, or where the lifter knows too little of more
    /// than `most_unknown` cases to compare them.
    fn assert_agreement(&self, most_unknown: usize) {
        let shown = |kinds: &BTreeMap<String, (usize, String)>| {
            kinds
                .iter()
                .map(|(kind, (count, example))| format!("{kind}: {count} cases, as in {example}"))
                .collect::<Vec<_>>()
                .join("\n")
        };
        assert!(
            self.registers.is_empty() && self.conditions.is_empty(),
            "of {} cases, {} kinds leave different registers and {} decide a condition differently\n\n{}\n\n{}\n\nunsupported: {:?}",
            self.tried,
            self.registers.len(),
            self.conditions.len(),
            shown(&self.registers),
            shown(&self.conditions),
            self.unsupported,
        );
        let unknown: usize = self.unknown.values().map(|(count, _)| count).sum();
        assert!(
            unknown <= most_unknown,
            "{unknown} cases could not be compared\n\n{}",
            shown(&self.unknown)
        );
        eprintln!(
            "{} cases agree, {} not run, {} not known; unsupported: {:?}",
            self.tried, self.undefined, unknown, self.unsupported
        );
    }
}

/// A Linux platform the checks run static programs on: natively when the
/// host can, under the QEMU user emulator when it is installed, and in a
/// Docker container otherwise.
struct Platform {
    docker: &'static str,
    image: &'static str,
    machine: &'static str,
    emulator: &'static str,
    /// Whether an x86-64 Linux host runs the programs itself.
    native_on_x86_64: bool,
}

const RUN_LIMIT: std::time::Duration = std::time::Duration::from_secs(300);

enum Runner {
    Native,
    Emulator,
    Docker,
}

const ARM32: Platform = Platform {
    docker: "linux/arm/v7",
    image: "alpine:3.20",
    machine: "armv7",
    emulator: "qemu-arm",
    native_on_x86_64: false,
};

const I386: Platform = Platform {
    docker: "linux/386",
    image: "i386/alpine",
    machine: "i686",
    emulator: "qemu-i386",
    native_on_x86_64: true,
};

impl Platform {
    fn runner(&self) -> Option<Runner> {
        if self.native_on_x86_64 && cfg!(all(target_os = "linux", target_arch = "x86_64")) {
            return Some(Runner::Native);
        }
        let emulator = std::process::Command::new(self.emulator)
            .arg("--version")
            .output();
        if emulator.is_ok_and(|output| output.status.success()) {
            return Some(Runner::Emulator);
        }
        let docker = std::process::Command::new("docker")
            .args([
                "run",
                "--rm",
                "--platform",
                self.docker,
                self.image,
                "uname",
                "-m",
            ])
            .output();
        match docker {
            Ok(output)
                if output.status.success()
                    && output.stdout.starts_with(self.machine.as_bytes()) =>
            {
                Some(Runner::Docker)
            }
            other => {
                vlk_base::skip_test(format!(
                    "{} hardware check: neither {} nor Docker: {other:?}",
                    self.docker, self.emulator
                ));
                None
            }
        }
    }

    fn run(
        &self,
        runner: &Runner,
        directory: &std::path::Path,
        executable: &str,
    ) -> std::process::Output {
        use std::process::Command;

        let path = directory.join(executable);
        let container = container_name();
        let command = match runner {
            Runner::Native => Command::new(&path),
            Runner::Emulator => {
                let mut command = Command::new(self.emulator);
                command.arg(&path);
                command
            }
            Runner::Docker => {
                let mut command = Command::new("docker");
                command
                    .args([
                        "run",
                        "--rm",
                        "--name",
                        &container,
                        "--platform",
                        self.docker,
                    ])
                    .arg("-v")
                    .arg(format!("{}:/check:ro", directory.display()))
                    .args([self.image, &format!("/check/{executable}")]);
                command
            }
        };
        output_within_limit(
            command,
            matches!(runner, Runner::Docker).then_some(container.as_str()),
        )
        .expect("the runner was available")
    }
}

/// A name no other container of this process has: checks run beside each other.
fn container_name() -> String {
    use std::sync::atomic::{AtomicUsize, Ordering};

    static STARTED: AtomicUsize = AtomicUsize::new(0);
    let count = STARTED.fetch_add(1, Ordering::Relaxed);
    format!("vlk-hardware-{}-{count}", std::process::id())
}

/// Runs `command`, in `container` when it starts one, and fails the check when it takes
/// longer than `RUN_LIMIT`: a guest that faults can leave the emulator in a container
/// waiting forever.
fn output_within_limit(
    mut command: std::process::Command,
    container: Option<&str>,
) -> std::io::Result<std::process::Output> {
    use std::process::Stdio;

    let mut child = command
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    let read = |mut pipe: Box<dyn std::io::Read + Send>| {
        std::thread::spawn(move || {
            let mut bytes = Vec::new();
            pipe.read_to_end(&mut bytes).map(|_| bytes)
        })
    };
    let stdout = read(Box::new(child.stdout.take().unwrap()));
    let stderr = read(Box::new(child.stderr.take().unwrap()));
    let start = std::time::Instant::now();
    let status = loop {
        if let Some(status) = child.try_wait()? {
            break status;
        }
        if start.elapsed() > RUN_LIMIT {
            if let Some(container) = container {
                let _ = std::process::Command::new("docker")
                    .args(["kill", container])
                    .output();
            }
            let _ = child.kill();
            let _ = child.wait();
            let stderr = stderr.join().unwrap().unwrap_or_default();
            panic!(
                "{command:?} ran longer than {RUN_LIMIT:?}: {}",
                String::from_utf8_lossy(&stderr)
            );
        }
        std::thread::sleep(std::time::Duration::from_millis(50));
    };
    Ok(std::process::Output {
        status,
        stdout: stdout.join().unwrap()?,
        stderr: stderr.join().unwrap()?,
    })
}
