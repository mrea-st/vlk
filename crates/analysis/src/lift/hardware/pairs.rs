//! Checks of the processors of other machines. Each case is a piece of assembly code
//! that takes two operands in the first two argument registers and leaves its result in
//! the first result register. One static Linux program runs every case on every pair of
//! edges under an emulator, and the interpreter runs what the lifter makes of each case.

use std::fmt::Write as _;
use std::path::Path;
use std::process::{Command, Stdio};
use vlk_arch::arch::RegisterIndex;

use rustc_hash::FxHashSet;

use vlk_eval::eval;
use vlk_ir::ir::FunctionIr;

pub(super) enum Family {
    Mips,
    PowerPc,
    RiscV,
}

pub(super) struct Target {
    pub name: &'static str,
    pub family: Family,
    pub triple: &'static str,
    pub flags: &'static [&'static str],
    pub emulator: &'static str,
    pub processor: Option<&'static str>,
    /// Bytes of a register.
    pub word: usize,
    pub big_endian: bool,
}

/// The bits of a result that have to be those of the processor.
pub(super) enum Defined {
    Bits(u64),
    /// Those of a double, any two NaNs alike.
    Double,
    /// Those of a single in the low half, any two NaNs alike.
    Single,
}

impl Defined {
    fn agree(&self, lifted: u64, processor: u64) -> bool {
        lifted == processor
            || match self {
                Self::Bits(mask) => (lifted ^ processor) & mask == 0,
                Self::Double => {
                    f64::from_bits(lifted).is_nan() && f64::from_bits(processor).is_nan()
                }
                Self::Single => {
                    f32::from_bits(lifted as u32).is_nan()
                        && f32::from_bits(processor as u32).is_nan()
                        && lifted >> 32 == processor >> 32
                }
            }
    }
}

impl Target {
    fn compiler_available(&self) -> bool {
        let probe = Command::new("clang")
            .args([self.triple, "--print-supported-cpus"])
            .output();
        match probe {
            Ok(output) if output.status.success() => true,
            other => {
                vlk_base::skip_test(format!(
                    "the {} hardware check: no compiler for it: {other:?}",
                    self.name
                ));
                false
            }
        }
    }

    fn compile(&self, assembly: &Path, executable: &Path) {
        let output = vlk_base::tool_output(
            Command::new("clang")
                .arg(self.triple)
                .args(self.flags)
                .args(["-fuse-ld=lld", "-nostdlib", "-static", "-Wl,-e,_start"])
                .arg(assembly)
                .arg("-o")
                .arg(executable),
        );
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
    }

    /// What the program writes under the emulator, or under one installed in a container;
    /// None when neither can be had.
    fn run(&self, directory: &Path, executable: &str) -> Option<Vec<u8>> {
        /// What the container ends with when it cannot install the emulator, as it does
        /// when it cannot be started.
        const UNAVAILABLE: i32 = 125;
        let emulator = self.emulator;
        let processor = self
            .processor
            .map_or(String::new(), |name| format!(" -cpu {name}"));
        let installed = Command::new(emulator)
            .arg("--version")
            .stdout(Stdio::null())
            .status()
            .is_ok_and(|status| status.success());
        let container = format!("vlk-pairs-{}-{}", std::process::id(), self.name);
        let output = if installed {
            let mut command = Command::new(emulator);
            command
                .args(processor.split_whitespace())
                .arg(directory.join(executable));
            super::output_within_limit(command, None)
        } else {
            let mut command = Command::new("docker");
            command
                .args(["run", "--rm", "--name", &container, "-v"])
                .arg(format!("{}:/check:ro", directory.display()))
                .args(["alpine:3.20", "sh", "-c"])
                .arg(format!(
                    "apk add -q --no-progress {emulator} >/dev/null 2>&1 || exit {UNAVAILABLE}; ulimit -c 0; exec {emulator}{processor} /check/{executable}"
                ));
            super::output_within_limit(command, Some(&container))
        };
        match output {
            Ok(output) if installed || output.status.code() != Some(UNAVAILABLE) => {
                assert!(
                    output.status.success(),
                    "{emulator}: {:?}: {}",
                    output.status,
                    String::from_utf8_lossy(&output.stderr)
                );
                Some(output.stdout)
            }
            other => {
                vlk_base::skip_test(format!(
                    "the {} hardware check: no emulator: {other:?}",
                    self.name
                ));
                None
            }
        }
    }

    /// The start of the program: calls each case with each pair of edges, then writes the
    /// results out, as many bytes as each system call takes, and exits.
    fn driver(&self, cases: usize, edges: usize, size: usize) -> String {
        let word = self.word;
        let wide = word == 8;
        match self.family {
            Family::Mips => {
                let (load, store, address, add, increase, subtract) = if wide {
                    ("ld", "sd", "dla", "daddu", "daddiu", "dsubu")
                } else {
                    ("lw", "sw", "la", "addu", "addiu", "subu")
                };
                let (write, exit) = if wide { (5001, 5058) } else { (4004, 4001) };
                format!(
                    ".set noreorder\n.set noat\n.text\n.globl _start\n.ent _start\n_start:\n{address} $s0, cases\n{address} $s1, results\nli $s2, {cases}\neach_case:\n{load} $s3, 0($s0)\n{address} $s4, edges\nli $s5, {edges}\neach_left:\n{address} $s6, edges\nli $s7, {edges}\neach_right:\n{load} $a0, 0($s4)\n{load} $a1, 0($s6)\njalr $s3\nnop\n{store} $v0, 0($s1)\n{increase} $s1, $s1, {word}\n{increase} $s6, $s6, {word}\naddiu $s7, $s7, -1\nbnez $s7, each_right\nnop\n{increase} $s4, $s4, {word}\naddiu $s5, $s5, -1\nbnez $s5, each_left\nnop\n{increase} $s0, $s0, {word}\naddiu $s2, $s2, -1\nbnez $s2, each_case\nnop\n{address} $s1, results\nli $s2, {size}\nwrite_more:\nli $v0, {write}\nli $a0, 1\nmove $a1, $s1\nmove $a2, $s2\nsyscall\nbnez $a3, done\nnop\nblez $v0, done\nnop\n{add} $s1, $s1, $v0\n{subtract} $s2, $s2, $v0\nbnez $s2, write_more\nnop\ndone:\nli $v0, {exit}\nli $a0, 0\nsyscall\n.end _start\n"
                )
            }
            Family::PowerPc => {
                let (load, store, compare) = if wide {
                    ("ld", "std", "cmpdi")
                } else {
                    ("lwz", "stw", "cmpwi")
                };
                format!(
                    ".text\n.globl _start\n_start:\nlis 14, cases@ha\naddi 14, 14, cases@l\nlis 15, results@ha\naddi 15, 15, results@l\nli 16, {cases}\neach_case:\n{load} 17, 0(14)\nlis 18, edges@ha\naddi 18, 18, edges@l\nli 19, {edges}\neach_left:\nlis 20, edges@ha\naddi 20, 20, edges@l\nli 21, {edges}\neach_right:\n{load} 3, 0(18)\n{load} 4, 0(20)\nmtctr 17\nmr 12, 17\nbctrl\n{store} 3, 0(15)\naddi 15, 15, {word}\naddi 20, 20, {word}\naddi 21, 21, -1\n{compare} 21, 0\nbne each_right\naddi 18, 18, {word}\naddi 19, 19, -1\n{compare} 19, 0\nbne each_left\naddi 14, 14, {word}\naddi 16, 16, -1\n{compare} 16, 0\nbne each_case\nlis 15, results@ha\naddi 15, 15, results@l\nlis 16, {size}@h\nori 16, 16, {size}@l\nwrite_more:\nli 0, 4\nli 3, 1\nmr 4, 15\nmr 5, 16\nsc\nbso done\n{compare} 3, 0\nble done\nadd 15, 15, 3\nsubf 16, 3, 16\n{compare} 16, 0\nbne write_more\ndone:\nli 0, 1\nli 3, 0\nsc\n"
                )
            }
            Family::RiscV => {
                let (load, store) = if wide { ("ld", "sd") } else { ("lw", "sw") };
                format!(
                    ".text\n.globl _start\n.type _start, @function\n_start:\n.option push\n.option norelax\nla gp, __global_pointer$\n.option pop\nla s0, cases\nla s1, results\nli s2, {cases}\neach_case:\n{load} s3, 0(s0)\nla s4, edges\nli s5, {edges}\neach_left:\nla s6, edges\nli s7, {edges}\neach_right:\n{load} a0, 0(s4)\n{load} a1, 0(s6)\njalr s3\n{store} a0, 0(s1)\naddi s1, s1, {word}\naddi s6, s6, {word}\naddi s7, s7, -1\nbnez s7, each_right\naddi s4, s4, {word}\naddi s5, s5, -1\nbnez s5, each_left\naddi s0, s0, {word}\naddi s2, s2, -1\nbnez s2, each_case\nla s1, results\nli s2, {size}\nwrite_more:\nli a0, 1\nmv a1, s1\nmv a2, s2\nli a7, 64\necall\nblez a0, done\nadd s1, s1, a0\nsub s2, s2, a0\nbnez s2, write_more\ndone:\nli a0, 0\nli a7, 93\necall\n"
                )
            }
        }
    }

    fn source(&self, cases: &[String], edges: &[u64], size: usize) -> String {
        let mut source = self.driver(cases.len(), edges.len(), size);
        let leave = match self.family {
            Family::Mips => "jr $ra\nnop",
            Family::PowerPc => "blr",
            Family::RiscV => "ret",
        };
        for (index, code) in cases.iter().enumerate() {
            // Nothing may follow the return of a case that ends with its own.
            let leave = if code.ends_with("jrc $ra") { "" } else { leave };
            writeln!(
                source,
                ".balign 4\n.type case_{index}, @function\ncase_{index}:\n{code}\n{leave}\n.size case_{index}, .-case_{index}"
            )
            .unwrap();
        }
        let (word, directive) = (self.word, if self.word == 8 { ".quad" } else { ".long" });
        writeln!(source, ".section .rodata\n.balign {word}\ncases:").unwrap();
        for index in 0..cases.len() {
            writeln!(source, "{directive} case_{index}").unwrap();
        }
        source.push_str("edges:\n");
        for edge in edges {
            writeln!(source, "{directive} {edge:#x}").unwrap();
        }
        writeln!(source, ".bss\n.balign {word}\nresults: .space {size}").unwrap();
        source
    }

    fn number(&self, bytes: &[u8]) -> u64 {
        let mut value = [0; 8];
        if self.big_endian {
            value[8 - bytes.len()..].copy_from_slice(bytes);
            u64::from_be_bytes(value)
        } else {
            value[..bytes.len()].copy_from_slice(bytes);
            u64::from_le_bytes(value)
        }
    }

    /// The registers of a case at `address` as it starts.
    fn registers(&self, address: u64, left: u64, right: u64) -> Vec<(RegisterIndex, u64)> {
        use vlk_arch::arch::{mips32, powerpc, riscv64};
        const STACK: u64 = 0x7fff_0000;
        match self.family {
            Family::Mips => vec![(2, left), (3, right), (mips32::SP, STACK)],
            Family::PowerPc => vec![
                (0, left),
                (1, right),
                (powerpc::SP, STACK),
                (powerpc::slot(12), address),
            ],
            Family::RiscV => vec![(0, left), (1, right), (riscv64::SP, STACK)],
        }
    }
}

/// Runs `cases` on every pair of `edges`. `defined` tells, of a case and two operands,
/// what of the result the architecture defines, and is None where that is nothing.
///
/// The IR leaves a division by zero undefined on every target, as C does, also where the
/// processor gives a result: the lifter does not write that case out.
pub(super) fn check(
    target: &Target,
    cases: &[String],
    edges: &[u64],
    defined: impl Fn(usize, u64, u64) -> Option<Defined>,
) {
    if !target.compiler_available() {
        return;
    }
    let scratch = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .join(format!("target/{}-hardware", target.name));
    std::fs::create_dir_all(&scratch).unwrap();
    let size = cases.len() * edges.len() * edges.len() * target.word;
    let assembly = scratch.join("cases.s");
    let executable = scratch.join("cases.elf");
    std::fs::write(&assembly, target.source(cases, edges, size)).unwrap();
    target.compile(&assembly, &executable);
    let Some(output) = target.run(&scratch, "cases.elf") else {
        return;
    };
    assert_eq!(output.len(), size);
    let program = vlk_program::program::Program::new(crate::lift::load(&executable).unwrap());
    let addresses: std::collections::HashMap<&str, u64> = program
        .image()
        .functions
        .values()
        .filter_map(|function| Some((function.name.as_deref()?, function.addr)))
        .collect();
    let mut results = output.chunks_exact(target.word);
    let (mut compared, mut undefined) = (0, 0);
    let mut differences = Vec::new();
    for (index, code) in cases.iter().enumerate() {
        let function = &program.image().functions[&addresses[format!("case_{index}").as_str()]];
        let mut ir = FunctionIr::single_block(program.image().isa, Vec::new());
        ir.big_endian = target.big_endian;
        *ir.code.blocks = super::lift(
            &program,
            function.addr,
            function.size.unwrap(),
            &FxHashSet::default(),
        )
        .unwrap_or_else(|error| panic!("{code}: not lifted: {error}"));
        assert_eq!(super::unsupported(&ir), None, "{code}: {}", ir.render());
        let mut difference = None;
        for &left in edges {
            for &right in edges {
                let processor = target.number(results.next().unwrap());
                let Some(defined) = defined(index, left, right) else {
                    undefined += 1;
                    continue;
                };
                let registers = target.registers(function.addr, left, right);
                match eval::run(&ir, &super::setup(&registers)) {
                    eval::Outcome::Return { value, .. } if defined.agree(value, processor) => {
                        compared += 1;
                    }
                    eval::Outcome::Unknown("division by zero") => undefined += 1,
                    outcome => {
                        difference.get_or_insert_with(|| {
                            format!(
                                "{code}\n  ({left:#x}, {right:#x}): processor {processor:#x}, IR {outcome:x?}\n{}",
                                ir.render()
                            )
                        });
                    }
                }
            }
        }
        differences.extend(difference);
    }
    assert!(
        differences.is_empty(),
        "{} cases differ\n\n{}",
        differences.len(),
        differences.join("\n\n")
    );
    eprintln!(
        "{compared} {} results of {} cases agree; {undefined} are undefined",
        target.name,
        cases.len()
    );
}
