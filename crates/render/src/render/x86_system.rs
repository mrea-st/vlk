//! The system instructions of x86 as assembly statements.

use super::expr::{Ctx, render_expr, render_value_at, render_word};
use super::int::Printed;
use super::lines::Body;
use super::stmt::Assignment;
use vlk_base::target::Isa;
use vlk_ir::ir::x86::{Bank, Estimate, Plain, Selector, State, System};
use vlk_ir::ir::{Expr, RegRef};

/// The function that gives an estimate: the instruction on x86, and elsewhere one the
/// environment provides, for no other processor computes the same.
pub(super) fn estimate_definition(estimate: Estimate) -> (String, String) {
    let instruction = estimate.mnemonic();
    let name = format!("vlk_{instruction}");
    let vector = if estimate.finer || estimate.bits == 16 {
        "v"
    } else {
        ""
    };
    // The form for whole registers is the one every processor with the extension has.
    let operands = match (vector, estimate.scalar) {
        ("v", true) => "%0, %0, %0",
        ("v", false) => "%g0, %g0",
        _ => "%0, %0",
    };
    let body = super::support::guarded(
        &name,
        &format!(
            "#if defined(__x86_64__) || defined(__i386__)\nstatic inline uint64_t {name}(uint64_t value) {{\n    __asm__ (\"{vector}{instruction} {operands}\" : \"+x\"(value));\n    return value;\n}}\n#else\nuint64_t {name}(uint64_t value);\n#endif\n"
        ),
    );
    (name, body)
}

struct Printer<'a, 'c> {
    inputs: &'a [Expr],
    outputs: &'a [RegRef],
    ctx: &'a Ctx<'c>,
    /// The type of a general register, and what has an operand name all of one.
    word: &'static str,
    whole: &'static str,
}

impl Printer<'_, '_> {
    /// An input as a value of the type `ty`.
    fn input(&self, index: usize, ty: &str) -> String {
        format!("({ty})({})", render_expr(&self.inputs[index], self.ctx))
    }

    fn address(&self) -> String {
        match &self.inputs[0] {
            address @ (Expr::Const(..) | Expr::Select(_)) => render_expr(address, self.ctx),
            address => render_value_at(address, self.ctx, 64, false),
        }
    }

    fn output(&self, index: usize) -> String {
        let RegRef { index, width } = self.outputs[index];
        self.ctx.register(index, width)
    }

    /// The statement that has no output.
    fn act(&self, text: &str, inputs: &[String]) -> String {
        format!(
            "__asm__ volatile (\"{text}\" : : {} : \"memory\");",
            inputs.join(", ")
        )
    }

    /// The statement with a variable of each of `values`, its type, constraint and first
    /// value, for the outputs.
    fn give(
        &self,
        text: &str,
        names: &[String],
        values: &[(&str, &str, Option<String>)],
        inputs: &[String],
        clobbers: &str,
    ) -> String {
        let declared: String = names
            .iter()
            .zip(values)
            .map(|(name, (ty, _, first))| match first {
                Some(first) => format!("{ty} {name} = {first}; "),
                None => format!("{ty} {name}; "),
            })
            .collect();
        let operands: Vec<String> = names
            .iter()
            .zip(values)
            .map(|(name, (_, constraint, _))| format!("\"{constraint}\"({name})"))
            .collect();
        let given: String = names
            .iter()
            .enumerate()
            .map(|(index, name)| format!(" {} = {name};", self.output(index)))
            .collect();
        let clobbers = if clobbers.is_empty() {
            String::new()
        } else {
            format!(" : {clobbers}")
        };
        format!(
            "{{ {declared}__asm__ volatile (\"{text}\" : {} : {}{clobbers});{given} }}",
            operands.join(", "),
            inputs.join(", ")
        )
    }
}

pub(super) fn render(
    system: System,
    inputs: &[Expr],
    outputs: &[RegRef],
    ctx: &Ctx<'_>,
    reserved: &mut rustc_hash::FxHashSet<String>,
) -> Body {
    let (word, whole) = if ctx.ir.isa == Isa::I386 {
        ("uint32_t", "%k")
    } else {
        ("uint64_t", "%q")
    };
    let printer = Printer {
        inputs,
        outputs,
        ctx,
        word,
        whole,
    };
    let assign = |value| {
        Body::of(Assignment::plain(
            printer.output(0),
            Printed::opaque(value, 0),
        ))
    };
    match system {
        System::Estimate(estimate) => assign(format!(
            "vlk_{}({})",
            estimate.mnemonic(),
            render_word(&inputs[0], ctx)
        )),
        System::State {
            register: State::FloatControl,
            write: false,
        } => assign("__builtin_ia32_stmxcsr()".to_owned()),
        System::State {
            register: State::FloatControl,
            write: true,
        } => Body::of_text(&format!(
            "__builtin_ia32_ldmxcsr({});",
            render_expr(&inputs[0], ctx)
        )),
        _ => Body::of_text(&statement(system, &printer, reserved)),
    }
}

fn statement(
    system: System,
    printer: &Printer<'_, '_>,
    reserved: &mut rustc_hash::FxHashSet<String>,
) -> String {
    let (word, whole) = (printer.word, printer.whole);
    let mut names = |bases: &[&str]| -> Vec<String> {
        bases
            .iter()
            .map(|base| super::vacant_name(base, reserved))
            .collect()
    };
    let register = |index, ty| format!("\"r\"({})", printer.input(index, ty));
    let fixed = |name: &str, index| format!("\"{name}\"({})", printer.input(index, "uint32_t"));
    let memory = |ty: &str| format!("*({ty})({})", printer.address());
    match system {
        System::State {
            register: State::ProtectionKeys,
            write: false,
        } => printer.give(
            "rdpkru",
            &names(&["value"]),
            &[("uint32_t", "=a", None)],
            &["\"c\"(0)".to_owned()],
            "\"edx\"",
        ),
        System::State {
            register: State::ProtectionKeys,
            write: true,
        } => {
            let zero = |name| format!("\"{name}\"(0)");
            printer.act("wrpkru", &[fixed("a", 0), zero("c"), zero("d")])
        }
        System::State {
            register: state,
            write: false,
        } => {
            let from = state
                .name()
                .map_or_else(String::new, |name| format!("%%{name}, "));
            let size = match state {
                State::Segment(_) | State::LocalTable | State::Task => "%k",
                _ => whole,
            };
            printer.give(
                &format!("{} {from}{size}0", state.mnemonic(false)),
                &names(&["value"]),
                &[(word, "=r", None)],
                &[],
                "\"memory\"",
            )
        }
        System::State {
            register: state,
            write: true,
        } => {
            let to = state
                .name()
                .map_or_else(String::new, |name| format!(", %%{name}"));
            let size = match state {
                State::Control(_) | State::Debug(_) | State::SegmentBase { .. } => whole,
                State::Segment(_) => "%k",
                _ => "%w",
            };
            let text = |operand| format!("{} {size}{operand}{to}", state.mnemonic(true));
            if printer.outputs.is_empty() {
                return printer.act(&text(0), &[register(0, word)]);
            }
            let gs = state == State::Segment(5);
            let base = State::SegmentBase { gs }.mnemonic(false);
            printer.give(
                &format!("{}\\n\\t{base} {whole}0", text(1)),
                &names(&["base"]),
                &[(word, "=r", None)],
                &[register(0, word)],
                "\"memory\"",
            )
        }
        System::Numbered { bank, write } => {
            let mnemonic = match (bank, write) {
                (Bank::ModelSpecific, false) => "rdmsr",
                (Bank::ModelSpecific, true) => "wrmsr",
                (Bank::Counter, _) => "rdpmc",
                (Bank::Extended, false) => "xgetbv",
                (Bank::Extended, true) => "xsetbv",
            };
            if write {
                return printer.act(mnemonic, &[fixed("c", 0), fixed("a", 1), fixed("d", 2)]);
            }
            printer.give(
                mnemonic,
                &names(&["low", "high"]),
                &[("uint32_t", "=a", None), ("uint32_t", "=d", None)],
                &[fixed("c", 0)],
                "",
            )
        }
        System::Table {
            interrupt,
            store,
            base,
        } => {
            let table = if interrupt { "idt" } else { "gdt" };
            let operand = memory(&format!("uint8_t (*)[{}]", 2 + base));
            if store {
                format!("__asm__ volatile (\"s{table} %0\" : \"=m\"({operand}));")
            } else {
                printer.act(&format!("l{table} %0"), &[format!("\"m\"({operand})")])
            }
        }
        System::Plain(plain) => {
            // The compiler may have values on the register stack.
            let emptied = if plain == Plain::ResetFloats {
                (1..8).fold(", \"st\"".to_owned(), |all, at| {
                    format!("{all}, \"st({at})\"")
                })
            } else {
                String::new()
            };
            format!(
                "__asm__ volatile (\"{}\" : : : \"memory\"{emptied});",
                plain.mnemonic()
            )
        }
        System::Call(call) => format!("__asm__ volatile (\"{}\" : : : \"memory\");", call.text()),
        System::SwapBase => printer.give(
            &format!("swapgs\\n\\trdgsbase {whole}0"),
            &names(&["base"]),
            &[(word, "=r", None)],
            &[],
            "\"memory\"",
        ),
        System::Place(place) => {
            let operand = memory("const volatile uint8_t *");
            printer.act(
                &format!("{} %0", place.mnemonic()),
                &[format!("\"m\"({operand})")],
            )
        }
        System::Monitor { wait: true } => printer.act("mwait", &[fixed("a", 0), fixed("c", 1)]),
        System::Monitor { wait: false } => {
            let address = format!("\"a\"({})", printer.input(0, word));
            printer.act("monitor", &[address, fixed("c", 1), fixed("d", 2)])
        }
        System::Port { width, write } => {
            let ty = match width {
                1 => "uint8_t",
                2 => "uint16_t",
                _ => "uint32_t",
            };
            let port = format!("\"Nd\"({})", printer.input(0, "uint16_t"));
            if write {
                let value = format!("\"a\"({})", printer.input(1, ty));
                return printer.act("out %1, %w0", &[port, value]);
            }
            printer.give(
                "in %w1, %0",
                &names(&["value"]),
                &[(ty, "=a", None)],
                &[port],
                "\"memory\"",
            )
        }
        System::Random { seed, bits } => {
            let mnemonic = if seed { "rdseed" } else { "rdrand" };
            let ty = match bits {
                16 => "uint16_t",
                32 => "uint32_t",
                _ => "uint64_t",
            };
            printer.give(
                &format!("{mnemonic} %0\\n\\tsetc %1"),
                &names(&["value", "given"]),
                &[(ty, "=r", None), ("uint8_t", "=q", None)],
                &[],
                "\"cc\"",
            )
        }
        System::Selector(selector) => {
            let mnemonic = selector.mnemonic();
            if matches!(selector, Selector::Readable | Selector::Writable) {
                return printer.give(
                    &format!("{mnemonic} %w1\\n\\tsetz %0"),
                    &names(&["allowed"]),
                    &[("uint8_t", "=q", None)],
                    &[register(0, "uint32_t")],
                    "\"cc\"",
                );
            }
            printer.give(
                &format!("{mnemonic} %2, %0\\n\\tsetz %1"),
                &names(&["value", "found"]),
                &[
                    ("uint32_t", "+r", Some("0".to_owned())),
                    ("uint8_t", "=q", None),
                ],
                &[register(0, "uint32_t")],
                "\"cc\"",
            )
        }
        System::ShadowStack { drop, bits } => {
            let (size, operand) = if bits == 64 {
                ('q', "%q0")
            } else {
                ('d', "%k0")
            };
            if drop {
                return printer.act(&format!("incssp{size} {operand}"), &[register(0, word)]);
            }
            printer.give(
                &format!("rdssp{size} {operand}"),
                &names(&["value"]),
                &[(word, "+r", Some(printer.input(0, word)))],
                &[],
                "",
            )
        }
        System::Estimate(_) => unreachable!("printed as a call"),
    }
}
