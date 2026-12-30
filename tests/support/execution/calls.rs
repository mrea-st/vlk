//! The calls of a function: the printed code reaches a stub that notes each
//! and returns what the interpreter gives the call of that ordinal.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use vlk_arch::arch::RegisterIndex;

use vlk::eval;
use vlk::ir::{Call, Expr, FunctionIr, Operation, Stmt, StmtKind};
use vlk::service::Binary;
use vlk::target::Isa;
use vlk::types::{CType, CallKind, Convention, Precision, Registers};

use super::oracle::{FLOATS, identifiers};
use super::{Candidate, as_double, declared_functions, replace_c_identifier};

/// How many calls of a run are compared; `vlk_called` notes as many.
const NOTED: u64 = 256;

/// Where a change of Go's running goroutine is noted to call.
const GOROUTINE_SET: u64 = u64::MAX;

fn go_convention(isa: Isa) -> Convention {
    match isa {
        Isa::AArch64 => Convention::GoArm64,
        _ => Convention::GoAmd64,
    }
}

/// The numbers `vlk_called` and the interpreter return as floats, and the helpers that
/// read and write the running goroutine.
pub fn support(isa: Isa) -> String {
    let goroutine = go_convention(isa).goroutine().expect("a Go convention");
    let bits = |of: fn(f64) -> u64| {
        FLOATS
            .iter()
            .map(|value| format!("0x{:x}ULL", of(*value)))
            .collect::<Vec<_>>()
            .join(", ")
    };
    format!(
        "static const uint64_t vlk_floats[2][{}] = {{{{{}}}, {{{}}}}};\n#define VLK_NOTED {NOTED}\n{STUB}\
         uint64_t vlk_goroutine(void) {{ return vlk_hash(vlk_seed ^ vlk_ordinal, 0x{:x}); }}\n\
         void vlk_set_goroutine(uint64_t value) {{\n    \
         vlk_called(0x{GOROUTINE_SET:x}ULL, 0, 0, 0, (struct vlk_argument[]){{{{64, value}}, {{0, 0}}}});\n}}\n",
        FLOATS.len(),
        bits(|value| u64::from((value as f32).to_bits())),
        bits(f64::to_bits),
        result_key(goroutine),
    )
}

/// What the interpreter hashes for the result a call leaves in `register`.
fn result_key(register: RegisterIndex) -> u64 {
    0x2_0000 + u64::from(register)
}

/// `ir` with each change of the running goroutine noted as a call, where it has any.
pub fn noting_goroutine(ir: &FunctionIr) -> Option<FunctionIr> {
    let register = ir.declaration.convention.goroutine()?;
    let sets =
        |stmt: &Stmt| matches!(&stmt.kind, StmtKind::Assign { dest, .. } if dest.index == register);
    if !ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(sets)
    {
        return None;
    }
    let mut noting = ir.clone();
    for block in &mut noting.code.blocks {
        block.stmts = std::mem::take(&mut block.stmts)
            .into_iter()
            .flat_map(|stmt| {
                let note = sets(&stmt).then(|| Stmt {
                    at: stmt.at,
                    kind: StmtKind::Call(Box::new(Call {
                        target: Some(GOROUTINE_SET),
                        args: Some(vec![Expr::reg(register, 64)]),
                        clobbers: Some(Registers::default()),
                        ..Call::new(CallKind::Invoke, ir.declaration.convention)
                    })),
                });
                std::iter::once(stmt).chain(note)
            })
            .collect();
    }
    Some(noting)
}

const STUB: &str = r#"
struct vlk_argument { uint32_t bits; uint64_t value; };
static uint64_t vlk_called(uint64_t target, uint64_t key, unsigned bits, uint64_t mask,
                           const struct vlk_argument *arguments) {
    uint64_t value = vlk_hash(vlk_seed ^ ++vlk_ordinal, key);
    if (vlk_ordinal <= VLK_NOTED) {
        vlk_noted += snprintf(vlk_notes + vlk_noted, sizeof vlk_notes - vlk_noted,
                              " @%" PRIx64, target);
        for (; arguments->bits; arguments++) {
            vlk_noted += snprintf(vlk_notes + vlk_noted, sizeof vlk_notes - vlk_noted,
                                  " %u:%" PRIx64, arguments->bits, arguments->value);
        }
    }
    if (bits) {
        value = vlk_floats[bits == 64][value % (sizeof *vlk_floats / sizeof **vlk_floats)];
    }
    return value & mask;
}
#define VLK_ARGUMENT(x) __extension__({ \
    __auto_type vlk_x = (x); \
    struct vlk_argument vlk_a = {8 * sizeof vlk_x, 0}; \
    __builtin_memcpy(&vlk_a.value, &vlk_x, sizeof vlk_x < 8 ? sizeof vlk_x : 8); \
    vlk_a; \
})
#define VLK_PARENTHESES ()
#define VLK_SCAN(...) VLK_SCAN2(VLK_SCAN2(VLK_SCAN2(__VA_ARGS__)))
#define VLK_SCAN2(...) VLK_SCAN1(VLK_SCAN1(VLK_SCAN1(__VA_ARGS__)))
#define VLK_SCAN1(...) VLK_SCAN0(VLK_SCAN0(VLK_SCAN0(__VA_ARGS__)))
#define VLK_SCAN0(...) __VA_ARGS__
#define VLK_ARGUMENTS(...) __VA_OPT__(VLK_SCAN(VLK_NEXT(__VA_ARGS__)))
#define VLK_NEXT(x, ...) VLK_ARGUMENT(x), __VA_OPT__(VLK_AGAIN VLK_PARENTHESES (__VA_ARGS__))
#define VLK_AGAIN() VLK_NEXT
"#;

/// A call as one side made it: where it goes, and how many bits of each
/// argument it gives.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Called {
    pub target: u64,
    pub arguments: Vec<(u32, u64)>,
}

/// What a call of a function returns, and where.
struct Answer {
    /// The registers of the result, the low half first.
    registers: Vec<RegisterIndex>,
    float: Option<Precision>,
    mask: u64,
    /// The bits above a narrow result, where the convention does not say what is there.
    open: u64,
}

fn low_bits(bits: u32) -> u64 {
    if bits >= 64 {
        u64::MAX
    } else {
        (1 << bits) - 1
    }
}

impl Answer {
    /// The answer of the function at `address`, declared to return `ty`.
    fn of(ir: &FunctionIr, address: u64, ty: &str) -> Self {
        let declared = CType::Named(ty.to_owned());
        let float = declared.precision();
        let mut registers = Vec::new();
        let mut open = 0;
        for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
            if let Some(Call {
                outputs,
                convention,
                ..
            }) = stmt.call()
                && target(ir, stmt) == Some(address)
            {
                let floats = convention.float_arguments();
                let passed: Vec<RegisterIndex> = convention
                    .results()
                    .iter()
                    .copied()
                    .filter(|register| outputs.iter().any(|output| output.register == *register))
                    .collect();
                let own = |register: &RegisterIndex| floats.contains(register) == float.is_some();
                registers = match passed.iter().any(own) {
                    true => passed.into_iter().filter(own).collect(),
                    false => passed,
                };
                if !registers.is_empty() {
                    if let Some((bits, _)) = declared.integer()
                        && convention.result_extension(&declared).is_none()
                    {
                        open = !low_bits(bits);
                    }
                    break;
                }
            }
        }
        let narrow = vlk::arch::pointer_bytes(ir.isa) == 4
            && registers
                .first()
                .is_some_and(|register| vlk::arch::register_bits(ir.isa, *register) == 32);
        // A call may leave both registers changed where only the first is the result.
        let wide = matches!(ty, "int64_t" | "uint64_t")
            || ty.contains("long long")
            || float == Some(Precision::Double);
        let pair = narrow && wide;
        registers.truncate(1 + usize::from(pair));
        if ir.big_endian {
            registers.reverse();
        }
        let mask = match ty {
            "bool" | "_Bool" => 1,
            _ if narrow && registers.len() == 1 => 0xffff_ffff,
            _ => u64::MAX,
        };
        Self {
            registers,
            float,
            mask,
            open: open & mask,
        }
    }

    fn key(&self) -> u64 {
        result_key(self.registers.first().copied().unwrap_or_default())
    }

    fn value(&self, seed: u64, ordinal: u64) -> u64 {
        let value = eval::hash(seed ^ ordinal, self.key());
        let pick = FLOATS[value as usize % FLOATS.len()];
        self.mask
            & match self.float {
                Some(Precision::Single) => u64::from((pick as f32).to_bits()),
                Some(Precision::Double) => pick.to_bits(),
                None => value,
            }
    }
}

/// Where a direct call goes.
fn target(ir: &FunctionIr, stmt: &Stmt) -> Option<u64> {
    match &stmt.kind {
        StmtKind::Call(call)
            if let Call {
                target: Some(target),
                through: None,
                ..
            } = &**call =>
        {
            Some(vlk::arch::code_address(ir.isa, *target))
        }
        _ => None,
    }
}

/// Whether a trap follows every call of the function at `address`, as the
/// lifter ends a call that does not return.
fn never_returns(ir: &FunctionIr, address: u64) -> bool {
    let mut calls = ir
        .code
        .blocks
        .iter()
        .flat_map(|block| {
            let next = block.stmts.iter().skip(1).map(Some).chain([None]);
            block.stmts.iter().zip(next)
        })
        .filter(|(stmt, _)| target(ir, stmt) == Some(address))
        .peekable();
    calls.peek().is_some()
        && calls.all(|(_, next)| next.is_some_and(|next| matches!(next.kind, StmtKind::Trap(_))))
}

/// The names the printed code gives the functions `ir` calls, or why its
/// calls do not compare.
pub fn callees(
    binary: &Binary,
    ir: &FunctionIr,
    code: &str,
) -> Result<BTreeMap<String, u64>, &'static str> {
    let mut callees = BTreeMap::new();
    let names = identifiers(code);
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        let Some(Call { args, .. }) = stmt.call() else {
            continue;
        };
        let Some(address) = target(ir, stmt) else {
            return Err("calls through a pointer");
        };
        if args.is_none() {
            return Err("calls the system");
        }
        let symbol = binary
            .image()
            .functions
            .get(&address)
            .and_then(|function| function.name.as_deref())
            .map(vlk::types::sanitize);
        let Some(name) = symbol
            .into_iter()
            .chain([format!("sub_{address:x}")])
            .find(|name| names.contains(name))
        else {
            return Err("calls a function the printed code does not name");
        };
        let ty = result_type(code, &name).ok_or("calls a function it does not declare")?;
        if ty.contains("struct ") || ty.contains("union ") {
            return Err("calls a function that returns a structure");
        }
        callees.insert(name, address);
    }
    if !callees.is_empty() && !declared_functions(code).is_empty() {
        return Err("takes a function's address");
    }
    Ok(callees)
}

/// The type the printed code declares or defines `name` to return.
fn result_type(code: &str, name: &str) -> Option<String> {
    code.lines()
        .filter(|line| !line.starts_with(char::is_whitespace))
        .filter(|line| line.ends_with(");") || line.ends_with(") {"))
        .find_map(|line| {
            let line = super::after_attribute(line);
            let before = &line[..line.find(&format!("{name}("))?];
            before.ends_with([' ', '*']).then(|| {
                let ty = before.trim();
                let ty = ty.strip_prefix("_Noreturn ").unwrap_or(ty);
                ty.trim_start_matches("extern ").to_owned()
            })
        })
}

/// `code`, whose function is named `vlk_f{index}`, with each callee a
/// macro that calls the stub.
pub fn bound(candidate: &Candidate, code: String, index: usize) -> String {
    if candidate.callees.is_empty() {
        return code;
    }
    let mut stubs = String::new();
    let mut renamed = code;
    for (name, address) in &candidate.callees {
        let ty = result_type(&candidate.code, name).expect("a declared callee");
        let answer = Answer::of(&candidate.ir, *address, &ty);
        let stub = format!("vlk_c{index}_{name}");
        renamed = replace_c_identifier(&renamed, name, &stub);
        let (convert, bits) = match answer.float {
            Some(Precision::Single) => ("vlk_to_float".to_owned(), 32),
            Some(Precision::Double) => ("vlk_to_double".to_owned(), 64),
            None if ty.ends_with('*') => (format!("({ty})(uintptr_t)"), 0),
            None => (format!("({ty})"), 0),
        };
        // The run ends at the call once it is recorded.
        let (begin, end) = if never_returns(&candidate.ir, *address) {
            ("({ __auto_type vlk_r = ", "; __builtin_trap(); vlk_r; })")
        } else {
            ("", "")
        };
        writeln!(
            stubs,
            "#define {stub}(...) ({convert}({begin}vlk_called(0x{address:x}ULL, 0x{:x}ULL, {bits}, 0x{:x}ULL, (struct vlk_argument[]){{VLK_ARGUMENTS(__VA_ARGS__) {{0, 0}}}}){end}))",
            answer.key(),
            answer.mask
        )
        .expect("writing to a String");
    }
    let definition = format!("vlk_f{index}(");
    let mut out = String::new();
    for line in renamed.lines() {
        if line.ends_with('{') && line.contains(&definition) {
            out.push_str(&std::mem::take(&mut stubs));
        }
        out.push_str(line);
        out.push('\n');
    }
    out
}

/// Notes the calls the interpreter makes, and answers them.
pub struct Noted<'a> {
    ir: &'a FunctionIr,
    seed: u64,
    ordinal: u64,
    answers: BTreeMap<u64, Answer>,
    /// Whether the bits a convention leaves open are the opposite ones.
    inverted: bool,
    /// The bits of each argument by the instruction that calls; 0 of one
    /// with no defined value.
    widths: BTreeMap<Option<u64>, Vec<u32>>,
    pub calls: Vec<Called>,
    /// Whether a call passes the address of a local, which differs in the
    /// printed code.
    pub local: bool,
}

impl<'a> Noted<'a> {
    pub fn new(candidate: &'a Candidate, ir: &'a FunctionIr, seed: u64, inverted: bool) -> Self {
        let mut widths: BTreeMap<Option<u64>, Vec<u32>> = BTreeMap::new();
        for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
            let at = &stmt.at;
            let Some(Call {
                args: Some(args), ..
            }) = stmt.call()
            else {
                continue;
            };
            let bits = args.iter().map(|arg| match arg {
                Expr::Apply {
                    op: Operation::Undefined,
                    ..
                } => 0,
                // A constant has no width of its own: all of it is passed.
                _ => match vlk::ir::semantics::width(arg) {
                    0 => 64,
                    bits => bits.min(64),
                },
            });
            widths
                .entry(*at)
                .and_modify(|known| {
                    for (known, bits) in known.iter_mut().zip(bits.clone()) {
                        *known = bits.min(*known);
                    }
                })
                .or_insert_with(|| bits.collect());
        }
        let answers = candidate
            .callees
            .iter()
            .map(|(name, address)| {
                let ty = result_type(&candidate.code, name).expect("a declared callee");
                (*address, Answer::of(ir, *address, &ty))
            })
            .collect();
        Self {
            ir,
            seed,
            ordinal: 0,
            answers,
            inverted,
            widths,
            calls: Vec::new(),
            local: false,
        }
    }
}

impl Noted<'_> {
    /// Whether a callee's result has bits its convention leaves open.
    pub fn leaves_open(&self) -> bool {
        self.answers.values().any(|answer| answer.open != 0)
    }
}

impl eval::Observer for Noted<'_> {
    fn call(&mut self, call: &eval::Call, at: Option<u64>, _: &dyn eval::CallState) {
        self.ordinal += 1;
        if self.ordinal > NOTED {
            return;
        }
        let widths = self.widths.get(&at);
        let arguments: Vec<(u32, u64)> = call
            .arguments
            .iter()
            .enumerate()
            .map(|(position, value)| {
                let bits = widths.and_then(|widths| widths.get(position).copied());
                let bits = bits.unwrap_or(64);
                (bits, value & low_bits(bits))
            })
            .collect();
        self.local |= arguments
            .iter()
            .any(|(_, value)| eval::in_stack(*value, self.ir.isa));
        self.calls.push(Called {
            target: call.target.unwrap_or_default(),
            arguments,
        });
    }

    fn result(&mut self, target: Option<u64>, register: RegisterIndex, value: u64) -> u64 {
        let Some(answer) = target.and_then(|target| self.answers.get(&target)) else {
            return value;
        };
        let mut whole = answer.value(self.seed, self.ordinal);
        if self.inverted {
            whole ^= answer.open;
        }
        if answer
            .float
            .is_some_and(|precision| precision.held(self.ir.isa, self.ir.float_abi) != precision)
        {
            whole = as_double(whole);
        }
        match answer.registers.as_slice() {
            [first, _] if *first == register => whole & 0xffff_ffff,
            [_, second] if *second == register => whole >> 32,
            [only] if *only == register => whole,
            _ => value,
        }
    }
}

/// The calls a run of the printed code notes after its result.
pub fn parse<'a>(words: impl Iterator<Item = &'a str>) -> Vec<Called> {
    let hex = |word: &str| u64::from_str_radix(word, 16).expect("a hex value");
    let mut calls: Vec<Called> = Vec::new();
    for word in words {
        if let Some(target) = word.strip_prefix('@') {
            calls.push(Called {
                target: hex(target),
                arguments: Vec::new(),
            });
        } else {
            let (bits, value) = word.split_once(':').expect("an argument");
            let call = calls.last_mut().expect("a call before its arguments");
            call.arguments
                .push((bits.parse().expect("a width"), hex(value)));
        }
    }
    calls
}

/// Whether the printed code makes the calls the interpreter does. Both give
/// an argument at the narrower of their widths. The printed code leaves out the last
/// arguments where they have no defined value.
pub fn same(printed: &[Called], interpreted: &[Called]) -> bool {
    printed.len() == interpreted.len()
        && printed.iter().zip(interpreted).all(|(ran, wanted)| {
            ran.target == wanted.target
                && wanted
                    .arguments
                    .get(ran.arguments.len()..)
                    .is_some_and(|rest| rest.iter().all(|(bits, _)| *bits == 0))
                && ran.arguments.iter().zip(&wanted.arguments).all(
                    |(&(printed, ran), &(bits, wanted))| {
                        (ran ^ wanted) & low_bits(bits.min(printed)) == 0
                            || super::same_float(ran, wanted, bits.min(printed))
                    },
                )
        })
}

pub fn shown(calls: &[Called]) -> String {
    let mut text = String::new();
    for call in calls {
        let arguments: Vec<String> = call
            .arguments
            .iter()
            .map(|(bits, value)| format!("0x{:x}", value & low_bits(*bits)))
            .collect();
        write!(text, " 0x{:x}({})", call.target, arguments.join(", "))
            .expect("writing to a String");
    }
    text
}
