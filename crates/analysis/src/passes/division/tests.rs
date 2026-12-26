use super::recover_divisions;
use crate::analysis::analyze;
use vlk_arch::arch::RegisterIndex;
use vlk_base::target::Isa;
use vlk_ir::ir::semantics::{evaluate, mask, sign_extend};
use vlk_ir::ir::{BinOp, Cond, Expr, FunctionIr, RegRef, Stmt, StmtKind};
use vlk_loader::loader::{Function, Image};

fn analyzed(isa: Isa, code: Vec<u8>) -> String {
    let function = Function {
        addr: 0,
        size: Some(code.len() as u64),
        size_estimated: false,
        name: None,
        aliases: Vec::new(),
        library: None,
        sources: Vec::new(),
    };
    let program = vlk_program::program::Program::new(Image::from_code(isa, 0, code));
    analyze(&program, &function, None)
        .expect("the code lifts")
        .ir
        .render()
}

fn words(words: &[u32]) -> Vec<u8> {
    words.iter().flat_map(|word| word.to_le_bytes()).collect()
}

#[test]
fn a_remainder_of_another_value_stays_a_subtraction() {
    // y = edi >> 1; edx = y - ((y + 2) / 3) * 3: the quotient divides y + 2.
    let code = vec![
        0x89, 0xfa, // mov edx, edi
        0xd1, 0xea, // shr edx, 1
        0x44, 0x8d, 0x4a, 0x02, // lea r9d, [rdx + 2]
        0x41, 0xba, 0xab, 0xaa, 0xaa, 0xaa, // mov r10d, 0xaaaaaaab
        0x4d, 0x0f, 0xaf, 0xd1, // imul r10, r9
        0x49, 0xc1, 0xea, 0x21, // shr r10, 0x21
        0x47, 0x8d, 0x0c, 0x52, // lea r9d, [r10 + r10 * 2]
        0x44, 0x29, 0xca, // sub edx, r9d
        0x89, 0xd0, // mov eax, edx
        0xc3, // ret
    ];
    let ir = analyzed(Isa::X86_64, code);
    assert!(!ir.contains('%'), "{ir}");
}

/// `AArch64` `x % 3` for signed `x`, multiplying the quotient back by `1 + 2^shift`.
fn signed_mod_three(shift: u32) -> String {
    let code: [u32; 9] = [
        0x528a_aac8,                 // mov  w8, #0x5556
        0x72aa_aaa8,                 // movk w8, #0x5555, lsl #16
        0x9b28_7c08,                 // smull x8, w0, w8
        0xd37f_fd09,                 // lsr  x9, x8, #63
        0xd360_fd08,                 // lsr  x8, x8, #32
        0x0b09_0108,                 // add  w8, w8, w9
        0x0b08_0108 | (shift << 10), // add  w8, w8, w8, lsl #shift
        0x4b08_0000,                 // sub  w0, w0, w8
        0xd65f_03c0,                 // ret
    ];
    analyzed(Isa::AArch64, words(&code))
}

#[test]
fn a_remainder_is_rewritten_only_when_its_multiplier_matches_the_magic() {
    for (name, shift, rewritten) in [
        ("the quotient times 3", 1, true),
        ("the quotient times 5", 2, false),
    ] {
        let ir = signed_mod_three(shift);
        assert_eq!(ir.contains("%s.32 #0x3"), rewritten, "{name}: {ir}");
        assert_eq!(ir.contains('%'), rewritten, "{name}: {ir}");
    }
}

pub(super) fn assign(index: RegisterIndex, width: u8, value: Expr) -> Stmt {
    Stmt::assign(RegRef::new(index, width), value)
}

pub(super) fn returned(mut stmts: Vec<Stmt>, value: Expr) -> FunctionIr {
    stmts.push(Stmt::ret(value));
    FunctionIr::single_block(Isa::AArch64, stmts)
}

pub(super) fn op(op: BinOp, a: Expr, b: Expr) -> Expr {
    Expr::inferred(op, a, b)
}

pub(super) fn by(operation: BinOp, a: Expr, b: u64) -> Expr {
    op(operation, a, Expr::number(b))
}

fn extended(value: Expr, bits: u8) -> Expr {
    Expr::SignExtend {
        value: Box::new(value),
        width: bits / 8,
    }
}

/// What a function of assignments returns for the value in register 0.
fn run(ir: &FunctionIr, x: u64) -> u64 {
    let mut registers = std::collections::HashMap::from([(0, x)]);
    for stmt in &ir.code.blocks[0].stmts {
        let read = |register: RegisterIndex| registers.get(&register).copied();
        match &stmt.kind {
            StmtKind::Assign { dest, value, .. } => {
                let value = evaluate(value, &read).expect("the operands are known");
                registers.insert(dest.index, value & mask(u32::from(dest.width)));
            }
            StmtKind::Ret { value, .. } => return evaluate(value, &read).expect("known"),
            _ => unreachable!("only assignments are built here"),
        }
    }
    unreachable!("the function returns")
}

/// The function after the pass, checked against itself before for each dividend.
fn recovered(ir: &FunctionIr, dividends: impl IntoIterator<Item = u64>) -> FunctionIr {
    let mut after = ir.clone();
    recover_divisions(&mut after);
    crate::passes::dce::dce(&mut after);
    if after.render() != ir.render() {
        for x in dividends {
            assert_eq!(
                run(&after, x),
                run(ir, x),
                "x={x:#x}\n{}\n{}",
                ir.render(),
                after.render()
            );
        }
    }
    after
}

/// The divisor of the only division in the returned value or in what it is computed from.
fn divisors(ir: &FunctionIr) -> Vec<(BinOp, u64)> {
    fn collect(expr: &Expr, found: &mut Vec<(BinOp, u64)>) {
        if let Expr::Bin {
            op: op @ (BinOp::DivS | BinOp::DivU | BinOp::ModS | BinOp::ModU),
            rhs,
            ..
        } = expr
            && let Expr::Const(divisor, _) = rhs.as_ref()
        {
            found.push((*op, *divisor));
        }
        for child in vlk_ir::ir::visit::children(expr) {
            collect(child, found);
        }
    }
    let mut found = Vec::new();
    for stmt in &ir.code.blocks[0].stmts {
        for operand in stmt.operands() {
            collect(operand, &mut found);
        }
    }
    found
}

/// The dividends near the ends of the ranges and near multiples of the divisor.
fn dividends(bits: u32, divisor: u64) -> Vec<u64> {
    let mut dividends = Vec::new();
    let ends = [0, 1 << (bits - 1), mask(bits)];
    let multiples = [1, 2, 3, mask(bits) / divisor, (mask(bits) >> 1) / divisor]
        .map(|quotient| divisor.wrapping_mul(quotient));
    for near in ends.into_iter().chain(multiples) {
        for apart in 0..=2u64 {
            dividends.push(near.wrapping_add(apart) & mask(bits));
            dividends.push(near.wrapping_sub(apart) & mask(bits));
            dividends.push(near.wrapping_neg().wrapping_add(apart) & mask(bits));
        }
    }
    dividends
}

/// The least multiplier and shift past `bits` that divide every unsigned value below two
/// to the power `bits`; the multiplier may have one bit more.
fn unsigned_multiplier(divisor: u64, bits: u32) -> (u128, u32) {
    let extra = 64 - (divisor - 1).leading_zeros();
    for extra in 0..=extra {
        let power = 1u128 << (bits + extra).min(127);
        let multiplier = power.div_ceil(u128::from(divisor));
        // The multiplier's excess over the reciprocal may not reach one in the range.
        let excess = multiplier * u128::from(divisor) - power;
        if excess <= 1 << extra && bits + extra < 128 {
            return (multiplier, extra);
        }
    }
    unreachable!("a multiplier of one more bit always does")
}

/// `x / divisor` for unsigned `x` in the ways compilers compute it.
pub(super) fn unsigned_quotients(divisor: u64, bits: u8) -> Vec<(Vec<Stmt>, Expr)> {
    let x = Expr::reg(0, bits);
    let (multiplier, shift) = unsigned_multiplier(divisor, u32::from(bits));
    let mut ways = Vec::new();
    let high = |value: Expr, multiplier: u64, width: u32| {
        if width == 64 {
            by(BinOp::MulHigh, value, multiplier)
        } else {
            by(
                BinOp::Shr,
                by(BinOp::Mul, value, multiplier),
                u64::from(width),
            )
        }
    };
    let width = u32::from(bits);
    if multiplier >> bits == 0 {
        ways.push((
            vec![
                assign(1, 64, high(x.clone(), multiplier as u64, width)),
                assign(2, 64, by(BinOp::Shr, Expr::reg(1, 64), u64::from(shift))),
            ],
            Expr::reg(2, 64),
        ));
        // The quotient in the register of the product.
        ways.push((
            vec![
                assign(1, 64, high(x.clone(), multiplier as u64, width)),
                assign(1, 64, by(BinOp::Shr, Expr::reg(1, 64), u64::from(shift))),
            ],
            Expr::reg(1, 64),
        ));
    } else {
        // The multiplier less its top bit, which is added back.
        ways.push((
            vec![
                assign(
                    1,
                    64,
                    high(x.clone(), multiplier as u64 & mask(width), width),
                ),
                assign(2, bits, op(BinOp::Sub, x.clone(), Expr::reg(1, bits))),
                assign(2, bits, by(BinOp::Shr, Expr::reg(2, bits), 1)),
                assign(
                    2,
                    bits,
                    op(BinOp::Add, Expr::reg(2, bits), Expr::reg(1, bits)),
                ),
                assign(
                    3,
                    bits,
                    by(BinOp::Shr, Expr::reg(2, bits), u64::from(shift - 1)),
                ),
            ],
            Expr::reg(3, bits),
        ));
    }
    if multiplier <= u128::from(u64::MAX / mask(width)) {
        ways.push((
            vec![assign(1, 64, by(BinOp::Mul, x.clone(), multiplier as u64))],
            by(BinOp::Shr, Expr::reg(1, 64), u64::from(width + shift)),
        ));
    }
    let even = divisor.trailing_zeros();
    if even > 0 && !divisor.is_power_of_two() {
        let odd = divisor >> even;
        let power = 1u128 << width;
        for shift in 0..=width {
            let multiplier = (power << shift).div_ceil(u128::from(odd));
            let excess = multiplier * u128::from(odd) - (power << shift);
            if multiplier < power && excess <= 1 << (shift + even) {
                ways.push((
                    vec![
                        assign(1, bits, by(BinOp::Shr, x, u64::from(even))),
                        assign(1, 64, high(Expr::reg(1, bits), multiplier as u64, width)),
                    ],
                    by(BinOp::Shr, Expr::reg(1, 64), u64::from(shift)),
                ));
                break;
            }
        }
    }
    ways
}

/// `x / divisor` for signed `x` in the ways compilers compute it.
pub(super) fn signed_quotients(divisor: i64, bits: u8) -> Vec<(Vec<Stmt>, Expr)> {
    let width = u32::from(bits);
    let x = Expr::reg(0, bits);
    let magnitude = divisor.unsigned_abs();
    let register = if bits == 64 { 64 } else { 32 };
    let sign = |value: Expr, from: u32| by(BinOp::Shr, value, u64::from(from - 1));
    let mut ways = Vec::new();
    if magnitude.is_power_of_two() {
        let shift = u64::from(magnitude.trailing_zeros());
        let x = if bits < 32 { extended(x, bits) } else { x };
        let start = assign(1, register, x);
        let x = Expr::reg(1, register);
        let finish = |biased: Expr| {
            let quotient = by(BinOp::Sar, biased, shift);
            if divisor < 0 {
                op(BinOp::Sub, Expr::number(0), quotient)
            } else {
                quotient
            }
        };
        ways.push((
            vec![
                start.clone(),
                assign(2, register, by(BinOp::Add, x.clone(), magnitude - 1)),
                assign(
                    3,
                    register,
                    Expr::choice(
                        Cond::Lt,
                        x.clone(),
                        Expr::number(0),
                        Expr::reg(2, register),
                        x.clone(),
                    ),
                ),
                assign(4, register, finish(Expr::reg(3, register))),
            ],
            Expr::reg(4, register),
        ));
        let bias = by(
            BinOp::Shr,
            by(
                BinOp::And,
                by(BinOp::Sar, x.clone(), u64::from(register) - 1),
                mask(u32::from(register)),
            ),
            u64::from(register) - shift,
        );
        ways.push((
            vec![
                start,
                assign(2, register, bias),
                assign(2, register, op(BinOp::Add, Expr::reg(2, register), x)),
                assign(4, register, finish(Expr::reg(2, register))),
            ],
            Expr::reg(4, register),
        ));
        return ways;
    }
    // The least shift whose multiplier's excess stays below one in the range.
    let half = 1u128 << (width - 1);
    let (multiplier, shift) = (0..width)
        .find_map(|shift| {
            let power = 1u128 << (width + shift);
            let multiplier = power / u128::from(magnitude) + 1;
            let excess = multiplier * u128::from(magnitude) - power;
            // The negative of the multiplier is rounded down for the least dividend.
            let fits = excess * half < power || divisor > 0 && excess * half == power;
            (fits && multiplier < 1 << width).then_some((multiplier, shift))
        })
        .expect("a multiplier of the dividend's width always does");
    let negated = |multiplier: u128| {
        if divisor < 0 {
            multiplier.wrapping_neg() & u128::from(mask(width))
        } else {
            multiplier
        }
    };
    let multiplier = negated(multiplier) as u64;
    let signed_multiplier = sign_extend(multiplier, width);
    let product = if bits == 64 {
        by(BinOp::MulHighS, x.clone(), multiplier)
    } else {
        by(
            BinOp::Sar,
            by(
                BinOp::Mul,
                extended(x.clone(), bits),
                signed_multiplier as u64,
            ),
            u64::from(width),
        )
    };
    let wide = if bits < 32 { extended(x, bits) } else { x };
    let mut stmts = vec![assign(1, register, product)];
    // A multiplier whose sign is not the divisor's had it changed by the width it has.
    if (signed_multiplier < 0) != (divisor < 0) {
        let correction = if divisor > 0 { BinOp::Add } else { BinOp::Sub };
        stmts.push(assign(
            1,
            register,
            op(correction, Expr::reg(1, register), wide),
        ));
    }
    let high = Expr::reg(1, register);
    let main = by(BinOp::Sar, high.clone(), u64::from(shift));
    for sign in [
        sign(high, u32::from(register)),
        sign(Expr::reg(2, register), u32::from(register)),
    ] {
        let mut stmts = stmts.clone();
        stmts.push(assign(2, register, main.clone()));
        stmts.push(assign(3, register, sign));
        ways.push((
            [
                stmts,
                vec![assign(
                    3,
                    register,
                    op(BinOp::Add, Expr::reg(2, register), Expr::reg(3, register)),
                )],
            ]
            .concat(),
            Expr::reg(3, register),
        ));
    }
    ways
}

fn divisors_of(bits: u8) -> Vec<u64> {
    let top = mask(u32::from(bits) - 1);
    if bits == 8 {
        return (2..=top).collect();
    }
    let mut divisors: Vec<u64> = (2..=130).collect();
    for power in 7..u32::from(bits) - 1 {
        divisors.extend([(1 << power) - 1, 1 << power, (1 << power) + 1]);
    }
    let mut ten = 1000u64;
    while ten <= top {
        divisors.push(ten);
        ten = ten.saturating_mul(10);
    }
    // Divisors with no pattern.
    let mut seed = 0x9e37_79b9_7f4a_7c15u64;
    for _ in 0..200 {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        divisors.push((seed & top).max(2));
    }
    divisors.extend([top - 1, top]);
    divisors
}

pub(super) fn with_remainder(
    (mut stmts, quotient): (Vec<Stmt>, Expr),
    divisor: u64,
    signed: bool,
    bits: u8,
) -> FunctionIr {
    let register = if bits == 64 { 64 } else { 32 };
    let x = Expr::reg(0, bits);
    let x = if signed && bits < 32 {
        extended(x, bits)
    } else {
        x
    };
    stmts.push(assign(8, register, quotient));
    stmts.push(assign(
        9,
        register,
        by(BinOp::Mul, Expr::reg(8, register), divisor),
    ));
    stmts.push(assign(
        9,
        register,
        op(BinOp::Sub, x, Expr::reg(9, register)),
    ));
    returned(stmts, Expr::reg(9, register))
}

#[test]
fn unsigned_quotients_and_remainders_are_found_for_every_divisor() {
    for bits in [8u8, 16, 32, 64] {
        for divisor in divisors_of(bits) {
            if divisor.is_power_of_two() {
                continue;
            }
            let inputs = || {
                if bits == 8 {
                    (0..256).collect()
                } else {
                    dividends(u32::from(bits), divisor)
                }
            };
            for (way, (stmts, value)) in unsigned_quotients(divisor, bits).into_iter().enumerate() {
                let whole = with_remainder((stmts.clone(), value.clone()), divisor, false, bits);
                let after = recovered(&returned(stmts, value), inputs());
                assert!(
                    divisors(&after).contains(&(BinOp::DivU, divisor)),
                    "{bits} bits, way {way}, {divisor}: {}",
                    after.render()
                );
                let after = recovered(&whole, inputs());
                assert!(
                    divisors(&after).contains(&(BinOp::ModU, divisor)),
                    "{bits} bits, way {way}, % {divisor}: {}",
                    after.render()
                );
            }
        }
    }
}

#[test]
fn signed_quotients_and_remainders_are_found_for_every_divisor() {
    for bits in [8u8, 16, 32, 64] {
        for magnitude in divisors_of(bits) {
            for divisor in [magnitude as i64, -(magnitude as i64)] {
                let inputs = || {
                    if bits == 8 {
                        (0..256).collect()
                    } else {
                        dividends(u32::from(bits), magnitude)
                    }
                };
                let ways = signed_quotients(divisor, bits);
                for (way, (stmts, value)) in ways.into_iter().enumerate() {
                    let whole =
                        with_remainder((stmts.clone(), value.clone()), divisor as u64, true, bits);
                    let after = recovered(&returned(stmts, value), inputs());
                    let expected = |found: &(BinOp, u64), op: BinOp, divisor: i64| {
                        let width = if bits == 64 { 64 } else { 32 };
                        found.0 == op && (found.1 ^ divisor as u64) & mask(width) == 0
                    };
                    assert!(
                        divisors(&after)
                            .iter()
                            .any(|found| expected(found, BinOp::DivS, divisor)),
                        "{bits} bits, way {way}, {divisor}: {}",
                        after.render()
                    );
                    let after = recovered(&whole, inputs());
                    assert!(
                        divisors(&after).iter().any(|found| expected(
                            found,
                            BinOp::ModS,
                            magnitude as i64
                        )),
                        "{bits} bits, way {way}, % {divisor}: {}",
                        after.render()
                    );
                }
            }
        }
    }
}

#[test]
fn narrow_quotients_and_remainders_agree_for_every_dividend() {
    let check = |bits: u8, divisor: u64| {
        let agree = |name: String, before: FunctionIr| {
            // The rest of the register is not the dividend's.
            let above = !mask(u32::from(bits));
            let inputs = (0..=mask(u32::from(bits))).flat_map(|x| [x, x | above]);
            let after = recovered(&before, inputs);
            assert_ne!(before.render(), after.render(), "{name}: nothing was found");
        };
        for (way, (stmts, value)) in unsigned_quotients(divisor, bits).into_iter().enumerate() {
            let name = format!("unsigned {bits}/{divisor}/{way}");
            let whole = with_remainder((stmts.clone(), value.clone()), divisor, false, bits);
            agree(format!("{name}/quotient"), returned(stmts, value));
            agree(format!("{name}/remainder"), whole);
        }
        for divisor in [divisor as i64, -(divisor as i64)] {
            for (way, (stmts, value)) in signed_quotients(divisor, bits).into_iter().enumerate() {
                let name = format!("signed {bits}/{divisor}/{way}");
                let whole =
                    with_remainder((stmts.clone(), value.clone()), divisor as u64, true, bits);
                agree(format!("{name}/quotient"), returned(stmts, value));
                agree(format!("{name}/remainder"), whole);
            }
        }
    };
    std::thread::scope(|scope| {
        for (bits, divisors) in [
            (8, [3, 5, 6, 7, 10, 14, 25, 100, 127]),
            (16, [3, 7, 10, 14, 100, 641, 1000, 10_000, 32_767]),
        ] {
            for divisor in divisors {
                scope.spawn(move || check(bits, divisor));
            }
        }
    });
}

/// Every multiplier and shift for a dividend of seven or eight bits, with every correction:
/// what is taken for a quotient is one for every dividend.
#[test]
fn nothing_but_quotients_becomes_a_division() {
    let mut taken = 0;
    for signed in [false, true] {
        let x = Expr::reg(0, 8);
        let x = if signed { extended(x, 8) } else { x };
        for multiplier in 1..=300u64 {
            for shift in 7..=12u64 {
                let main = by(BinOp::Sar, by(BinOp::Mul, x.clone(), multiplier), shift);
                for correction in [
                    None,
                    Some(by(BinOp::Shr, x.clone(), 63)),
                    Some(by(BinOp::Shr, Expr::reg(1, 64), 63)),
                    Some(Expr::number(1)),
                    Some(x.clone()),
                ] {
                    let mut stmts = vec![assign(1, 64, main.clone())];
                    if let Some(correction) = correction {
                        stmts.push(assign(1, 64, op(BinOp::Add, Expr::reg(1, 64), correction)));
                    }
                    let ir = returned(stmts, Expr::reg(1, 64));
                    let after = recovered(&ir, 0..256);
                    taken += usize::from(!divisors(&after).is_empty());
                }
            }
        }
    }
    assert!(taken > 100, "{taken} quotients");
}

#[test]
fn a_multiply_by_a_magic_number_and_a_shift_is_a_division() {
    // A multiplier one off the magic number for 3 divides no value exactly.
    let value = by(BinOp::And, Expr::reg(0, 64), 0xffff_ffff);
    for (magic, shift, divisor) in [
        (0xaaaa_aaab, 33, Some(3)),
        (0xcccc_cccd, 35, Some(10)),
        (6_700_417, 32, Some(641)),
        (0xaaaa_aaac, 33, None),
    ] {
        let product = by(BinOp::Mul, value.clone(), magic);
        let ir = returned(Vec::new(), by(BinOp::Shr, product, shift));
        let after = recovered(&ir, dividends(32, divisor.unwrap_or(3)));
        let expected: Vec<_> = divisor.map(|by| (BinOp::DivU, by)).into_iter().collect();
        assert_eq!(divisors(&after), expected, "{}", after.render());
    }
}

#[test]
fn a_value_masked_to_no_bits_is_zero() {
    let masked = by(BinOp::And, by(BinOp::Mul, Expr::reg(0, 32), 3), 0);
    for (mut stmts, quotient) in unsigned_quotients(10, 32) {
        stmts.push(assign(9, 64, op(BinOp::Add, quotient, masked.clone())));
        let after = recovered(&returned(stmts, Expr::reg(9, 64)), dividends(32, 10));
        assert_eq!(divisors(&after), [(BinOp::DivU, 10)], "{}", after.render());
    }
}

#[test]
fn an_operand_wider_than_a_register_is_cut_to_64_bits() {
    let mut graph = super::value::Graph::default();
    let wide = graph.leaf(128);
    assert_eq!(graph.bits(wide), 64);
    let three = graph.constant(3);
    let shifted = graph.bin(BinOp::Sar, 80, wide, three);
    assert_eq!(graph.bits(shifted), 64);
    assert_eq!(shifted, graph.bin(BinOp::Sar, 64, wide, three));
    let narrow = graph.select(Cond::Lt, 64, [wide, three], [wide, three]);
    let chosen = graph.select(Cond::Lt, 128, [wide, three], [wide, three]);
    assert_eq!(chosen, narrow);
}

#[test]
fn a_quotient_read_again_or_in_its_products_register_is_found() {
    // x % 10 + x, and q in the register of the product.
    let ir = returned(
        vec![
            assign(
                1,
                64,
                by(BinOp::MulHigh, Expr::reg(0, 64), 0xcccc_cccc_cccc_cccd),
            ),
            assign(1, 64, by(BinOp::Shr, Expr::reg(1, 64), 3)),
            assign(2, 64, by(BinOp::Mul, Expr::reg(1, 64), 10)),
            assign(2, 64, op(BinOp::Sub, Expr::reg(0, 64), Expr::reg(2, 64))),
            assign(3, 64, op(BinOp::Add, Expr::reg(2, 64), Expr::reg(1, 64))),
        ],
        op(BinOp::Add, Expr::reg(3, 64), Expr::reg(0, 64)),
    );
    let after = recovered(&ir, dividends(64, 10));
    assert_eq!(
        divisors(&after),
        [(BinOp::DivU, 10), (BinOp::ModU, 10)],
        "{}",
        after.render()
    );
}

#[test]
fn a_scaled_quotient_leaves_its_remainder() {
    // shr rdx, 2; and rdx, -2; lea rdx, [rdx + rdx * 4]; sub rax, rdx
    let ir = returned(
        vec![
            assign(
                1,
                64,
                by(BinOp::MulHigh, Expr::reg(0, 64), 0xcccc_cccc_cccc_cccd),
            ),
            assign(
                1,
                64,
                by(BinOp::And, by(BinOp::Shr, Expr::reg(1, 64), 2), !1),
            ),
            assign(
                1,
                64,
                op(
                    BinOp::Add,
                    Expr::reg(1, 64),
                    by(BinOp::Mul, Expr::reg(1, 64), 4),
                ),
            ),
        ],
        op(BinOp::Sub, Expr::reg(0, 64), Expr::reg(1, 64)),
    );
    let after = recovered(&ir, dividends(64, 10));
    assert_eq!(divisors(&after), [(BinOp::ModU, 10)], "{}", after.render());
}

#[test]
fn a_dividend_written_over_is_kept() {
    let ir = returned(
        vec![
            assign(1, 64, by(BinOp::Mul, Expr::reg(0, 32), 0xaaaa_aaab)),
            assign(0, 64, by(BinOp::Mul, Expr::reg(0, 64), 5)),
            assign(1, 64, by(BinOp::Shr, Expr::reg(1, 64), 33)),
        ],
        op(BinOp::Add, Expr::reg(1, 64), Expr::reg(0, 64)),
    );
    let after = recovered(&ir, dividends(32, 3));
    assert_eq!(divisors(&after), [(BinOp::DivU, 3)], "{}", after.render());
}

#[test]
fn a_dividend_is_taken_from_what_is_set_on_every_way_to_the_division() {
    let block = |start, stmts| vlk_ir::ir::Block { start, stmts };
    let low = || by(BinOp::And, Expr::reg(0, 64), 0xffff_ffff);
    let quotient = || {
        vec![
            assign(1, 64, by(BinOp::Mul, low(), 0xaaaa_aaab)),
            assign(0, 64, Expr::number(9)),
            assign(1, 64, by(BinOp::Shr, Expr::reg(1, 64), 33)),
        ]
    };
    // The other way holds the dividend in a register or only computes it.
    for other in [
        assign(1, 64, low()),
        assign(1, 64, by(BinOp::Add, low(), 1)),
    ] {
        let mut ir = returned(Vec::new(), Expr::reg(1, 64));
        let exit = std::mem::take(&mut ir.code.blocks[0].stmts);
        *ir.code.blocks = vec![
            block(
                0,
                vec![Stmt::brif(Cond::Eq, Expr::reg(2, 64), Expr::number(0), 8)],
            ),
            block(4, [quotient(), vec![Stmt::branch(12)]].concat()),
            block(8, vec![other]),
            block(12, exit),
        ];
        let before = ir.clone();
        recover_divisions(&mut ir);
        assert!(ir.render().contains("/ #0x3"), "{}", ir.render());
        // What runs on the way through the division.
        let way = |ir: &FunctionIr| {
            let stmts = [0, 1, 3]
                .iter()
                .flat_map(|block| &ir.code.blocks[*block].stmts);
            let kept =
                |stmt: &&Stmt| matches!(stmt.kind, StmtKind::Assign { .. } | StmtKind::Ret { .. });
            FunctionIr::single_block(Isa::AArch64, stmts.filter(kept).cloned().collect())
        };
        let (before, after) = (way(&before), way(&ir));
        for x in dividends(32, 3) {
            assert_eq!(run(&after, x), run(&before, x), "{x:#x}\n{}", ir.render());
        }
    }
}

#[test]
fn a_multiplier_set_before_a_loop_is_known_in_it() {
    let block = |start, stmts| vlk_ir::ir::Block { start, stmts };
    let mut ir = returned(Vec::new(), Expr::reg(1, 64));
    let exit = std::mem::take(&mut ir.code.blocks[0].stmts);
    *ir.code.blocks = vec![
        block(0, vec![assign(5, 64, Expr::number(0xcccc_cccc_cccc_cccd))]),
        block(
            4,
            vec![
                assign(
                    1,
                    64,
                    op(BinOp::MulHigh, Expr::reg(0, 64), Expr::reg(5, 64)),
                ),
                assign(0, 64, by(BinOp::Shr, Expr::reg(1, 64), 3)),
                Stmt::brif(Cond::Ne, Expr::reg(0, 64), Expr::number(0), 4),
            ],
        ),
        block(8, exit),
    ];
    recover_divisions(&mut ir);
    assert!(ir.render().contains("/ #0xa"), "{}", ir.render());
}

#[test]
fn a_quotient_of_a_32_bit_dividend_summed_at_64_bits_is_a_division() {
    // smull x8, w0, w8; asr x9, x8, #34; add x0, x9, x8, lsr #63; ret
    let tail = [0x9b28_7c08, 0x9362_fd09, 0x8b48_fd20, 0xd65f_03c0];
    for (name, constant, divisor) in [
        ("x / -10", vec![0x3201_e7e8], "#0xfffffff6"),
        ("x / 10", vec![0x528c_cce8, 0x72ac_ccc8], "#0xa"),
    ] {
        let mut code = constant;
        code.extend(tail);
        let ir = analyzed(Isa::AArch64, words(&code));
        assert!(ir.contains(&format!("/s.32 {divisor}")), "{name}: {ir}");
        assert!(!ir.contains('*'), "{name}: {ir}");
    }
}

#[test]
fn a_quotient_computed_in_the_return_is_a_division() {
    // movw r1, #m; movt r1, #m; smmul r0, r0, r1; asr r1, r0, #2;
    // add r0, r1, r0, lsr #31; bx lr
    let ir = analyzed(
        Isa::Arm32,
        words(&[
            0xe309_1999,
            0xe349_1999,
            0xe750_f110,
            0xe1a0_1140,
            0xe081_0fa0,
            0xe12f_ff1e,
        ]),
    );
    assert!(ir.contains("/s.32 #0xfffffff6"), "{ir}");
    // The same less the dividend: smmul r1, r0, r1; sub r0, r1, r0;
    // asr r1, r0, #1; add r0, r1, r0, lsr #31.
    let ir = analyzed(
        Isa::Arm32,
        words(&[
            0xe305_1555,
            0xe345_1555,
            0xe751_f110,
            0xe041_0000,
            0xe1a0_10c0,
            0xe081_0fa0,
            0xe12f_ff1e,
        ]),
    );
    assert!(ir.contains("/s.32 #0xfffffffd"), "{ir}");
}

#[test]
fn a_quotient_of_a_dividend_read_from_the_stack_is_a_division() {
    let negative = vec![
        0xb8, 0x99, 0x99, 0x99, 0x99, // mov eax, 0x99999999
        0xf7, 0x6c, 0x24, 0x04, // imul dword [esp + 4]
        0x89, 0xd0, // mov eax, edx
        0xc1, 0xe8, 0x1f, // shr eax, 31
        0xc1, 0xfa, 0x02, // sar edx, 2
        0x01, 0xd0, // add eax, edx
        0xc3, // ret
    ];
    let ir = analyzed(Isa::I386, negative);
    assert!(ir.contains("/s.32 #0xfffffff6"), "{ir}");
    let positive = vec![
        0x8b, 0x4c, 0x24, 0x04, // mov ecx, [esp + 4]
        0xba, 0x93, 0x24, 0x49, 0x92, // mov edx, 0x92492493
        0x89, 0xc8, // mov eax, ecx
        0xf7, 0xea, // imul edx
        0x01, 0xd1, // add ecx, edx
        0x89, 0xc8, // mov eax, ecx
        0xc1, 0xe8, 0x1f, // shr eax, 31
        0xc1, 0xf9, 0x02, // sar ecx, 2
        0x01, 0xc1, // add ecx, eax
        0x89, 0xc8, // mov eax, ecx
        0xc3, // ret
    ];
    let ir = analyzed(Isa::I386, positive);
    assert!(ir.contains("/s.32 #0x7"), "{ir}");
}

#[test]
fn a_loaded_dividend_is_kept_from_a_store_over_it() {
    let address = || by(BinOp::Add, Expr::reg(6, 64), 8);
    let loaded = || Expr::Load {
        addr: Box::new(address()),
        width: 4,
        signed: true,
    };
    // smmul by the reciprocal of ten, then the sign added.
    let first = assign(
        1,
        32,
        by(BinOp::Sar, by(BinOp::Mul, loaded(), 0x6666_6667), 32),
    );
    let quotient = by(
        BinOp::And,
        op(
            BinOp::Add,
            by(BinOp::Shr, Expr::reg(1, 32), 31),
            by(BinOp::Sar, Expr::reg(1, 32), 2),
        ),
        0xffff_ffff,
    );
    let after = recovered(&returned(vec![first.clone()], quotient.clone()), []);
    assert_eq!(divisors(&after), [(BinOp::DivS, 10)], "{}", after.render());
    let store = Stmt::store(address(), Expr::reg(7, 32), 4);
    let ir = returned(vec![first, store], quotient);
    let after = recovered(&ir, []);
    fn reads(expr: &Expr) -> bool {
        matches!(expr, Expr::Load { .. })
            || vlk_ir::ir::visit::children(expr).into_iter().any(reads)
    }
    let stmts = &after.code.blocks[0].stmts;
    let stored = stmts
        .iter()
        .position(|stmt| matches!(&stmt.kind, StmtKind::Store { .. }))
        .expect("the store stays");
    assert!(
        !stmts[stored + 1..]
            .iter()
            .any(|stmt| stmt.operands().into_iter().any(reads)),
        "{}",
        after.render()
    );
}

#[test]
fn a_dividend_less_its_rounded_multiple_is_a_signed_remainder() {
    // t = x + 7; q = x >= 0 ? x : t; x - (q & ~7), where t wraps for the last negatives.
    for bits in [32u8, 64] {
        let x = || Expr::reg(0, bits);
        let rounded = Expr::choice(Cond::Ge, x(), Expr::number(0), x(), Expr::reg(1, bits));
        let ir = returned(
            vec![
                assign(1, bits, by(BinOp::Add, x(), 7)),
                assign(2, bits, rounded),
                assign(3, bits, by(BinOp::And, Expr::reg(2, bits), !7)),
                assign(4, bits, op(BinOp::Sub, x(), Expr::reg(3, bits))),
            ],
            Expr::reg(4, bits),
        );
        let after = recovered(&ir, dividends(u32::from(bits), 8));
        assert_eq!(divisors(&after), [(BinOp::ModS, 8)], "{}", after.render());
    }
}

/// The sign of the dividend is its highest bit, added before the lowest is cleared.
#[test]
fn a_dividend_less_its_even_part_is_a_signed_remainder() {
    for bits in [32u8, 64] {
        let x = || Expr::reg(0, bits);
        let ir = returned(
            vec![
                assign(1, bits, by(BinOp::Shr, x(), u64::from(bits - 1))),
                assign(2, bits, op(BinOp::Add, x(), Expr::reg(1, bits))),
                assign(3, bits, by(BinOp::And, Expr::reg(2, bits), !1)),
                assign(4, bits, op(BinOp::Sub, x(), Expr::reg(3, bits))),
            ],
            Expr::reg(4, bits),
        );
        let after = recovered(&ir, dividends(u32::from(bits), 2));
        assert_eq!(divisors(&after), [(BinOp::ModS, 2)], "{}", after.render());
    }
}

/// Counts the multiplications left in the function.
fn products(ir: &FunctionIr) -> usize {
    fn count(expr: &Expr) -> usize {
        usize::from(matches!(
            expr,
            Expr::Bin {
                op: BinOp::Mul | BinOp::MulHigh,
                ..
            }
        )) + vlk_ir::ir::visit::children(expr)
            .into_iter()
            .map(count)
            .sum::<usize>()
    }
    ir.code.blocks[0]
        .stmts
        .iter()
        .flat_map(Stmt::operands)
        .map(count)
        .sum()
}

/// `a * x + b * (x / d)`, as a compiler leaves `x / d + x % d * 7` and `x % d + x`.
#[test]
fn a_dividend_summed_with_its_quotient_is_written_with_its_remainder() {
    for bits in [32u8, 64] {
        for divisor in [2u64, 3, 6, 7, 8, 10, 100, 641, 1000] {
            let quotients = [
                (false, unsigned_quotients(divisor, bits)),
                (true, signed_quotients(divisor as i64, bits)),
            ];
            let inputs = dividends(u32::from(bits), divisor);
            for (signed, ways) in quotients {
                if !signed && divisor.is_power_of_two() {
                    continue;
                }
                let (quotient, remainder) = if signed {
                    (BinOp::DivS, BinOp::ModS)
                } else {
                    (BinOp::DivU, BinOp::ModU)
                };
                for (way, (stmts, value)) in ways.into_iter().enumerate() {
                    let sum = |dividends: u64, quotients: u64| {
                        let mut stmts = stmts.clone();
                        stmts.push(assign(8, bits, value.clone()));
                        stmts.push(assign(
                            9,
                            bits,
                            op(
                                BinOp::Sub,
                                by(BinOp::Mul, Expr::reg(0, bits), dividends),
                                by(BinOp::Mul, Expr::reg(8, bits), quotients),
                            ),
                        ));
                        let ir = returned(stmts, Expr::reg(9, bits));
                        recovered(&ir, inputs.iter().copied())
                    };
                    let name = format!("{bits} bits, {signed}, way {way}, {divisor}");
                    let both = sum(7, 7 * divisor - 1);
                    assert_eq!(
                        divisors(&both),
                        [(quotient, divisor), (remainder, divisor)],
                        "{name}: {}",
                        both.render()
                    );
                    assert_eq!(products(&both), 1, "{name}: {}", both.render());
                    let beside = sum(2, divisor);
                    assert_eq!(
                        divisors(&beside),
                        [(remainder, divisor)],
                        "{name}: {}",
                        beside.render()
                    );
                    assert_eq!(products(&beside), 0, "{name}: {}", beside.render());
                }
            }
        }
    }
}

#[test]
fn a_sum_with_a_quotient_that_says_no_more_stays() {
    // x + x / 10 * 6, which writes a number in decimal digits as one in hexadecimal.
    let ir = returned(
        vec![assign(1, 32, by(BinOp::DivU, Expr::reg(0, 32), 10))],
        op(
            BinOp::Add,
            by(BinOp::Mul, Expr::reg(1, 32), 6),
            Expr::reg(0, 32),
        ),
    );
    let mut after = ir.clone();
    recover_divisions(&mut after);
    assert_eq!(after.render(), ir.render());
}

#[test]
fn a_dividend_its_register_holds_extended_is_found() {
    let product = || by(BinOp::Mul, Expr::reg(0, 64), 0x6667);
    let mut ir = returned(
        Vec::new(),
        op(
            BinOp::Add,
            by(BinOp::Sar, product(), 17),
            by(BinOp::Shr, product(), 63),
        ),
    );
    ir.declaration.entry_extensions.insert(
        0,
        vlk_types::types::Extension {
            bits: 16,
            width: 64,
            signed: true,
        },
    );
    let extended = dividends(16, 5)
        .into_iter()
        .map(|x| sign_extend(x, 16) as u64);
    let after = recovered(&ir, extended);
    assert_eq!(divisors(&after), [(BinOp::DivS, 5)], "{}", after.render());
}

#[test]
fn a_dividend_shifted_to_the_top_of_a_register_is_its_low_part() {
    // slli a0, a0, 32; mulhu a0, a0, a1; srli a0, a0, 33
    let ir = returned(
        vec![
            assign(1, 64, by(BinOp::Shl, Expr::reg(0, 64), 32)),
            assign(
                1,
                64,
                by(BinOp::MulHigh, Expr::reg(1, 64), 0xaaaa_aaab_0000_0000),
            ),
        ],
        by(BinOp::Shr, Expr::reg(1, 64), 33),
    );
    let inputs = dividends(32, 3)
        .into_iter()
        .flat_map(|x| [x, x | 0xdead_beef << 32]);
    let after = recovered(&ir, inputs);
    assert_eq!(divisors(&after), [(BinOp::DivU, 3)], "{}", after.render());
}

/// x less its third and less twice its third, which come from different instructions.
#[test]
fn one_quotient_computed_in_two_ways_is_one() {
    let word = |value| by(BinOp::And, value, 0xffff_ffff);
    let x = || extended(Expr::reg(0, 32), 32);
    let ir = returned(
        vec![
            assign(
                1,
                64,
                word(by(BinOp::Shr, by(BinOp::Mul, x(), 0x5555_5556), 32)),
            ),
            assign(
                2,
                64,
                word(op(BinOp::DivS, Expr::reg(0, 32), Expr::number(3))),
            ),
            assign(
                3,
                64,
                op(
                    BinOp::Add,
                    Expr::reg(1, 64),
                    by(BinOp::Shr, Expr::reg(1, 64), 31),
                ),
            ),
            assign(
                3,
                64,
                op(
                    BinOp::Add,
                    Expr::reg(3, 64),
                    by(BinOp::And, by(BinOp::Shl, Expr::reg(2, 64), 1), 0xffff_fffe),
                ),
            ),
            assign(4, 32, op(BinOp::Sub, Expr::reg(0, 32), Expr::reg(3, 64))),
        ],
        Expr::reg(4, 32),
    );
    let after = recovered(&ir, dividends(32, 3));
    assert_eq!(divisors(&after), [(BinOp::ModS, 3)], "{}", after.render());
}

#[test]
fn an_extension_of_part_of_a_register_and_a_narrow_result_are_known() {
    // Apple's ABI extends a byte to 32 bits: mul w8, w0, #171; lsr w8, w8, #9;
    // add w8, w8, w8, lsl #1; sub w0, w0, w8, which leaves the argument's upper bits.
    let quotient = by(BinOp::Shr, by(BinOp::Mul, Expr::reg(0, 32), 171), 9);
    let tripled = by(BinOp::Mul, Expr::reg(8, 32), 3);
    let mut ir = returned(
        vec![assign(8, 32, quotient)],
        op(BinOp::Sub, Expr::reg(0, 32), tripled),
    );
    ir.declaration.entry_extensions.insert(
        0,
        vlk_types::types::Extension {
            bits: 8,
            width: 32,
            signed: false,
        },
    );
    let after = recovered(&ir, 0..256);
    assert_eq!(divisors(&after), [(BinOp::ModU, 3)], "{}", after.render());
    // Without the extension, the result's type alone says that the rest is not read.
    let mut ir = returned(
        vec![assign(
            8,
            32,
            by(
                BinOp::Shr,
                by(BinOp::Mul, by(BinOp::And, Expr::reg(0, 32), 0xff), 171),
                9,
            ),
        )],
        op(
            BinOp::Sub,
            Expr::reg(0, 32),
            by(BinOp::Mul, Expr::reg(8, 32), 3),
        ),
    );
    let mut wide = ir.clone();
    recover_divisions(&mut wide);
    assert!(!wide.render().contains('%'), "{}", wide.render());
    ir.declaration.ret_type = vlk_types::types::CType::int(1, false);
    let mut after = ir.clone();
    recover_divisions(&mut after);
    crate::passes::dce::dce(&mut after);
    assert_eq!(divisors(&after), [(BinOp::ModU, 3)], "{}", after.render());
    for x in 0..1024 {
        assert_eq!(run(&after, x) & 0xff, run(&ir, x) & 0xff, "{x}");
    }
}

#[test]
fn a_part_of_a_register_set_over_another_value_is_joined() {
    // mov eax, 0xffffffab; mul cl; shr ax, 9: ax alone has the quotient.
    let product = by(BinOp::Mul, by(BinOp::And, Expr::reg(0, 64), 0xff), 171);
    let ir = returned(
        vec![assign(
            1,
            64,
            op(BinOp::Or, Expr::number(0xffff_0000), product),
        )],
        by(BinOp::Shr, by(BinOp::And, Expr::reg(1, 64), 0xffff), 9),
    );
    let after = recovered(&ir, 0..256);
    assert_eq!(divisors(&after), [(BinOp::DivU, 3)], "{}", after.render());
}

#[test]
fn an_extended_argument_read_whole_and_cut_is_its_extension() {
    let low = by(BinOp::And, Expr::reg(0, 64), 0xffff_ffff);
    let mut ir = returned(Vec::new(), by(BinOp::Shr, by(BinOp::Mul, low, 0xaaab), 17));
    ir.declaration.entry_extensions.insert(
        0,
        vlk_types::types::Extension {
            bits: 16,
            width: 32,
            signed: false,
        },
    );
    let after = recovered(&ir, 0..1 << 16);
    assert_eq!(divisors(&after), [(BinOp::DivU, 3)], "{}", after.render());
}

/// `value` cut to a byte, for every byte with the rest of its register clear and set.
fn recovered_in_a_byte(value: Expr) -> Vec<(BinOp, u64)> {
    let ir = returned(vec![assign(1, 8, value)], Expr::reg(1, 8));
    let after = recovered(&ir, (0..256).flat_map(|x| [x, x | !0xff]));
    divisors(&after)
}

#[test]
fn a_dividend_is_the_part_of_a_register_the_result_depends_on() {
    // ubfx w8, w0, #2, #6; mul w8, w8, #37; lsr w0, w8, #8
    let field = by(BinOp::And, by(BinOp::Shr, Expr::reg(0, 32), 2), 0x3f);
    let quotient = by(BinOp::Shr, by(BinOp::Mul, field, 37), 8);
    assert_eq!(recovered_in_a_byte(quotient), [(BinOp::DivU, 28)]);
    // ubfx w8, w0, #7, #1; add w8, w0, w8; sbfx w0, w8, #1, #7
    let sign = by(BinOp::Shr, by(BinOp::And, Expr::reg(0, 32), 0x80), 7);
    let sum = op(BinOp::Add, Expr::reg(0, 32), sign);
    let field = by(BinOp::Shl, by(BinOp::Shr, sum, 1), 25);
    assert_eq!(
        recovered_in_a_byte(by(BinOp::Sar, field, 25)),
        [(BinOp::DivS, 2)]
    );
}

#[test]
fn a_multiplier_written_in_shifts_and_sums_is_found() {
    // sll, addu for 171 = 1 + 2 + 8 + 32 + 128; ext v0, at, 9, 7
    let x = || by(BinOp::And, Expr::reg(0, 32), 0xff);
    let product = [1, 3, 5, 7].into_iter().fold(x(), |sum, shift| {
        op(BinOp::Add, by(BinOp::Shl, x(), shift), sum)
    });
    let quotient = by(BinOp::And, by(BinOp::Shr, product, 9), 0x7f);
    assert_eq!(recovered_in_a_byte(quotient), [(BinOp::DivU, 3)]);
}

#[test]
fn a_dividend_less_its_multiple_rounded_by_a_field_of_its_sign_is_a_remainder() {
    // ubfx r1, r0, #28, #3; add r1, r0, r1; bic r1, r1, #7; sub r0, r0, r1
    let mut ir = returned(
        vec![
            assign(
                1,
                32,
                by(BinOp::And, by(BinOp::Shr, Expr::reg(0, 32), 28), 7),
            ),
            assign(1, 32, op(BinOp::Add, Expr::reg(0, 32), Expr::reg(1, 32))),
            assign(1, 32, by(BinOp::And, Expr::reg(1, 32), 0xffff_fff8)),
            assign(1, 32, op(BinOp::Sub, Expr::reg(0, 32), Expr::reg(1, 32))),
        ],
        Expr::reg(1, 32),
    );
    ir.declaration.entry_extensions.insert(
        0,
        vlk_types::types::Extension {
            bits: 16,
            width: 32,
            signed: true,
        },
    );
    let extended = (0..1 << 16).map(|x| sign_extend(x, 16) as u64 & 0xffff_ffff);
    let after = recovered(&ir, extended);
    assert_eq!(divisors(&after), [(BinOp::ModS, 8)], "{}", after.render());
}

#[test]
fn a_part_of_a_scaled_quotient_that_holds_all_of_it_is_the_whole() {
    // v = x / 10 * 8 & 0xff; x - (v + (v >> 2))
    let x = || by(BinOp::And, Expr::reg(0, 32), 0xff);
    let v = || Expr::reg(1, 32);
    let scaled = by(BinOp::Mul, by(BinOp::DivU, x(), 10), 8);
    let product = op(BinOp::Add, v(), by(BinOp::Shr, v(), 2));
    let ir = returned(
        vec![
            assign(1, 32, by(BinOp::And, scaled, 0xff)),
            assign(1, 8, op(BinOp::Sub, x(), product)),
        ],
        Expr::reg(1, 8),
    );
    let after = recovered(&ir, (0..256).flat_map(|x| [x, x | !0xff]));
    assert_eq!(divisors(&after), [(BinOp::ModU, 10)], "{}", after.render());
}

#[test]
fn a_byte_shifted_to_the_top_of_a_register_is_divided() {
    // li a1, -109; mul a1, a0, a1; srli a1, a1, 8; add a0, a0, a1; slli a0, a0, 56;
    // srai a1, a0, 58; srli a0, a0, 63; add a0, a1, a0
    let x = || Expr::reg(0, 64);
    let top = || Expr::reg(1, 64);
    let high = by(BinOp::Shr, by(BinOp::Mul, x(), -109i64 as u64), 8);
    let mut ir = returned(
        vec![
            assign(1, 64, by(BinOp::Shl, op(BinOp::Add, x(), high), 56)),
            assign(
                1,
                8,
                op(
                    BinOp::Add,
                    by(BinOp::Sar, top(), 58),
                    by(BinOp::Shr, top(), 63),
                ),
            ),
        ],
        Expr::reg(1, 8),
    );
    ir.declaration.entry_extensions.insert(
        0,
        vlk_types::types::Extension {
            bits: 8,
            width: 64,
            signed: true,
        },
    );
    let after = recovered(&ir, (0..256).map(|x| sign_extend(x, 8) as u64));
    assert_eq!(divisors(&after), [(BinOp::DivS, 7)], "{}", after.render());
}

#[test]
fn a_quotient_of_a_shifted_dividend_read_beside_it_is_one_of_the_dividend() {
    // v = x >> 2; ((v << 5) + ((x & 0xfc) + v)) >> 8
    let x = || by(BinOp::And, Expr::reg(0, 32), 0xff);
    let v = || by(BinOp::Shr, x(), 2);
    let product = op(
        BinOp::Add,
        by(BinOp::Shl, v(), 5),
        op(BinOp::Add, by(BinOp::And, x(), 0xfc), v()),
    );
    let quotient = by(BinOp::Shr, product, 8);
    assert_eq!(recovered_in_a_byte(quotient), [(BinOp::DivU, 28)]);
}

#[test]
fn a_multiple_of_a_quotient_taken_by_a_mask_leaves_the_remainder() {
    // h = x * 37 >> 8; w = (x - h >> 1) + h; x + x / 7 - (w << 1 & 0xf8)
    let x = || by(BinOp::And, Expr::reg(0, 32), 0xff);
    let h = || by(BinOp::Shr, by(BinOp::Mul, x(), 37), 8);
    let w = op(BinOp::Add, by(BinOp::Shr, op(BinOp::Sub, x(), h()), 1), h());
    let multiple = by(BinOp::And, by(BinOp::Shl, w, 1), 0xf8);
    let remainder = op(
        BinOp::Sub,
        op(BinOp::Add, x(), by(BinOp::DivU, x(), 7)),
        multiple,
    );
    assert_eq!(recovered_in_a_byte(remainder), [(BinOp::ModU, 7)]);
}

#[test]
fn a_sign_written_into_part_of_a_register_rounds_the_quotient() {
    // imul $86 of cl; sar $7 of cl, which leaves the rest of ecx; shr $8 of ax; sub
    let x = || Expr::reg(0, 64);
    let byte = || by(BinOp::And, x(), 0xff);
    let product = by(BinOp::Mul, extended(Expr::reg(0, 64), 8), 86);
    let high = by(BinOp::Shr, by(BinOp::And, product, 0xffff), 8);
    let sign = op(
        BinOp::Or,
        by(BinOp::And, x(), !0xff),
        by(BinOp::Sar, byte(), 7),
    );
    let quotient = op(BinOp::Sub, high, sign);
    assert_eq!(recovered_in_a_byte(quotient.clone()), [(BinOp::DivS, 3)]);
    let remainder = op(BinOp::Sub, x(), by(BinOp::Mul, quotient, 3));
    assert_eq!(recovered_in_a_byte(remainder), [(BinOp::ModS, 3)]);
}

#[test]
fn a_multiple_from_two_forms_of_one_quotient_leaves_the_remainder() {
    // ins of zero into the top bit of h = x * 0xcccccccd >> 32; h >> 2; both off x; sll 1
    let x = || Expr::reg(0, 32);
    let h = || Expr::reg(1, 32);
    let multiple = op(
        BinOp::Add,
        by(BinOp::And, h(), 0x7fff_fffc),
        by(BinOp::Shr, h(), 2),
    );
    let twice = by(BinOp::Shl, op(BinOp::Sub, x(), multiple), 1);
    let product = by(BinOp::Mul, x(), 0xcccc_cccd);
    let ir = returned(
        vec![assign(1, 32, by(BinOp::Shr, product, 32))],
        by(BinOp::And, twice, 0xffff_fffe),
    );
    let after = recovered(&ir, dividends(32, 5));
    assert_eq!(divisors(&after), [(BinOp::ModU, 5)], "{}", after.render());
}

#[test]
fn a_quotient_is_the_same_before_and_after_it_is_found() {
    // x + q - (q << 3), with a quotient that takes 65 bits of its multiplier.
    let x = || Expr::reg(0, 64);
    let q = || Expr::reg(1, 64);
    let half = by(BinOp::Shr, op(BinOp::Sub, x(), q()), 1);
    let ir = returned(
        vec![
            assign(1, 64, by(BinOp::MulHigh, x(), 0x2492_4924_9249_2493)),
            assign(1, 64, by(BinOp::Shr, op(BinOp::Add, q(), half), 2)),
        ],
        op(BinOp::Sub, op(BinOp::Add, x(), q()), by(BinOp::Shl, q(), 3)),
    );
    let after = recovered(&ir, dividends(64, 7));
    assert_eq!(divisors(&after), [(BinOp::ModU, 7)], "{}", after.render());
}

#[test]
fn a_remainder_of_a_quotient_that_is_extended_is_found() {
    let product = by(BinOp::Mul, extended(Expr::reg(0, 32), 32), 0x5555_5556);
    let ir = returned(
        vec![
            assign(1, 64, product),
            assign(
                2,
                64,
                op(
                    BinOp::Add,
                    by(BinOp::Shr, Expr::reg(1, 64), 32),
                    by(BinOp::Shr, Expr::reg(1, 64), 63),
                ),
            ),
            assign(3, 64, extended(Expr::reg(2, 32), 32)),
            assign(
                4,
                32,
                op(
                    BinOp::Sub,
                    Expr::reg(0, 32),
                    by(BinOp::Mul, Expr::reg(3, 32), 3),
                ),
            ),
        ],
        Expr::reg(4, 32),
    );
    let after = recovered(&ir, dividends(32, 3));
    assert_eq!(divisors(&after), [(BinOp::ModS, 3)], "{}", after.render());
}

#[test]
fn a_lowest_bit_with_the_sign_of_the_dividend_is_a_remainder() {
    let bit = || by(BinOp::And, Expr::reg(0, 32), 1);
    let ir = returned(
        Vec::new(),
        Expr::choice(
            Cond::Ge,
            Expr::reg(0, 32),
            Expr::number(0),
            bit(),
            op(BinOp::Sub, Expr::number(0), bit()),
        ),
    );
    let after = recovered(&ir, dividends(32, 2));
    assert_eq!(divisors(&after), [(BinOp::ModS, 2)], "{}", after.render());
}

#[test]
fn a_shift_rounded_up_by_its_carry_is_a_division() {
    let one_where = |cond, value| {
        Expr::choice(
            cond,
            value,
            Expr::number(0),
            Expr::number(1),
            Expr::number(0),
        )
    };
    let x = || Expr::reg(0, 32);
    let carry = op(
        BinOp::And,
        one_where(Cond::Lt, x()),
        one_where(Cond::Ne, by(BinOp::And, x(), 7)),
    );
    let ir = returned(
        vec![assign(1, 32, op(BinOp::Add, by(BinOp::Sar, x(), 3), carry))],
        Expr::reg(1, 32),
    );
    let after = recovered(&ir, dividends(32, 8));
    assert_eq!(divisors(&after), [(BinOp::DivS, 8)], "{}", after.render());
}

#[test]
fn a_long_chain_of_values_read_twice_is_read_once() {
    let x = || Expr::reg(1, 64);
    let step = || {
        let rounded = Expr::choice(Cond::Lt, x(), Expr::number(0), by(BinOp::Add, x(), 7), x());
        assign(1, 64, by(BinOp::Sar, rounded, 3))
    };
    let mut stmts = vec![assign(1, 64, Expr::reg(0, 64))];
    stmts.extend((0..300).map(|_| step()));
    let mut ir = returned(stmts, x());
    recover_divisions(&mut ir);
    assert_eq!(ir.render().matches("/s #0x8").count(), 300);
}

#[test]
fn a_long_chain_of_joins_is_read_once() {
    let block = |start, stmts| vlk_ir::ir::Block { start, stmts };
    let mut ir = returned(Vec::new(), Expr::reg(1, 64));
    let exit = std::mem::take(&mut ir.code.blocks[0].stmts);
    let mut blocks = Vec::new();
    for join in 0..300 {
        let start = join * 8;
        let quotient = by(BinOp::MulHigh, Expr::reg(1, 64), 0xaaaa_aaaa_aaaa_aaab);
        blocks.push(block(
            start,
            vec![Stmt::brif(
                Cond::Eq,
                Expr::reg(1, 64),
                Expr::number(0),
                start + 8,
            )],
        ));
        blocks.push(block(
            start + 4,
            vec![assign(1, 64, by(BinOp::Shr, quotient, 1))],
        ));
    }
    blocks.push(block(2400, exit));
    *ir.code.blocks = blocks;
    recover_divisions(&mut ir);
    assert_eq!(ir.render().matches("/ #0x3").count(), 300);
}

#[test]
fn a_quotient_is_returned_extended_where_the_convention_extends_results() {
    let product = by(BinOp::Mul, extended(Expr::reg(0, 32), 32), 0x5555_5556);
    let quotient = op(
        BinOp::Add,
        extended(Expr::reg(2, 32), 32),
        by(BinOp::Shr, Expr::reg(1, 64), 63),
    );
    let stmts = vec![
        assign(1, 64, product),
        assign(2, 32, by(BinOp::Shr, Expr::reg(1, 64), 32)),
        Stmt::ret(quotient),
    ];
    for isa in [Isa::Mips64, Isa::RiscV64, Isa::PowerPc64] {
        let mut ir = FunctionIr::single_block(isa, stmts.clone());
        ir.declaration.ret_type = vlk_types::types::CType::int(4, true);
        let after = recovered(&ir, dividends(32, 3));
        assert_eq!(divisors(&after), [(BinOp::DivS, 3)], "{}", after.render());
    }
}

#[test]
fn a_shift_by_all_ones_is_no_quotient() {
    let mut graph = super::value::Graph::default();
    let value = graph.leaf(64);
    let amount = graph.constant(u64::MAX);
    let shifted = graph.bin(BinOp::Shr, 64, value, amount);
    assert!(!graph.may_divide(shifted));
}

#[test]
fn a_part_of_a_quotient_that_is_returned_stays_a_part() {
    let product = by(BinOp::Mul, Expr::reg(0, 32), 0xcccc_cccd);
    let part = |bits: u64| {
        let quotient = by(BinOp::Shr, product.clone(), 34);
        by(BinOp::Shr, by(BinOp::Shl, quotient, 64 - bits), 64 - bits)
    };
    for isa in [Isa::Mips32, Isa::Arm32, Isa::RiscV64, Isa::X86_64] {
        for bits in [8, 16] {
            let mut ir = FunctionIr::single_block(isa, vec![Stmt::ret(part(bits))]);
            ir.declaration.ret_type = vlk_types::types::CType::int(4, false);
            let after = recovered(&ir, dividends(32, 5));
            assert_eq!(divisors(&after), [(BinOp::DivU, 5)], "{}", after.render());
        }
    }
}
