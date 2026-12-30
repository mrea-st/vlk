use super::*;

#[test]
fn arm32_struct_array_memory_comparisons() {
    let scratch = scratch_dir("arm32-struct-arrays");
    for name in [
        "arm32/struct_arrays.arm.O0.elf",
        "arm32/struct_arrays.arm.O2.elf",
        "arm32/struct_arrays.thumb.O0.elf",
        "arm32/struct_arrays.thumb.O2.elf",
    ] {
        let mut fixture = prepare(Path::new(name), Mode::Memory);
        fixture
            .candidates
            .retain(|candidate| candidate.ir.name.as_deref() == Some("cell_set"));
        assert_eq!(fixture.candidates.len(), 1, "{name}");
        let result = check_fixture(&fixture, &scratch, Mode::Memory, &[]);
        assert_comparisons(&result, 1);
    }
    std::fs::remove_dir_all(scratch).unwrap();
}

/// `v1 = i * 3; *(p + (v1 << 2)) = 0`: the offset of `i` is twelve times it. A register set
/// twice is not followed.
#[test]
fn an_index_is_followed_through_a_register_set_once() {
    use vlk::ir::{BinOp, Expr, FunctionIr, RegRef, Stmt};
    use vlk::types::{CType, Param};
    let assign = |index, value| Stmt::assign(RegRef { index, width: 32 }, value);
    let by = |op, value, number| Expr::bin(op, value, Expr::number(number));
    let (pointer, index, variable) = (0, 1, vlk::ir::VARIABLE_BASE);
    let tripled = || assign(variable, by(BinOp::Mul, Expr::reg(index, 32), 3));
    let shifted = by(BinOp::Shl, Expr::reg(variable, 32), 2);
    let address = Expr::bin(BinOp::Add, Expr::reg(pointer, 32), shifted);
    let stored = || {
        Stmt::store(
            by(BinOp::And, address.clone(), 0xffff_ffff),
            Expr::number(0),
            4,
        )
    };
    let scale = |stmts| {
        let mut ir = FunctionIr::single_block(vlk::target::Isa::Arm32, stmts);
        let int = CType::int(4, true);
        ir.declaration.params = vec![
            Param::new(pointer, "p", CType::pointer_to(int.clone())),
            Param::new(index, "i", int),
        ];
        index_scales(&ir).get(&index).copied()
    };
    assert_eq!(scale(vec![tripled(), stored()]), Some(12));
    let again = assign(variable, Expr::number(1));
    assert_eq!(scale(vec![tripled(), again, stored()]), None);

    // Twelve times the first of these is no signed word; the others stay as drawn.
    let near = index_input(0x1c97_56ce, 12);
    assert!(near < 0x1_0000 / 12, "{near:#x}");
    for fitting in [5, 0x0aaa_aaaa, 0xffff_fffb] {
        assert_eq!(index_input(fitting, 12), fitting);
    }
}

/// The drawn indices tell an element of another size from the right one.
#[test]
fn a_wrong_scale_in_the_printed_code_is_found() {
    let scratch = scratch_dir("arm32-wrong-scale");
    let mut fixture = prepare(Path::new("arm32/struct_arrays.arm.O2.elf"), Mode::Memory);
    fixture
        .candidates
        .retain(|candidate| candidate.ir.name.as_deref() == Some("cell_set"));
    let [candidate] = fixture.candidates.as_mut_slice() else {
        panic!("one cell_set");
    };
    let wrong = candidate.code.replace("<< 2", "<< 3");
    assert_ne!(wrong, candidate.code);
    candidate.code = wrong;
    let result = check_fixture(&fixture, &scratch, Mode::Memory, &[]);
    assert!(!result.lines.is_empty());
    std::fs::remove_dir_all(scratch).unwrap();
}

#[test]
fn memory_execution_budget_excludes_fault_handling_and_waiting() {
    let scratch = scratch_dir("memory-execution-budget");
    let support = r#"
#include <time.h>
#include <unistd.h>
#define REGION_START 0x30000000ULL
#define REGION_BYTES 0x10000ULL
#define FRAME_START 0x40000000ULL
static const int64_t vlk_spills[3][2];
static void vlk_fixture_overlay(uintptr_t page, uint64_t size) {
    (void)page; (void)size;
}
static void vlk_prepare(int k, uint64_t seed) { (void)k; (void)seed; }
static void vlk_canonical(int k, const uint64_t *a, uint64_t *c) {
    (void)k; c[0] = a[0];
}
static uint64_t vlk_call(int k, const uint64_t *a) {
    if (k == 1) {
        volatile uint64_t count = 0;
        for (;;) count++;
    }
    if (k == 2) usleep(300000);
    uint64_t value = *(volatile uint64_t *)(uintptr_t)a[0];
    *(volatile uint64_t *)REGION_START = value;
    return value;
}
"#;
    // Both CPU work in the handler and time off CPU exceed the execution budget.
    assert!(MEMORY_DRIVER.contains("    uintptr_t page ="));
    let driver = MEMORY_DRIVER.replace(
        "    uintptr_t page =",
        "    clock_t start = clock();\n    while (clock() - start < CLOCKS_PER_SEC / 4) {}\n    usleep(300000);\n    uintptr_t page =",
    );
    let source = Program {
        text: format!("{HEADER}{support}{driver}"),
        ranges: Vec::new(),
    };
    let address = 0x3002_0000 - 4;
    let mut requests = String::new();
    for (function, seed) in [(0, 2), (1, 3), (2, 4), (0, 2)] {
        requests.push_str(&request_run(function, seed, &[address]));
    }
    for level in LEVELS {
        let executable = build(&source, &scratch, level, LOW_PAGES);
        let output = run_once(&executable, &requests);
        let rows: Vec<_> = output.lines().collect();
        assert_eq!(rows.len(), 4, "{level}: {output}");
        assert_eq!(rows[1], "timeout", "{level}: {output}");
        for (index, seed) in [(0, 2), (2, 4), (3, 2)] {
            let mut value = 0_u64;
            for byte in 0..8 {
                value |= (eval::hash(seed, address + byte) & 0xff) << (byte * 8);
            }
            let mut checksum = 0xcbf2_9ce4_8422_2325_u64;
            for offset in 0..REGION_SIZE {
                let byte = if offset < 8 {
                    (value >> (offset * 8)) & 0xff
                } else {
                    eval::hash(seed, 0x3000_0000 + offset) & 0xff
                };
                checksum = (checksum ^ byte).wrapping_mul(0x100_0000_01b3);
            }
            assert_eq!(
                rows[index],
                format!("v {value:x} {checksum:x}"),
                "{level}: {output}"
            );
        }
    }
    std::fs::remove_dir_all(scratch).unwrap();
}

#[test]
fn a_function_that_ends_or_blocks_its_program_leaves_the_others_their_answers() {
    let scratch = scratch_dir("ended-programs");
    let support = r#"
#include <stdlib.h>
#include <unistd.h>
static void vlk_canonical(int k, const uint64_t *a, uint64_t *c) {
    (void)k; c[0] = a[0];
}
static uint64_t vlk_call(int k, const uint64_t *a) {
    if (k == 1) abort();
    if (k == 2) {
        sigset_t all;
        sigfillset(&all);
        sigprocmask(SIG_BLOCK, &all, 0);
        for (;;) pause();
    }
    return a[0];
}
"#;
    let source = Program {
        text: format!("{HEADER}{support}{DRIVER}"),
        ranges: Vec::new(),
    };
    let program = build(&source, &scratch, LEVELS[0], &[]);
    let requests: String = [0, 1, 1, 0, 2, 2, 3]
        .into_iter()
        .map(|function| request_run(function, 1, &[7]))
        .collect();
    let output = run_once(&program, &requests);
    let rows: Vec<_> = output.lines().collect();
    assert_eq!(rows.len(), 7, "{output}");
    for index in [0, 3, 6] {
        assert_eq!(rows[index], "v 7", "{output}");
    }
    for index in [1, 2] {
        assert!(rows[index].contains("signal: 6"), "{output}");
    }
    for index in [4, 5] {
        assert_eq!(rows[index], "no answer within 10 s", "{output}");
    }
    std::fs::remove_dir_all(scratch).unwrap();
}

/// Code of a 32-bit target writes at fixed addresses, which are to be none of the driver's own.
#[test]
fn a_program_for_low_pages_keeps_its_own_data_away_from_them() {
    let scratch = scratch_dir("low-pages");
    let source = Program {
        text: "#include <stdio.h>\nstatic char own[1 << 17];\n\
               int main(void) { printf(\"%zx\\n\", (size_t)own); return 0; }\n"
            .to_owned(),
        ranges: Vec::new(),
    };
    let program = build(&source, &scratch, "-O0", LOW_PAGES);
    let places: BTreeSet<u64> = (0..8)
        .map(|_| u64::from_str_radix(run_once(&program, "").trim(), 16).unwrap())
        .collect();
    let apart = |at: &u64| (0x10_0000..0x20_0000).contains(at) || *at > u64::from(u32::MAX);
    assert!(places.iter().all(apart), "{places:x?}");
    std::fs::remove_dir_all(scratch).unwrap();
}
