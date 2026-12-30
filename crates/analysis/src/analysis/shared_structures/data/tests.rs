use vlk_ir::ir::{BinOp, Block, Cond, Expr, FunctionIr, RegRef, Stmt, VARIABLE_BASE};

use super::super::super::refs::Reference;
use super::super::tests::{call, function, put, recover};
use super::super::{Sharing, Summary};

const DATA: u64 = 0x5000;

fn sharing(functions: &[&FunctionIr], given: &dyn Fn(&Stmt) -> Vec<(usize, u64)>) -> Sharing {
    let summaries: Vec<Summary> = functions
        .iter()
        .map(|ir| Summary::of(ir, &[(DATA, 0x1000)], &[], false, given))
        .collect();
    Sharing::of(&summaries.iter().collect::<Vec<_>>())
}

/// Where the structures are that `functions` show in the data, and how many bytes long.
fn found(functions: &[&FunctionIr]) -> Vec<(u64, u64)> {
    let objects = sharing(functions, &|_| Vec::new()).objects;
    objects
        .iter()
        .map(|(start, _, size, _)| (*start - DATA, *size))
        .collect()
}

/// A function that stores to data and passes its address to others.
fn user(targets: &[u64], stores: &[(u64, u8)]) -> FunctionIr {
    let mut ir = function(9, &[]);
    let stores = stores
        .iter()
        .map(|(at, width)| Stmt::store(Expr::address(DATA + at), Expr::number(1), *width));
    let calls = targets.iter().map(|to| call(*to, Expr::address(DATA)));
    ir.code.blocks[0].stmts.extend(stores.chain(calls));
    ir
}

#[test]
fn data_is_the_structure_its_address_is_passed_as() {
    let reader = function(1, &[(0, 4), (8, 8)]);
    assert_eq!(found(&[&reader, &user(&[1], &[])]), [(0, 16)]);
    // One value at the start alone says nothing of a structure, whoever reads it.
    let reader = function(1, &[(0, 8)]);
    assert_eq!(found(&[&reader, &user(&[1], &[(0, 8)])]), []);
    assert_eq!(found(&[&reader, &user(&[1], &[])]), []);
    let reader = function(1, &[(8, 8)]);
    assert_eq!(found(&[&reader, &user(&[1], &[(0, 8)])]), [(0, 16)]);
}

#[test]
fn text_is_no_structure_whatever_code_reads_of_it() {
    let reader = function(1, &[(4, 1)]);
    let user = user(&[1], &[]);
    let found = |references: &[Reference]| {
        let summaries = [&reader, &user]
            .map(|ir| Summary::of(ir, &[(DATA, 0x1000)], references, false, &|_| Vec::new()));
        Sharing::of(&summaries.iter().collect::<Vec<_>>())
            .objects
            .len()
    };
    let text = Reference {
        addr: DATA,
        section: String::new(),
        text: Some("HISTSIZE".to_owned()),
        pointer: None,
        guid: None,
    };
    assert_eq!(found(&[]), 1);
    assert_eq!(found(&[text]), 0);
}

#[test]
fn a_structure_is_declared_where_its_address_is_a_number() {
    let reader = function(1, &[(0, 4), (4, 4)]);
    let mut writer = function(2, &[]);
    let store = Stmt::store(Expr::number(DATA + 4), Expr::number(9), 4);
    writer.code.blocks[0].stmts.push(store);
    let sharing = sharing(&[&reader, &writer, &user(&[1], &[])], &|_| Vec::new());
    sharing.apply(&mut writer);
    let declared = writer.types.data.iter();
    let declared: Vec<_> = declared.map(|(start, _, size)| (*start, *size)).collect();
    assert_eq!(declared, [(DATA, 8)]);
}

#[test]
fn data_ends_where_what_its_address_reaches_does() {
    // Another caller passes a longer structure that begins alike.
    let first = function(1, &[(0, 4), (4, 4)]);
    let mut longer = function(2, &[(0, 4), (4, 4), (0x10, 4), (0x20, 4)]);
    longer.code.blocks[0].stmts.push(call(1, Expr::reg(7, 64)));
    let found = |stores| found(&[&first, &longer, &user(&[1], stores)]);
    assert_eq!(found(&[]), [(0, 0x24)]);
    assert_eq!(found(&[(0x10, 4)]), [(0, 8)]);
    assert_eq!(found(&[(0x12, 1)]), [(0, 8)]);
}

#[test]
fn a_member_only_code_that_names_the_data_reads_is_one_of_an_open_structure() {
    // What is known of the structure ends at 0x11, which is no multiple of eight.
    let reader = function(1, &[(0, 4), (0x10, 1)]);
    let mut writer = user(&[1], &[(8, 8)]);
    let sharing = sharing(&[&reader, &writer], &|_| Vec::new());
    sharing.apply(&mut writer);
    let structure = writer
        .types
        .structures
        .iter()
        .find(|one| one.fields.len() == 3);
    let offsets = structure.map(|one| one.fields.iter().map(|(at, _)| *at).collect::<Vec<_>>());
    assert_eq!(offsets, Some(vec![0, 8, 0x10]));
}

#[test]
fn an_index_that_starts_within_a_member_moves_in_other_data() {
    let reader = function(1, &[(0, 8), (8, 4)]);
    let writer = user(&[1], &[]);
    assert_eq!(found(&[&reader, &writer]), [(0, 12)]);
    for start in [0, 4] {
        let mut writer = writer.clone();
        let scaled = Expr::bin(BinOp::Mul, Expr::reg(6, 64), Expr::number(4));
        let element = Expr::bin(BinOp::Add, Expr::address(DATA + start), scaled);
        let store = Stmt::store(element, Expr::number(1), 4);
        writer.code.blocks[0].stmts.push(store);
        assert_eq!(found(&[&reader, &writer]), []);
    }
}

#[test]
fn data_whose_address_only_a_field_holds_is_what_the_accesses_to_it_fit() {
    let mut reader = function(1, &[(0, 4)]);
    let field = Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::number(8));
    let held = RegRef::new(VARIABLE_BASE, 64);
    reader.code.blocks[0].stmts.extend([
        Stmt::assign(held, Expr::load(field.clone(), 8)),
        put(held.index, 0, 4),
        put(held.index, 4, 4),
        put(held.index, 0x10, 4),
    ]);
    recover(&mut reader);
    let found = |stores: &[(u64, u8)]| {
        let mut writer = user(&[], stores);
        writer.code.blocks[0].stmts.extend([
            Stmt::store(field.clone(), Expr::address(DATA), 8),
            call(1, Expr::reg(7, 64)),
        ]);
        found(&[&reader, &writer])
    };
    assert_eq!(found(&[(0x10, 4)]), [(0, 0x14)]);
    assert_eq!(found(&[(0x12, 1)]), []);
}

#[test]
fn data_an_object_of_the_library_is_copied_to_is_one_as_well() {
    let slot = |at: u64| {
        Expr::bin(
            BinOp::Add,
            Expr::reg(4, 64),
            Expr::number(at.wrapping_sub(0x20)),
        )
    };
    let copied = |from: u64, words: u64| {
        let mut ir = function(1, &[]);
        let stmts = &mut ir.code.blocks[0].stmts;
        stmts.push(call(2, slot(0)));
        for at in (from..from + words * 8).step_by(8) {
            let word = RegRef::new(VARIABLE_BASE + at as u32, 64);
            stmts.push(Stmt::assign(word, Expr::load(slot(at), 8)));
            let to = Expr::address(DATA + at);
            stmts.push(Stmt::store(to, Expr::reg(word.index, 64), 8));
        }
        let sharing = sharing(&[&ir], &|stmt| match stmt.call() {
            Some(_) => vec![(0, 16)],
            None => Vec::new(),
        });
        sharing.data().given.clone().into_iter().collect::<Vec<_>>()
    };
    assert_eq!(copied(0, 2), [(DATA, 16)]);
    assert_eq!(copied(0, 1), []);
    assert_eq!(copied(8, 2), []);
}

#[test]
fn bytes_an_index_moves_between_are_no_words_to_whom_they_are_passed() {
    let element = |base: Expr, scale: u64| {
        let index = Expr::bin(BinOp::Shl, Expr::reg(6, 64), Expr::number(scale));
        Expr::bin(BinOp::Add, base, index)
    };
    let mut reader = function(1, &[]);
    let word = Stmt::store(element(Expr::reg(7, 64), 2), Expr::number(1), 4);
    reader.code.blocks[0].stmts.push(word);
    recover(&mut reader);
    let widths = |scale: u64| {
        let mut writer = user(&[1], &[]);
        let store = Stmt::store(
            element(Expr::address(DATA), scale),
            Expr::reg(6, 64),
            1 << scale,
        );
        writer.code.blocks[0].stmts.push(store);
        let sharing = sharing(&[&reader, &writer], &|_| Vec::new());
        let accesses = sharing.data().accesses.iter();
        let widths: Vec<_> = accesses.map(|access| access.form.width()).collect();
        widths
    };
    assert_eq!(widths(0), [0, 1]);
    assert_eq!(widths(3), [0, 4, 8]);
}

#[test]
fn a_variable_that_takes_one_of_several_pointers_holds_one_type() {
    let held = RegRef::new(VARIABLE_BASE, 64);
    let chosen = |code: [Vec<Stmt>; 3]| {
        let mut ir = function(1, &[]);
        let blocks = code.into_iter().zip([0, 0x10, 0x20]);
        *ir.code.blocks = blocks
            .map(|(stmts, start)| Block { start, stmts })
            .collect();
        recover(&mut ir);
        found(&[&ir])
    };
    let data = || Stmt::assign(held, Expr::address(DATA));
    let skip = || Stmt::branch_if(Cond::Eq, 64, Expr::reg(7, 64), Expr::number(0), 0x20);
    let used = || vec![put(held.index, 0, 4), put(held.index, 8, 8)];
    let or = |other: Expr| {
        chosen([
            vec![data(), skip()],
            vec![Stmt::assign(held, other)],
            used(),
        ])
    };
    assert_eq!(or(Expr::reg(7, 64)), [(0, 16)]);
    let next = Expr::bin(BinOp::Add, Expr::reg(VARIABLE_BASE, 64), Expr::number(8));
    assert_eq!(or(Expr::load(next, 8)), []);

    // Used again for another value, it holds two of them.
    let other = || Stmt::assign(held, Expr::reg(7, 64));
    let first = || vec![data(), put(held.index, 0, 4)];
    assert_eq!(chosen([first(), vec![other()], used()]), []);
    assert_eq!(
        chosen([[first(), vec![other()]].concat(), used(), vec![]]),
        []
    );
}
