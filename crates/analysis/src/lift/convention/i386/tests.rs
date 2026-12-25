use super::*;
use vlk_base::target::Isa;

const LEAF: u64 = 0x1000;
const CALLER: u64 = 0x1100;
const OUTER: u64 = 0x1200;

fn call(at: u64, target: u64) -> Vec<u8> {
    let mut code = vec![0xe8];
    code.extend((target.wrapping_sub(at + 5) as u32).to_le_bytes());
    code
}

/// The functions that take eax among `functions`, the last of them called
/// from other modules too.
fn found(functions: &[(u64, Vec<u8>)], declared: &[(u64, u32)]) -> Vec<u64> {
    let mut found: Vec<u64> = solved(functions, declared)
        .into_iter()
        .filter(|(_, inputs)| inputs.first_in_eax)
        .map(|(addr, _)| addr)
        .collect();
    found.sort_unstable();
    found
}

fn solved(functions: &[(u64, Vec<u8>)], declared: &[(u64, u32)]) -> FxHashMap<u64, I386Inputs> {
    let flows = functions
        .iter()
        .map(|(addr, code)| {
            (
                *addr,
                flow_in(code, *addr, |_| None, |_| Callee::default(), |_| Vec::new()),
            )
        })
        .collect();
    let last = functions.last().unwrap().0;
    solve(
        &flows,
        |_| true,
        |addr| addr != last,
        |_| None,
        &declared.iter().copied().collect(),
    )
}

/// Runs `before`, then calls `target` and returns.
fn calling(at: u64, before: &[u8], target: u64) -> Vec<u8> {
    let mut code = before.to_vec();
    code.extend(call(at + before.len() as u64, target));
    code.push(0xc3);
    code
}

// lea eax, [eax + eax*2]; ret
const TRIPLE: [u8; 4] = [0x8d, 0x04, 0x40, 0xc3];
// mov eax, 5
const FIVE: [u8; 5] = [0xb8, 5, 0, 0, 0];

#[test]
fn a_function_reading_eax_takes_it_where_every_caller_sets_it() {
    let set = (CALLER, calling(CALLER, &FIVE, LEAF));
    let unset = (OUTER, calling(OUTER, &[], LEAF));
    assert_eq!(found(&[(LEAF, TRIPLE.to_vec()), set.clone()], &[]), [LEAF]);
    assert!(found(&[(LEAF, TRIPLE.to_vec()), set, unset], &[]).is_empty());
    // Nothing known calls it.
    let alone = (CALLER, vec![0xc3]);
    assert_eq!(found(&[(LEAF, TRIPLE.to_vec()), alone], &[]), [LEAF]);
}

#[test]
fn a_push_of_eax_is_no_argument_where_other_modules_call_the_function() {
    let set = (CALLER, calling(CALLER, &FIVE, LEAF));
    let leaf = (LEAF, TRIPLE.to_vec());
    assert_eq!(found(&[set.clone(), leaf], &[]), [LEAF]);
    // push eax; pop ecx; ret
    let pushes = (LEAF, vec![0x50, 0x59, 0xc3]);
    assert!(found(&[set, pushes], &[]).is_empty());
}

#[test]
fn a_caller_that_passes_eax_on_takes_it_too() {
    let passes = (CALLER, calling(CALLER, &[], LEAF));
    let sets = (OUTER, calling(OUTER, &FIVE, CALLER));
    let unset = (OUTER, calling(OUTER, &[], CALLER));
    let leaf = (LEAF, TRIPLE.to_vec());
    assert_eq!(
        found(&[leaf.clone(), passes.clone(), sets], &[]),
        [LEAF, CALLER]
    );
    assert!(found(&[leaf, passes, unset], &[]).is_empty());
}

#[test]
fn a_push_of_eax_is_an_argument_where_a_caller_sets_eax_for_the_call() {
    // push eax; pop ecx; ret
    let pushes = (LEAF, vec![0x50, 0x59, 0xc3]);
    let sets = (CALLER, calling(CALLER, &FIVE, LEAF));
    // mov eax, 5; mov [ecx], eax
    let mut stored = FIVE.to_vec();
    stored.extend([0x89, 0x01]);
    let uses = (CALLER, calling(CALLER, &stored, LEAF));
    // mov eax, 5; sbb eax, ecx; jae to the call
    let mut compared = FIVE.to_vec();
    compared.extend([0x19, 0xc8, 0x73, 0x00]);
    let compares = (CALLER, calling(CALLER, &compared, LEAF));
    assert_eq!(found(&[pushes.clone(), sets], &[]), [LEAF]);
    assert!(found(&[pushes.clone(), uses], &[]).is_empty());
    assert!(found(&[pushes, compares], &[]).is_empty());
}

#[test]
fn a_constant_made_from_a_register_does_not_read_it() {
    for code in [
        vec![0x31, 0xc0, 0xc3],       // xor eax, eax
        vec![0x19, 0xc0, 0xc3],       // sbb eax, eax
        vec![0x83, 0xe0, 0x00, 0xc3], // and eax, 0
        vec![0x83, 0xc8, 0xff, 0xc3], // or eax, -1
    ] {
        assert_eq!(
            flow_in(&code, LEAF, |_| None, |_| Callee::default(), |_| Vec::new()).reads,
            0,
            "{code:x?}"
        );
    }
    // and eax, 1
    assert_eq!(
        flow_in(
            &[0x83, 0xe0, 0x01, 0xc3],
            LEAF,
            |_| None,
            |_| Callee::default(),
            |_| Vec::new()
        )
        .reads,
        EAX
    );
}

#[test]
fn what_a_narrow_value_leaves_in_the_rest_of_its_register_is_not_read() {
    const UPPER: u16 = 0xc;
    let divided = [
        0x66, 0xb8, 0xf1, 0x17, // mov ax, 0x17f1
        0x31, 0xd2, // xor edx, edx
        0x66, 0xf7, 0xf3, // div bx
        0x29, 0xd8, // sub eax, ebx
    ];
    let stored = [0x66, 0xa3, 0, 0x20, 0, 0]; // mov [0x2000], ax
    for (after, reads) in [
        (stored.to_vec(), 0),
        (vec![], 0),
        (vec![0x0f, 0xb7, 0xc0, 0xa3, 0, 0x20, 0, 0], 0), // movzx eax, ax; mov [0x2000], eax
        (vec![0xa3, 0, 0x20, 0, 0], UPPER),               // mov [0x2000], eax
        (vec![0x50, 0x59], UPPER),                        // push eax; pop ecx
        (vec![0x8a, 0x00], UPPER),                        // mov al, [eax]
        (vec![0x78, 0x00], UPPER),                        // js to the next instruction
        ([&[0xc1, 0xe8, 0x08][..], &stored].concat(), UPPER), // shr eax, 8
    ] {
        let mut code = divided.to_vec();
        code.extend(&after);
        code.push(0xc3);
        let flow = flow_in(&code, LEAF, |_| None, |_| Callee::default(), |_| Vec::new());
        assert_eq!(flow.reads, reads, "{after:x?}");
    }
}

#[test]
fn a_value_computed_from_a_register_and_handed_on_reads_it() {
    // inc eax; call or jmp to the next function
    let called = calling(LEAF, &[0x40], CALLER);
    let mut jumped = vec![0x40, 0xe9];
    jumped.extend((CALLER.wrapping_sub(LEAF + 6) as u32).to_le_bytes());
    for code in [called, jumped, vec![0x40, 0xc3]] {
        let flow = flow_in(&code, LEAF, |_| None, |_| Callee::default(), |_| Vec::new());
        assert_eq!(flow.reads, EAX, "{code:x?}");
    }
}

#[test]
fn debug_information_decides_before_the_code() {
    let unset = (CALLER, calling(CALLER, &[], LEAF));
    let set = (CALLER, calling(CALLER, &FIVE, LEAF));
    let leaf = (LEAF, TRIPLE.to_vec());
    assert_eq!(found(&[leaf.clone(), unset], &[(LEAF, 0b101)]), [LEAF]);
    assert!(found(&[leaf, set], &[(LEAF, 0b110)]).is_empty());
}

/// What the function of `code` reads and only stores where nothing known calls it.
fn alone(code: &[u8]) -> (u16, u16) {
    let inputs = solved(&[(LEAF, code.to_vec())], &[])[&LEAF];
    (inputs.read, inputs.stored)
}

#[test]
fn a_register_stored_only_to_make_room_is_not_read() {
    // push ecx; mov eax, [esp + 8]; mov [esp], eax; add eax, [esp]; pop ecx; ret
    let room = [
        0x51, 0x8b, 0x44, 0x24, 0x08, 0x89, 0x04, 0x24, 0x03, 0x04, 0x24, 0x59, 0xc3,
    ];
    assert_eq!(alone(&room), (0, ECX));
    // push ecx; pop edx; ret
    assert_eq!(alone(&[0x51, 0x5a, 0xc3]), (0, ECX));
    // push ebp; mov ebp, esp; push ecx; mov [ebp - 4], 0; mov eax, [ebp - 4]; leave; ret
    let framed = [
        0x55, 0x89, 0xe5, 0x51, 0xc7, 0x45, 0xfc, 0, 0, 0, 0, 0x8b, 0x45, 0xfc, 0xc9, 0xc3,
    ];
    assert_eq!(alone(&framed), (0, ECX));
    // push eax; mov al, [esp + 8]; mov ecx, eax; mov edx, 1; shl edx, cl; pop eax; ret
    let copied = [
        0x50, 0x8a, 0x44, 0x24, 0x08, 0x89, 0xc1, 0xba, 1, 0, 0, 0, 0xd3, 0xe2, 0x58, 0xc3,
    ];
    assert_eq!(alone(&copied), (0, EAX));
    // push eax; call next; next: pop ecx; mov eax, [ecx]; add esp, 4; ret
    let positioned = [
        0x50, 0xe8, 0, 0, 0, 0, 0x59, 0x8b, 0x01, 0x83, 0xc4, 0x04, 0xc3,
    ];
    assert_eq!(alone(&positioned), (0, EAX));
}

#[test]
fn a_register_read_back_from_the_stack_is_read() {
    // push ecx; mov eax, [esp]; pop ecx; ret
    assert_eq!(alone(&[0x51, 0x8b, 0x04, 0x24, 0x59, 0xc3]).0, ECX);
    // push ebp; mov ebp, esp; push ecx; movzx eax, byte [ebp - 4]; leave; ret
    let byte = [0x55, 0x89, 0xe5, 0x51, 0x0f, 0xb6, 0x45, 0xfc, 0xc9, 0xc3];
    assert_eq!(alone(&byte).0, 0x10);
    // push ecx; pop edx; mov eax, edx; ret
    assert_eq!(alone(&[0x51, 0x5a, 0x89, 0xd0, 0xc3]).0, ECX);
    // push ecx; pop eax; ret: the result may be the argument
    assert_eq!(alone(&[0x51, 0x58, 0xc3]).0, ECX);
    // push ecx; mov ecx, 1; pop ecx; mov eax, [ecx]; ret
    let restored = [0x51, 0xb9, 1, 0, 0, 0, 0x59, 0x8b, 0x01, 0xc3];
    assert_eq!(alone(&restored).0, ECX);
}

#[test]
fn a_register_pushed_before_a_call_is_read_where_the_callee_takes_it() {
    // mov eax, [esp + 4]; ret
    let takes = (LEAF, vec![0x8b, 0x44, 0x24, 0x04, 0xc3]);
    let takes_nothing = (
        LEAF,
        FIVE.iter().copied().chain([0xc3]).collect::<Vec<u8>>(),
    );
    // push ecx; call; pop ecx; ret
    let mut pushes = calling(CALLER, &[0x51], LEAF);
    pushes.insert(pushes.len() - 1, 0x59);
    let read = |leaf: &(u64, Vec<u8>)| {
        solved(&[leaf.clone(), (CALLER, pushes.clone())], &[])[&CALLER].read
    };
    assert_eq!(read(&takes), ECX);
    assert_eq!(read(&takes_nothing), 0);
    // Nothing is known of the callee, nor of the callers.
    assert_eq!(alone(&pushes).0, ECX);
    // call [edx]: a method reached through a table
    assert_eq!(alone(&[0x51, 0xff, 0x12, 0xc3]).0, ECX | EDX);
}

#[test]
fn a_slot_whose_address_a_call_takes_holds_what_the_call_wrote() {
    // push eax; lea eax, [esp]; push eax; call; add esp, 4; mov eax, [esp]; inc eax;
    // pop ecx; ret
    let mut pointed = vec![0x50, 0x8d, 0x04, 0x24, 0x50];
    pointed.extend(call(LEAF + pointed.len() as u64, OUTER));
    pointed.extend([0x83, 0xc4, 0x04, 0x8b, 0x04, 0x24, 0x40, 0x59, 0xc3]);
    assert_eq!(alone(&pointed), (0, EAX));
    // push eax; push 0; lea eax, [esp]; push eax; call; add esp, 8; mov eax, [esp]; ...:
    // the address is that of the slot below
    let mut beside = vec![0x50, 0x6a, 0x00, 0x8d, 0x04, 0x24, 0x50];
    beside.extend(call(LEAF + beside.len() as u64, OUTER));
    beside.extend([0x83, 0xc4, 0x08, 0x8b, 0x04, 0x24, 0x40, 0x59, 0xc3]);
    assert_eq!(alone(&beside).0, EAX);
    // mov eax, esp instead of the lea
    let mut moved = vec![0x50, 0x89, 0xe0, 0x50];
    moved.extend(call(LEAF + moved.len() as u64, OUTER));
    moved.extend([0x83, 0xc4, 0x04, 0x8b, 0x04, 0x24, 0x40, 0x59, 0xc3]);
    assert_eq!(alone(&moved), (0, EAX));
}

#[test]
fn a_slot_keeps_only_the_bytes_no_store_replaced() {
    // push ebp; mov ebp, esp; push eax; mov eax, [ebp + 8]; mov [ebp - 1], al;
    let store = [0x55, 0x89, 0xe5, 0x50, 0x8b, 0x45, 0x08, 0x88, 0x45, 0xff];
    // mov cl, [ebp - 1]; mov [eax + 2], cl; mov esp, ebp; pop ebp; ret
    let mut replaced = store.to_vec();
    replaced.extend([0x8a, 0x4d, 0xff, 0x88, 0x48, 0x02, 0x89, 0xec, 0x5d, 0xc3]);
    assert_eq!(alone(&replaced), (0, EAX));
    // mov cl, [ebp - 2] instead: the third byte of eax
    let mut beside = store.to_vec();
    beside.extend([0x8a, 0x4d, 0xfe, 0x88, 0x48, 0x02, 0x89, 0xec, 0x5d, 0xc3]);
    assert_eq!(alone(&beside), (EAX & 0x444, EAX));
}

#[test]
fn a_function_calling_itself_takes_the_registers_it_uses() {
    // push ebp; mov ebp, esp; push ebx; mov ebx, eax; mov eax, edx; push ecx; test ebx, ebx;
    // jle 1f; lea eax, [edx + edx*2]; lea edx, [eax + ebx]; lea eax, [ebx - 1]; call self;
    // xor eax, ebx; 1: pop edx; pop ebx; pop ebp; ret
    let mut code = vec![
        0x55, 0x89, 0xe5, 0x53, 0x89, 0xc3, 0x89, 0xd0, 0x51, 0x85, 0xdb, 0x7e, 0x10, 0x8d, 0x04,
        0x52, 0x8d, 0x14, 0x18, 0x8d, 0x43, 0xff,
    ];
    code.extend(call(LEAF + code.len() as u64, LEAF));
    code.extend([0x31, 0xd8, 0x5a, 0x5b, 0x5d, 0xc3]);
    // mov edx, eax
    let mut before = FIVE.to_vec();
    before.extend([0x89, 0xc2]);
    before.extend(FIVE);
    let sets = (CALLER, calling(CALLER, &before, LEAF));
    let inputs = solved(&[(LEAF, code), sets], &[])[&LEAF];
    assert!(inputs.first_in_eax);
    assert_eq!((inputs.read, inputs.stored), (EAX | EDX, ECX));
}

#[test]
fn a_register_read_in_a_case_of_a_jump_table_is_read() {
    // mov eax, [esp + 4]; jmp [eax*4 + 14]; mov eax, [ecx]; ret; the table: 11
    let mut code = vec![
        0x8b, 0x44, 0x24, 0x04, 0xff, 0x24, 0x85, 14, 0, 0, 0, 0x8b, 0x01, 0xc3,
    ];
    let size = code.len() as u64;
    code.extend([11, 0, 0, 0, 0xff, 0xff, 0xff, 0xff]);
    let program = Program::new(Image::from_code(Isa::I386, 0, code));
    assert_eq!(flow(&program, 0, size).unwrap().reads, ECX);
}

#[test]
fn a_branch_goes_where_its_relocation_says() {
    // jmp, to the next instruction but for its relocation; ret; mov eax, [ecx]; ret
    let code = [0xe9, 0, 0, 0, 0, 0xc3, 0x8b, 0x01, 0xc3];
    let relocated = |site| (site == LEAF).then_some(LEAF + 6);
    let flow = flow_in(
        &code,
        LEAF,
        relocated,
        |_| Callee::default(),
        |_| Vec::new(),
    );
    assert_eq!(flow.reads, ECX);
    assert!(flow.calls.is_empty());
}
