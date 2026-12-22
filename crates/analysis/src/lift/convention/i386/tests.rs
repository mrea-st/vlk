use super::*;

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
    let flows = functions
        .iter()
        .map(|(addr, code)| (*addr, flow_in(code, *addr, |_| None)))
        .collect();
    let last = functions.last().unwrap().0;
    let mut found: Vec<u64> = solve(
        &flows,
        |_| true,
        |addr| addr != last,
        &declared.iter().copied().collect(),
    )
    .into_iter()
    .collect();
    found.sort_unstable();
    found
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
    assert_eq!(found(&[pushes.clone(), sets], &[]), [LEAF]);
    assert!(found(&[pushes, uses], &[]).is_empty());
}

#[test]
fn a_constant_made_from_a_register_does_not_read_it() {
    for code in [
        vec![0x31, 0xc0, 0xc3],       // xor eax, eax
        vec![0x19, 0xc0, 0xc3],       // sbb eax, eax
        vec![0x83, 0xe0, 0x00, 0xc3], // and eax, 0
        vec![0x83, 0xc8, 0xff, 0xc3], // or eax, -1
    ] {
        assert_eq!(flow_in(&code, LEAF, |_| None).reads, 0, "{code:x?}");
    }
    // and eax, 1
    assert_eq!(
        flow_in(&[0x83, 0xe0, 0x01, 0xc3], LEAF, |_| None).reads,
        EAX
    );
}

#[test]
fn debug_information_decides_before_the_code() {
    let unset = (CALLER, calling(CALLER, &[], LEAF));
    let set = (CALLER, calling(CALLER, &FIVE, LEAF));
    let leaf = (LEAF, TRIPLE.to_vec());
    assert_eq!(found(&[leaf.clone(), unset], &[(LEAF, 0b101)]), [LEAF]);
    assert!(found(&[leaf, set], &[(LEAF, 0b110)]).is_empty());
}
