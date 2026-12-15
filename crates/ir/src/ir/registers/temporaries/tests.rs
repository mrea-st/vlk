use super::ALL;

#[test]
fn temporaries_an_instruction_set_uses_are_disjoint() {
    for temporary in ALL {
        assert!(
            temporary.first >= super::TEMP_BASE + 0x40
                && temporary.first + temporary.count <= super::super::VARIABLE_BASE,
            "{} lies outside the temporaries",
            temporary.name
        );
    }
    for (index, first) in ALL.iter().enumerate() {
        for second in &ALL[index + 1..] {
            let overlap = first.first < second.first + second.count
                && second.first < first.first + first.count;
            let shared = first.isas.iter().find(|isa| second.isas.contains(isa));
            assert!(
                !overlap || shared.is_none(),
                "{} and {} share a number on {:?}",
                first.name,
                second.name,
                shared
            );
        }
    }
}
