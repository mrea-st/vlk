use super::demangle;

/// The names of objects built from tests/cases/swift/names.swift and of the
/// Swift fixture library, each with the form `swift demangle` prints it in,
/// as `tests/scripts/make_swift_fixtures.sh` writes them.
const NAMES: &str = include_str!("names.tsv");

/// Names using parts of the grammar the reader does not know: specializations
/// of a function's signature, and the parts an asynchronous function is
/// split into.
const UNREAD: &[&str] = &[
    "$s6corpus5TokenO21__derived_enum_equalsySbAC_ACtFZTf4nnd_n",
    "$s6corpus5fetch2idSSSi_tYaKFTY0_",
    "$sShyShyxGqd__nc7ElementQyd__RszSTRd__lufCSS_SaySSGTt0g5Tf4g_n",
];

fn names() -> impl Iterator<Item = (&'static str, &'static str)> {
    NAMES
        .lines()
        .map(|line| line.split_once('\t').expect("a name and its printed form"))
}

#[test]
fn names_print_as_the_swift_toolchain_prints_them() {
    let mut wrong = Vec::new();
    for (mangled, expected) in names() {
        let printed = demangle(mangled);
        let unread = UNREAD.contains(&mangled);
        if printed.as_deref() != (!unread).then_some(expected) {
            wrong.push(format!(
                "{mangled}\n  printed  {printed:?}\n  expected {expected}"
            ));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn a_mach_o_name_keeps_its_leading_underscore_out() {
    assert_eq!(
        demangle("_$s6shapes7CounterC4bump2byS2i_tF").as_deref(),
        Some("shapes.Counter.bump(by: Swift.Int) -> Swift.Int")
    );
}

#[test]
fn other_and_damaged_names_are_left_as_they_are() {
    for name in [
        "main",
        "_Z3fooi",
        "$s",
        "$s6shapes5PointVAZ",
        "$sSiXZ",
        "$s1aSS4",
    ] {
        assert_eq!(demangle(name), None, "{name}");
    }
    // Every part of a name is a name the reader takes apart without failing.
    for (mangled, _) in names() {
        for end in 0..mangled.len() {
            let _ = demangle(&mangled[..end]);
        }
    }
}

#[test]
fn deep_nesting_is_refused_rather_than_followed() {
    let nested = |depth: usize| format!("$s{}Si{}N", "Say".repeat(depth), "G".repeat(depth));
    assert_eq!(
        demangle(&nested(2)).as_deref(),
        Some("type metadata for [[Swift.Int]]")
    );
    assert_eq!(demangle(&nested(100_000)), None);
}
