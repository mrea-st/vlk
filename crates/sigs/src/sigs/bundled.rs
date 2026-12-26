use super::{Database, Entry};
use vlk_base::target::Isa;

/// The signatures built into the program for one instruction set, as `build.rs` lays them
/// out.
#[derive(Clone, Copy)]
pub(super) struct Bundled {
    bytes: &'static [u8],
    records: &'static [Record],
}

/// Where the body, the name, the set, the calls and the constants of a signature are.
type Record = [[u8; 4]; 5];

fn place(number: [u8; 4]) -> usize {
    u32::from_le_bytes(number) as usize
}

impl Bundled {
    /// None where no signatures are built in for `isa`.
    pub(super) fn of(isa: Isa) -> Option<Self> {
        let bytes: &[u8] = match isa {
            Isa::X86_64 => include_bytes!(concat!(env!("OUT_DIR"), "/x86_64.bin")),
            Isa::AArch64 => include_bytes!(concat!(env!("OUT_DIR"), "/aarch64.bin")),
            Isa::I386 => include_bytes!(concat!(env!("OUT_DIR"), "/i386.bin")),
            Isa::Arm32 => include_bytes!(concat!(env!("OUT_DIR"), "/arm32.bin")),
            Isa::RiscV32
            | Isa::RiscV64
            | Isa::Mips32
            | Isa::Mips64
            | Isa::PowerPc
            | Isa::PowerPc64
            | Isa::Wasm32
            | Isa::Unsupported => return None,
        };
        let numbers = bytes.as_chunks::<4>().0;
        let records = numbers[2..].as_chunks::<5>().0;
        Some(Self {
            bytes,
            records: &records[..place(numbers[0])],
        })
    }

    fn sources(self) -> impl Iterator<Item = &'static [u8]> {
        self.list(self.bytes.as_chunks::<4>().0[1])
    }

    /// In the order of the lengths of the bodies and then of the bodies.
    pub(super) fn records(self) -> &'static [Record] {
        self.records
    }

    pub(super) fn body(self, record: &Record) -> &'static [u8] {
        self.text(record[0])
    }

    pub(super) fn name(self, record: &Record) -> &'static [u8] {
        self.text(record[1])
    }

    pub(super) fn set(self, record: &Record) -> &'static [u8] {
        self.text(record[2])
    }

    pub(super) fn calls(self, record: &Record) -> impl Iterator<Item = &'static [u8]> {
        self.list(record[3])
    }

    pub(super) fn constants(self, record: &Record) -> impl Iterator<Item = &'static [u8]> {
        self.list(record[4])
    }

    fn sized(self, at: [u8; 4]) -> (usize, &'static [u8]) {
        let (length, rest) = self.bytes[place(at)..]
            .split_first_chunk()
            .expect("a complete length");
        (place(*length), rest)
    }

    fn text(self, at: [u8; 4]) -> &'static [u8] {
        let (length, rest) = self.sized(at);
        &rest[..length]
    }

    fn list(self, at: [u8; 4]) -> impl Iterator<Item = &'static [u8]> {
        let (length, rest) = self.sized(at);
        let places = &rest.as_chunks::<4>().0[..length];
        places.iter().map(move |at| self.text(*at))
    }
}

pub(super) fn owned(text: &[u8]) -> String {
    String::from_utf8(text.to_vec()).expect("names are UTF-8")
}

/// The signatures built into the program for one instruction set, to add others to.
#[must_use]
pub fn bundled(isa: Isa) -> Database {
    let Some(bundled) = Bundled::of(isa) else {
        return Database::new(Vec::new());
    };
    let entries = bundled.records().iter().map(|record| {
        let bytes = bundled.body(record).to_vec();
        Entry {
            name: owned(bundled.name(record)),
            isa,
            size: bytes.len() as u64,
            bytes,
            calls: bundled.calls(record).map(owned).collect(),
            set: Some(owned(bundled.set(record))),
            constants: bundled.constants(record).map(<[u8]>::to_vec).collect(),
        }
    });
    let mut database = Database::new(entries.collect());
    database.sources = bundled.sources().map(owned).collect();
    database
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sigs::Signatures;

    #[test]
    fn signatures_read_in_place_equal_those_of_the_database() {
        for isa in [Isa::X86_64, Isa::AArch64, Isa::I386, Isa::Arm32] {
            let database = bundled(isa);
            let loaded = Signatures::of(&database, isa);
            let in_place = Signatures::bundled(isa);
            assert!(in_place.bodies().eq(loaded.bodies()));
            for at in 0..database.entries.len() {
                assert_eq!(in_place.name(at), loaded.name(at));
                assert_eq!(in_place.set(at), loaded.set(at));
                assert_eq!(in_place.calls(at), loaded.calls(at));
                assert_eq!(in_place.constants(at), loaded.constants(at));
            }
        }
    }

    #[test]
    fn rebuilt_json_matches_compact_entries_when_available() {
        let path = std::path::Path::new(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../target/library-signatures/defaults.json.gz"
        ));
        if !path.is_file() {
            return;
        }
        let expected: Database = Database::load(path).unwrap();
        let entries = |database: &Database| {
            let mut entries: Vec<String> = database
                .entries
                .iter()
                .map(|entry| serde_json::to_string(entry).unwrap())
                .collect();
            entries.sort();
            entries
        };
        let mut compact: Vec<String> = [Isa::X86_64, Isa::AArch64, Isa::I386, Isa::Arm32]
            .into_iter()
            .flat_map(|isa| entries(&bundled(isa)))
            .collect();
        compact.sort();
        assert_eq!(compact, entries(&expected));
    }

    #[test]
    fn compact_sets_match_manifest_and_stay_within_budget() {
        let manifest: serde_json::Value =
            serde_json::from_str(include_str!("../../../../tools/signatures/sets.json")).unwrap();
        for isa in [Isa::X86_64, Isa::AArch64, Isa::I386, Isa::Arm32] {
            let database = bundled(isa);
            let arch = match isa {
                Isa::X86_64 => "x86_64",
                Isa::AArch64 => "aarch64",
                Isa::I386 => "i386",
                Isa::Arm32 => "arm32",
                Isa::RiscV32
                | Isa::RiscV64
                | Isa::Mips32
                | Isa::Mips64
                | Isa::PowerPc
                | Isa::PowerPc64
                | Isa::Wasm32
                | Isa::Unsupported => {
                    unreachable!()
                }
            };
            assert_eq!(
                database.entries.len() as u64,
                manifest["embedded"][arch]["entries"]
            );
            assert!(!database.entries.is_empty());
            assert!(database.entries.iter().all(|entry| entry.isa == isa));
            if matches!(isa, Isa::X86_64 | Isa::AArch64) {
                for library in ["musl.", "mbedtls.", "libsodium.", "openssl.", "rust."] {
                    assert!(
                        database
                            .sources
                            .iter()
                            .any(|source| source.starts_with(library)),
                        "{arch} must include {library} signatures"
                    );
                }
            }
        }
        assert!(bundled(Isa::Unsupported).entries.is_empty());
        assert!(
            include_bytes!("../../signatures/x86_64.bin.gz").len()
                + include_bytes!("../../signatures/aarch64.bin.gz").len()
                + include_bytes!("../../signatures/i386.bin.gz").len()
                + include_bytes!("../../signatures/arm32.bin.gz").len()
                <= 2 * 1024 * 1024
        );
    }
}
