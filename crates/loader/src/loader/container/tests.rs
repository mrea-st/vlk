use std::io::Write;

use super::select;

fn fixture(name: &str) -> Vec<u8> {
    std::fs::read(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/fixtures")
            .join(name),
    )
    .unwrap()
}

fn ar(members: &[(&str, &[u8])]) -> Vec<u8> {
    let mut bytes = b"!<arch>\n".to_vec();
    for (name, data) in members {
        let header = format!(
            "{:<16}{:<12}{:<6}{:<6}{:<8}{:<10}`\n",
            format!("{name}/"),
            0,
            0,
            0,
            644,
            data.len()
        );
        bytes.extend_from_slice(header.as_bytes());
        bytes.extend_from_slice(data);
        if data.len() % 2 == 1 {
            bytes.push(b'\n');
        }
    }
    bytes
}

/// A ZIP file of `members`, each stored (method 0) or deflated (method 8).
fn zip(members: &[(&str, &[u8], u16)]) -> Vec<u8> {
    let mut bytes = Vec::new();
    let mut directory = Vec::new();
    for (name, data, method) in members {
        let packed = match method {
            0 => data.to_vec(),
            _ => {
                let mut encoder =
                    flate2::write::DeflateEncoder::new(Vec::new(), flate2::Compression::default());
                encoder.write_all(data).unwrap();
                encoder.finish().unwrap()
            }
        };
        let offset = bytes.len() as u32;
        let fields = |signature: u32, central: bool| {
            let mut header = signature.to_le_bytes().to_vec();
            if central {
                header.extend_from_slice(&20u16.to_le_bytes());
            }
            header.extend_from_slice(&20u16.to_le_bytes());
            header.extend_from_slice(&0u16.to_le_bytes());
            header.extend_from_slice(&method.to_le_bytes());
            header.extend_from_slice(&[0; 8]);
            header.extend_from_slice(&(packed.len() as u32).to_le_bytes());
            header.extend_from_slice(&(data.len() as u32).to_le_bytes());
            header.extend_from_slice(&(name.len() as u16).to_le_bytes());
            header.extend_from_slice(&0u16.to_le_bytes());
            if central {
                header.extend_from_slice(&[0; 10]);
                header.extend_from_slice(&offset.to_le_bytes());
            }
            header.extend_from_slice(name.as_bytes());
            header
        };
        bytes.extend(fields(0x0403_4b50, false));
        bytes.extend_from_slice(&packed);
        directory.extend(fields(0x0201_4b50, true));
    }
    let start = bytes.len() as u32;
    bytes.extend_from_slice(&directory);
    bytes.extend_from_slice(&0x0605_4b50u32.to_le_bytes());
    bytes.extend_from_slice(&[0; 4]);
    bytes.extend_from_slice(&(members.len() as u16).to_le_bytes());
    bytes.extend_from_slice(&(members.len() as u16).to_le_bytes());
    bytes.extend_from_slice(&(directory.len() as u32).to_le_bytes());
    bytes.extend_from_slice(&start.to_le_bytes());
    bytes.extend_from_slice(&0u16.to_le_bytes());
    bytes
}

#[test]
fn a_library_with_one_object_opens_it() {
    let object = fixture("tail_calls.o");
    let library = ar(&[("notes.txt", b"text"), ("tail_calls.o", &object)]);
    let (bytes, container) = select(&library, None).unwrap().unwrap();
    assert_eq!(bytes, object);
    assert_eq!(container.format, "ar");
    assert_eq!(container.member, "tail_calls.o");
    assert_eq!(container.members, ["tail_calls.o"]);
    let missing = select(&library, Some("c.o")).unwrap_err().to_string();
    assert!(missing.contains("no member \"c.o\""), "{missing}");
}

#[test]
fn members_kept_elsewhere_or_cut_off_are_named() {
    let object = fixture("tail_calls.o");
    let thin = b"!<thin>\na.o/            0           0     0     644     4         `\n";
    let error = select(thin, None).unwrap_err().to_string();
    assert!(error.contains("thin"), "{error}");
    let library = ar(&[("tail_calls.o", &object)]);
    let cut = &library[..library.len() - 100];
    let error = select(cut, None).unwrap_err().to_string();
    assert!(error.contains("tail_calls.o"), "{error}");
}

#[test]
fn zip_members_are_stored_or_deflated() {
    let object = fixture("tail_calls.o");
    let library = fixture("com_x86_64.dll");
    let package = zip(&[
        ("AndroidManifest.xml", b"<manifest/>", 8),
        ("lib/arm64-v8a/libtail.so", &object, 8),
        ("lib/x86_64/libcom.dll", &library, 0),
    ]);
    let error = select(&package, None).unwrap_err().to_string();
    assert!(
        error.contains("lib/arm64-v8a/libtail.so, lib/x86_64/libcom.dll"),
        "{error}"
    );
    let (bytes, container) = select(&package, Some("lib/arm64-v8a/libtail.so"))
        .unwrap()
        .unwrap();
    assert_eq!(bytes, object);
    assert_eq!(container.format, "zip");
    let (bytes, _) = select(&package, Some("lib/x86_64/libcom.dll"))
        .unwrap()
        .unwrap();
    assert_eq!(bytes, library);
}

#[test]
fn other_inputs_pass_through_unless_a_member_is_asked_for() {
    let object = fixture("tail_calls.o");
    assert!(select(&object, None).unwrap().is_none());
    assert!(select(&object, Some("x.o")).is_err());
}

#[test]
fn damaged_zip_files_are_errors() {
    let object = fixture("tail_calls.o");
    let package = zip(&[("lib/x.so", &object, 8)]);
    for cut in [package.len() - 10, package.len() / 2, 40] {
        assert!(
            select(&package[..cut], Some("lib/x.so")).is_err(),
            "cut at {cut}"
        );
    }
    let mut corrupt = package;
    corrupt[40..60].fill(0xff);
    assert!(select(&corrupt, Some("lib/x.so")).is_err());
}
