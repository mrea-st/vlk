use super::{LZSS_HEADER, adler32, lzss, payload};

fn der(tag: u8, contents: &[u8]) -> Vec<u8> {
    let mut bytes = vec![tag];
    let length = contents.len();
    if length < 0x80 {
        bytes.push(length as u8);
    } else {
        let digits: Vec<u8> = length
            .to_be_bytes()
            .into_iter()
            .skip_while(|digit| *digit == 0)
            .collect();
        bytes.push(0x80 | digits.len() as u8);
        bytes.extend(digits);
    }
    bytes.extend_from_slice(contents);
    bytes
}

fn im4p(kind: &str, data: &[u8], after: &[u8]) -> Vec<u8> {
    let mut contents = der(0x16, b"IM4P");
    contents.extend(der(0x16, kind.as_bytes()));
    contents.extend(der(0x16, b"a payload made for a test"));
    contents.extend(der(0x04, data));
    contents.extend_from_slice(after);
    der(0x30, &contents)
}

/// The LZSS form of `bytes`, taking at each place the longest copy of what
/// came before that the window still holds.
fn compress(bytes: &[u8]) -> Vec<u8> {
    const WINDOW: usize = 4096;
    const START: usize = WINDOW - 18;
    // What the window has held: its first spaces, then the bytes.
    let mut seen = vec![b' '; START];
    seen.extend_from_slice(bytes);
    let mut out = Vec::new();
    let mut at = 0;
    while at < bytes.len() {
        let flags_at = out.len();
        out.push(0u8);
        for bit in 0..8 {
            if at >= bytes.len() {
                break;
            }
            let here = START + at;
            let longest = (bytes.len() - at).min(18);
            let (mut best, mut from) = (0, 0);
            for source in here.saturating_sub(1024)..here {
                let length = (0..longest)
                    .take_while(|&offset| seen[source + offset] == seen[here + offset])
                    .count();
                if length > best {
                    (best, from) = (length, source);
                }
            }
            if best >= 3 {
                let position = from % WINDOW;
                out.push(position as u8);
                out.push(((position >> 4) & 0xf0) as u8 | (best - 3) as u8);
                at += best;
            } else {
                out[flags_at] |= 1 << bit;
                out.push(bytes[at]);
                at += 1;
            }
        }
    }
    out
}

fn complzss(bytes: &[u8]) -> Vec<u8> {
    let compressed = compress(bytes);
    let mut data = b"complzss".to_vec();
    data.extend(adler32(bytes).to_be_bytes());
    data.extend((bytes.len() as u32).to_be_bytes());
    data.extend((compressed.len() as u32).to_be_bytes());
    data.resize(LZSS_HEADER, 0);
    data.extend(compressed);
    data
}

/// The compression sequence after an LZFSE payload: the algorithm, one,
/// and the size.
fn lzfse_info(size: usize) -> Vec<u8> {
    let mut contents = der(0x02, &[1]);
    let digits: Vec<u8> = (size as u32).to_be_bytes().to_vec();
    contents.extend(der(0x02, &[[0].as_slice(), &digits].concat()));
    der(0x30, &contents)
}

/// The sample, and its first thousand bytes, compressed with LZFSE: the
/// whole into an entropy-coded block, the part into an LZVN one.
const LZFSE: [(&[u8], usize); 2] = [
    (
        include_bytes!("../../../../../tests/fixtures/img4/sample.lzfse"),
        usize::MAX,
    ),
    (
        include_bytes!("../../../../../tests/fixtures/img4/small.lzfse"),
        1000,
    ),
];

fn sample() -> Vec<u8> {
    let mut bytes = b"\xcf\xfa\xed\xfe".to_vec();
    for round in 0..200u32 {
        bytes.extend(format!("entry {} of the table; ", round % 7).as_bytes());
        bytes.extend(round.to_le_bytes());
    }
    bytes
}

#[test]
fn the_checksum_is_adler_32() {
    assert_eq!(adler32(b""), 1);
    assert_eq!(adler32(b"Wikipedia"), 0x11e6_0398);
}

#[test]
fn literals_and_references_into_the_spaces_the_window_starts_with() {
    assert_eq!(lzss(b"\xffabcdefgh", 8), b"abcdefgh");
    // A reference to the start of the window copies three of its spaces.
    assert_eq!(lzss(b"\x02\x00\x00x\x00\x00", 4), b"   x");
    // A reference may copy what it writes itself.
    assert_eq!(lzss(b"\x01a\xee\xf2", 6), b"aaaaaa");
}

#[test]
fn compressed_bytes_decode_to_what_was_compressed() {
    let bytes = sample();
    let compressed = compress(&bytes);
    assert!(compressed.len() < bytes.len() / 2);
    assert_eq!(lzss(&compressed, bytes.len()), bytes);
}

#[test]
fn an_im4p_gives_its_payload_stored_or_decompressed() {
    let bytes = sample();
    for data in [bytes.clone(), complzss(&bytes)] {
        let (payload, container) = payload(&im4p("krnl", &data, &[]))
            .expect("a payload")
            .expect("an Image4 file");
        assert_eq!(payload, bytes);
        assert_eq!(container.format, "im4p");
        assert_eq!(container.member, "krnl");
    }
}

#[test]
fn an_lzfse_payload_decompresses_to_its_declared_size() {
    let bytes = sample();
    for (data, length) in LZFSE {
        let expected = &bytes[..length.min(bytes.len())];
        assert!(data.starts_with(b"bvx"));
        let (payload, container) = payload(&im4p("krnl", data, &lzfse_info(expected.len())))
            .expect("a payload")
            .expect("an Image4 file");
        assert_eq!(payload, expected);
        assert!(payload.starts_with(b"\xcf\xfa\xed\xfe"));
        assert_eq!(container.notes, ["the payload was decompressed from LZFSE"]);
    }
}

#[test]
fn damaged_or_missized_lzfse_payloads_are_refused() {
    let bytes = sample();
    let (data, _) = LZFSE[0];
    let info = lzfse_info(bytes.len());
    for end in [4, 8, data.len() / 2, data.len() - 4] {
        assert!(
            payload(&im4p("krnl", &data[..end], &info)).is_err(),
            "{end}"
        );
    }
    assert!(payload(&im4p("krnl", data, &[])).is_err());
    assert!(payload(&im4p("krnl", data, &lzfse_info(bytes.len() + 1))).is_err());
    assert!(payload(&im4p("krnl", data, &lzfse_info(bytes.len() - 1))).is_err());
    assert!(payload(&im4p("krnl", data, &lzfse_info(usize::MAX >> 1))).is_err());
    let mut other = info.clone();
    other[4] = 2;
    assert!(payload(&im4p("krnl", data, &other)).is_err());
    let mut damaged = data.to_vec();
    for at in (8..damaged.len()).step_by(7) {
        damaged[at] ^= 0x5a;
        let _ = payload(&im4p("krnl", &damaged, &info));
    }
}

#[test]
fn an_img4_gives_the_payload_of_its_im4p() {
    let bytes = sample();
    let mut contents = der(0x16, b"IMG4");
    contents.extend(im4p("krnl", &complzss(&bytes), &[]));
    contents.extend(der(0xa0, &der(0x30, b"")));
    let (payload, _) = payload(&der(0x30, &contents))
        .expect("a payload")
        .expect("an Image4 file");
    assert_eq!(payload, bytes);
}

#[test]
fn encrypted_and_damaged_payloads_are_refused() {
    let bytes = sample();
    let encrypted = im4p("krnl", &bytes, &der(0x04, b"a key bag"));
    assert!(payload(&encrypted).is_err());
    let mut damaged = complzss(&bytes);
    let last = damaged.len() - 1;
    damaged[last] ^= 0x55;
    assert!(payload(&im4p("krnl", &damaged, &[])).is_err());
    assert!(payload(&im4p("krnl", &damaged[..LZSS_HEADER - 1], &[])).is_err());
}

#[test]
fn other_files_are_not_image4_files() {
    assert!(payload(b"\x7fELF").expect("no error").is_none());
    assert!(
        payload(&der(0x30, &der(0x16, b"IM4M")))
            .expect("no error")
            .is_none()
    );
    let whole = im4p("krnl", &sample(), &[]);
    for end in 0..whole.len() {
        let _ = payload(&whole[..end]);
    }
}
