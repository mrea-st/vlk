//! Lays the bundled signatures out so that they are matched where they lie in the program.
//!
//! All numbers are 32 bits, little-endian, and all places are offsets into the file:
//! - how many signatures there are, and the place of the list of their sources;
//! - for each signature, in the order of the lengths of the bodies and then of the bodies,
//!   the places of its body, name, set, list of calls and list of constants;
//! - what these places hold, each only once: a length and as many bytes, or for a list as
//!   many places.

use std::collections::HashMap;
use std::io::Read;
use std::path::Path;

const HEADER: usize = 8;
const RECORD: usize = 20;

struct Signature<'a> {
    body: &'a [u8],
    name: &'a [u8],
    set: &'a [u8],
    calls: Vec<&'a [u8]>,
    constants: Vec<&'a [u8]>,
}

fn number(bytes: &mut &[u8]) -> usize {
    let (number, rest) = bytes.split_first_chunk().expect("a complete number");
    *bytes = rest;
    u32::from_le_bytes(*number) as usize
}

fn text<'a>(bytes: &mut &'a [u8]) -> &'a [u8] {
    let length = number(bytes);
    let (text, rest) = bytes.split_at(length);
    *bytes = rest;
    text
}

fn list<'a>(bytes: &mut &'a [u8]) -> Vec<&'a [u8]> {
    (0..number(bytes)).map(|_| text(bytes)).collect()
}

fn little_endian(number: usize) -> [u8; 4] {
    u32::try_from(number).expect("a small file").to_le_bytes()
}

struct Output {
    bytes: Vec<u8>,
    placed: HashMap<Vec<u8>, usize>,
}

impl Output {
    fn place(&mut self, content: Vec<u8>) -> usize {
        *self.placed.entry(content).or_insert_with_key(|content| {
            let at = self.bytes.len();
            self.bytes.extend_from_slice(content);
            at
        })
    }

    fn text(&mut self, text: &[u8]) -> usize {
        self.place([&little_endian(text.len()), text].concat())
    }

    fn list(&mut self, texts: &[&[u8]]) -> usize {
        let mut content = little_endian(texts.len()).to_vec();
        for text in texts {
            content.extend(little_endian(self.text(text)));
        }
        self.place(content)
    }
}

fn laid_out(mut packed: &[u8]) -> Vec<u8> {
    let bytes = &mut packed;
    *bytes = bytes.strip_prefix(b"VLKSIG1").expect("packed signatures");
    let sources = list(bytes);
    let mut signatures: Vec<_> = (0..number(bytes))
        .map(|_| Signature {
            name: text(bytes),
            set: text(bytes),
            body: text(bytes),
            calls: list(bytes),
            constants: list(bytes),
        })
        .collect();
    assert!(bytes.is_empty(), "nothing after the last signature");
    signatures.sort_by_key(|signature| (signature.body.len(), signature.body));
    let mut output = Output {
        bytes: vec![0; HEADER + RECORD * signatures.len()],
        placed: HashMap::new(),
    };
    let mut head = little_endian(signatures.len()).to_vec();
    head.extend(little_endian(output.list(&sources)));
    for signature in &signatures {
        for place in [
            output.text(signature.body),
            output.text(signature.name),
            output.text(signature.set),
            output.list(&signature.calls),
            output.list(&signature.constants),
        ] {
            head.extend(little_endian(place));
        }
    }
    output.bytes[..head.len()].copy_from_slice(&head);
    output.bytes
}

fn main() {
    println!("cargo::rerun-if-changed=build.rs");
    let directory = std::env::var_os("OUT_DIR").expect("the directory cargo names");
    for isa in ["x86_64", "aarch64", "i386", "arm32"] {
        let path = format!("signatures/{isa}.bin.gz");
        println!("cargo::rerun-if-changed={path}");
        let file = std::fs::File::open(&path).expect("the packed signatures");
        let mut packed = Vec::new();
        flate2::read::GzDecoder::new(file)
            .read_to_end(&mut packed)
            .expect("valid gzip");
        let output = Path::new(&directory).join(format!("{isa}.bin"));
        std::fs::write(output, laid_out(&packed)).expect("write the signatures");
    }
}
