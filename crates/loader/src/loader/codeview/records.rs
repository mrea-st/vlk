/// The kinds of symbol records read, as the format names them without `S_`.
pub(super) mod symbol {
    pub const END: u16 = 0x0006;
    pub const FRAMEPROC: u16 = 0x1012;
    pub const BLOCK32: u16 = 0x1103;
    pub const BPREL32: u16 = 0x110b;
    pub const LDATA32: u16 = 0x110c;
    pub const GDATA32: u16 = 0x110d;
    pub const PUB32: u16 = 0x110e;
    pub const LPROC32: u16 = 0x110f;
    pub const GPROC32: u16 = 0x1110;
    pub const REGREL32: u16 = 0x1111;
    pub const LOCAL: u16 = 0x113e;
    pub const DEFRANGE: u16 = 0x113f;
    pub const DEFRANGE_REGISTER: u16 = 0x1141;
    pub const DEFRANGE_FRAMEPOINTER_REL: u16 = 0x1142;
    pub const DEFRANGE_FRAMEPOINTER_REL_FULL_SCOPE: u16 = 0x1144;
    pub const DEFRANGE_REGISTER_REL: u16 = 0x1145;
    pub const LPROC32_ID: u16 = 0x1146;
    pub const GPROC32_ID: u16 = 0x1147;
    pub const INLINESITE: u16 = 0x114d;
    pub const INLINESITE_END: u16 = 0x114e;
    pub const PROC_ID_END: u16 = 0x114f;
    pub const INLINESITE2: u16 = 0x115d;
}

/// The kinds of type records read, as the format names them without `LF_`.
pub(super) mod leaf {
    pub const MODIFIER: u16 = 0x1001;
    pub const POINTER: u16 = 0x1002;
    pub const PROCEDURE: u16 = 0x1008;
    pub const MFUNCTION: u16 = 0x1009;
    pub const ARGLIST: u16 = 0x1201;
    pub const FIELDLIST: u16 = 0x1203;
    pub const BITFIELD: u16 = 0x1205;
    pub const BCLASS: u16 = 0x1400;
    pub const VBCLASS: u16 = 0x1401;
    pub const IVBCLASS: u16 = 0x1402;
    pub const INDEX: u16 = 0x1404;
    pub const VFUNCTAB: u16 = 0x1409;
    pub const ENUMERATE: u16 = 0x1502;
    pub const ARRAY: u16 = 0x1503;
    pub const CLASS: u16 = 0x1504;
    pub const STRUCTURE: u16 = 0x1505;
    pub const UNION: u16 = 0x1506;
    pub const ENUM: u16 = 0x1507;
    pub const MEMBER: u16 = 0x150d;
    pub const STMEMBER: u16 = 0x150e;
    pub const METHOD: u16 = 0x150f;
    pub const NESTTYPE: u16 = 0x1510;
    pub const ONEMETHOD: u16 = 0x1511;
    pub const FUNC_ID: u16 = 0x1601;
    pub const MFUNC_ID: u16 = 0x1602;
}

pub(super) struct Reader<'a>(pub &'a [u8]);

impl<'a> Reader<'a> {
    pub fn take(&mut self, count: usize) -> Option<&'a [u8]> {
        let (head, tail) = self.0.split_at_checked(count)?;
        self.0 = tail;
        Some(head)
    }

    pub fn u16(&mut self) -> Option<u16> {
        self.take(2)
            .map(|bytes| u16::from_le_bytes([bytes[0], bytes[1]]))
    }

    pub fn u32(&mut self) -> Option<u32> {
        self.take(4)
            .map(|bytes| u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]))
    }

    pub fn name(&mut self) -> Option<String> {
        let end = self.0.iter().position(|byte| *byte == 0)?;
        let name = std::str::from_utf8(&self.0[..end]).ok().map(str::to_owned);
        self.0 = &self.0[end + 1..];
        name
    }

    pub fn number(&mut self) -> Option<u64> {
        self.signed().and_then(|value| u64::try_from(value).ok())
    }

    /// The value of a numeric leaf: the leaf itself below 0x8000, and the
    /// number of the kind it names after it.
    pub fn signed(&mut self) -> Option<i128> {
        let leaf = self.u16()?;
        Some(match leaf {
            0..0x8000 => leaf.into(),
            0x8000 => i8::from_le_bytes(self.array()?).into(),
            0x8001 => i16::from_le_bytes(self.array()?).into(),
            0x8002 => self.u16()?.into(),
            0x8003 => i32::from_le_bytes(self.array()?).into(),
            0x8004 => self.u32()?.into(),
            0x8009 => i64::from_le_bytes(self.array()?).into(),
            0x800a => u64::from_le_bytes(self.array()?).into(),
            _ => return None,
        })
    }

    fn array<const N: usize>(&mut self) -> Option<[u8; N]> {
        self.take(N)?.try_into().ok()
    }
}

pub(super) fn records(mut bytes: &[u8]) -> impl Iterator<Item = (u16, &[u8])> {
    std::iter::from_fn(move || {
        let mut reader = Reader(bytes);
        let Some(len) = reader.u16() else {
            bytes = &[];
            return None;
        };
        let Some(record) = reader.take(usize::from(len)) else {
            bytes = &[];
            return None;
        };
        bytes = reader.0;
        let mut record = Reader(record);
        match record.u16() {
            Some(kind) => Some((kind, record.0)),
            None => Some((0, &[][..])),
        }
    })
}

#[cfg(kani)]
mod proofs {
    #[kani::proof]
    #[kani::unwind(20)]
    fn codeview_records() {
        let bytes: [u8; 16] = kani::any();
        let len: usize = kani::any();
        kani::assume(len <= bytes.len());
        let mut reader = super::Reader(&bytes[..len]);
        let count: usize = kani::any();
        let result = reader.take(count);
        assert_eq!(result.is_some(), count <= len);
        if let Some(data) = result {
            assert_eq!(data, &bytes[..count]);
            assert_eq!(reader.0, &bytes[count..len]);
        } else {
            assert_eq!(reader.0, &bytes[..len]);
        }
        let numeric = reader.0;
        let number = reader.number();
        assert!(reader.0.len() <= numeric.len());
        if numeric.len() >= 10 && numeric[..2] == [0x0a, 0x80] {
            assert_eq!(
                number,
                Some(u64::from_le_bytes(numeric[2..10].try_into().unwrap()))
            );
            assert_eq!(reader.0, &numeric[10..]);
        }
        kani::cover!(
            number.is_some_and(|value| value > u64::from(u32::MAX)),
            "a 64-bit numeric leaf is read"
        );
        let mut count = 0;
        for (_, record) in super::records(&bytes[..len]) {
            assert!(record.len() <= len);
            count += 1;
        }
        assert!(count <= len / 2);
        kani::cover!(count >= 2, "multiple records are visited");
    }
}
