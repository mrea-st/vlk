//! The compact exception tables of `__CxxFrameHandler4`, whose numbers take one to five
//! bytes and whose fields are left out where a flag says so.

use super::{Catch, Tables, Try, code};
use crate::loader::Image;
use crate::loader::image_reads::word;
use crate::loader::unwind::lsda::Rows;

struct Reader<'a> {
    image: &'a Image,
    base: u64,
    at: u64,
}

impl Reader<'_> {
    fn bytes(&mut self, count: u64) -> Option<u64> {
        let value = word(self.image, self.at, count)?;
        self.at = self.at.checked_add(count)?;
        Some(value)
    }

    fn relative(&mut self) -> Option<u32> {
        Some(self.bytes(4)? as u32)
    }

    /// A number whose length its lowest bits tell.
    fn number(&mut self) -> Option<u32> {
        let first = word(self.image, self.at, 1)?;
        let length = 1 + (first & 15).trailing_ones();
        if length == 5 {
            self.at = self.at.checked_add(1)?;
            return self.relative();
        }
        Some((self.bytes(length.into())? >> length) as u32)
    }

    fn table(&self, address: u32) -> Option<Self> {
        Some(Self {
            image: self.image,
            base: self.base,
            at: self.base.checked_add(address.into())?,
        })
    }
}

/// The tables of the code at `function` that the record at `address` describes.
pub(super) fn tables(
    image: &Image,
    base: u64,
    address: u64,
    function: u64,
    left: &mut Rows,
) -> Option<Tables> {
    let mut record = Reader {
        image,
        base,
        at: address,
    };
    let flags = record.bytes(1)?;
    if flags & 0x80 != 0 {
        return None;
    }
    if flags & 4 != 0 {
        record.number()?;
    }
    if flags & 8 != 0 {
        record.relative()?;
    }
    let tried = if flags & 0x10 != 0 {
        Some(record.relative()?)
    } else {
        None
    };
    let at = record.relative()?;
    let mut states = record.table(at)?;
    // Code laid out in several parts has a table for each.
    if flags & 2 != 0 {
        let parts = states.number()?;
        let mut found = None;
        for _ in 0..parts {
            left.take(1)?;
            let (start, table) = (states.relative()?, states.relative()?);
            if base.checked_add(start.into()) == Some(function) {
                found = Some(table);
                break;
            }
        }
        states = record.table(found?)?;
    }
    Some(Tables {
        states: self::states(&mut states, function, left)?,
        tries: match tried {
            Some(tried) => tries(&mut record.table(tried)?, left)?,
            None => Vec::new(),
        },
    })
}

fn states(table: &mut Reader<'_>, function: u64, left: &mut Rows) -> Option<Vec<(u64, i32)>> {
    let mut states = Vec::new();
    let mut address = function;
    for _ in 0..table.number()? {
        left.take(1)?;
        let distance = table.number()?;
        if distance == 0 && !states.is_empty() {
            return None;
        }
        address = address.checked_add(distance.into())?;
        states.push((address, table.number()?.wrapping_sub(1) as i32));
    }
    Some(states)
}

fn tries(table: &mut Reader<'_>, left: &mut Rows) -> Option<Vec<Try>> {
    let mut tries = Vec::new();
    for _ in 0..table.number()? {
        left.take(1)?;
        let [low, high, last] = [table.number()?, table.number()?, table.number()?];
        let [low, high, last] = [low, high, last].map(|state| state as i32);
        let handlers = table.relative()?;
        if low < 0 || high < low || last <= high {
            continue;
        }
        tries.push(Try {
            low,
            high,
            catches: catches(&mut table.table(handlers)?, left)?,
        });
    }
    Some(tries)
}

fn catches(table: &mut Reader<'_>, left: &mut Rows) -> Option<Vec<Catch>> {
    let mut catches = Vec::new();
    for _ in 0..table.number()? {
        left.take(1)?;
        let fields = table.bytes(1)?;
        let continuations = fields >> 4 & 3;
        if fields >> 6 != 0 || continuations == 3 {
            return None;
        }
        let flags = if fields & 1 != 0 { table.number()? } else { 0 };
        let descriptor = if fields & 2 != 0 {
            table.relative()?
        } else {
            0
        };
        if fields & 4 != 0 {
            table.number()?;
        }
        let address = table.base.checked_add(table.relative()?.into())?;
        for _ in 0..continuations {
            if fields & 8 != 0 {
                table.relative()?;
            } else {
                table.number()?;
            }
        }
        if code(table.image, address) {
            catches.push(Catch {
                flags,
                descriptor,
                address,
            });
        }
    }
    Some(catches)
}
