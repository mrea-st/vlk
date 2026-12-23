//! The compact exception tables of `__CxxFrameHandler4`, whose numbers take one to five
//! bytes and whose fields are left out where a flag says so.

use super::{Catch, Tables, Try, code};
use crate::loader::Image;
use crate::loader::classes::msvc_decorated_name;
use crate::loader::image_reads::word;
use crate::loader::unwind::lsda::Rows;

struct Reader<'a> {
    image: &'a Image,
    base: u64,
    at: u64,
    /// The function the tables are of, and how many states it has.
    function: u64,
    states: u32,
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
            at: self.base.checked_add(address.into())?,
            ..*self
        })
    }

    /// The number of a state, all of which the unwind map lists.
    fn state(&mut self) -> Option<i32> {
        let state = self.number()?;
        (state < self.states).then_some(state as i32)
    }
}

/// The tables of the code at `function` that the record at `address`
/// describes, none where anything in them is not as the compiler writes it: the record has
/// no number that tells what it is.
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
        function,
        states: 0,
    };
    let flags = record.bytes(1)?;
    if flags & 0x80 != 0 {
        return None;
    }
    if flags & 4 != 0 {
        record.number()?;
    }
    if flags & 8 != 0 {
        let unwound = record.relative()?;
        record.states = record.table(unwound)?.number()?;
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
        states: self::states(&mut states, left)?,
        tries: match tried {
            Some(tried) => tries(&mut record.table(tried)?, left)?,
            None => Vec::new(),
        },
    })
}

fn states(table: &mut Reader<'_>, left: &mut Rows) -> Option<Vec<(u64, i32)>> {
    let mut states = Vec::new();
    let mut address = table.function;
    for _ in 0..table.number()? {
        left.take(1)?;
        let further = table.number()?;
        address = address.checked_add(further.into())?;
        // One more than the state, with zero for code outside of all.
        let state = table.number()?;
        if further == 0 && !states.is_empty() || state > table.states || !code(table.image, address)
        {
            return None;
        }
        states.push((address, state as i32 - 1));
    }
    Some(states)
}

fn tries(table: &mut Reader<'_>, left: &mut Rows) -> Option<Vec<Try>> {
    let mut tries = Vec::new();
    for _ in 0..table.number()? {
        left.take(1)?;
        let [low, high, last] = [table.state()?, table.state()?, table.state()?];
        let handlers = table.relative()?;
        let catches = catches(&mut table.table(handlers)?, left)?;
        if high < low || last <= high || catches.is_empty() {
            return None;
        }
        tries.push(Try { low, high, catches });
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
            let descriptor = table.relative()?;
            msvc_decorated_name(table.image, table.base.checked_add(descriptor.into())?)?;
            descriptor
        } else {
            0
        };
        if fields & 4 != 0 {
            table.number()?;
        }
        let address = table.base.checked_add(table.relative()?.into())?;
        for _ in 0..continuations {
            let place = if fields & 8 != 0 {
                table.base.checked_add(table.relative()?.into())?
            } else {
                table.function.checked_add(table.number()?.into())?
            };
            if !code(table.image, place) {
                return None;
            }
        }
        if !code(table.image, address) {
            return None;
        }
        catches.push(Catch {
            flags,
            descriptor,
            address,
        });
    }
    Some(catches)
}
