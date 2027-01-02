use super::arguments::Arguments;
use super::format::format;
use super::scan::{Input, scan};
use super::strings::{check_size, string};
use crate::eval::domain::Domain;
use crate::eval::stdio::{Access, default_buffering_mode, valid_buffering_mode};
use vlk_base::target::Format;

#[derive(Clone, Copy, Debug)]
pub(crate) enum Operation {
    Open,
    Close,
    Read,
    Write,
    Fopen,
    Fclose,
    Fflush,
    Setvbuf,
    Setbuf,
    Fileno,
    Feof,
    Ferror,
    Fseek,
    Ftell,
    Rewind,
    Lseek,
    Puts,
    Putchar,
    Fputs,
    Fputc,
    Fwrite,
    Fread,
    Fgets,
    Fgetc,
    Gets,
    Getchar,
    Getline,
    Print {
        to: Text,
        /// Whether the arguments come in a `va_list`.
        list: bool,
        /// Whether a flag precedes the format, and the size of the
        /// destination if it is a buffer.
        checked: bool,
    },
    Scan {
        from: Text,
        list: bool,
        /// Whether `%i` reads the prefix `0b`.
        binary: bool,
    },
}

/// Where formatted text goes to or comes from.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Text {
    /// Standard input or output.
    Standard,
    Stream,
    Buffer,
    /// A buffer whose size the caller gives.
    Bounded,
    /// A new block, whose address the function stores.
    Allocated,
}

impl Text {
    fn format_index(self) -> usize {
        match self {
            Self::Standard => 0,
            Self::Stream | Self::Buffer | Self::Allocated => 1,
            Self::Bounded => 2,
        }
    }

    /// How many arguments the checked form has before the format besides.
    fn checks(self) -> usize {
        match self {
            Self::Standard | Self::Stream | Self::Allocated => 1,
            Self::Buffer | Self::Bounded => 2,
        }
    }
}

const EOF: u64 = u32::MAX as u64;

/// Where a stream reads or writes.
#[derive(Clone, Copy)]
enum Stream {
    /// Standard input, output or error, by descriptor.
    Standard(usize),
    File(u64),
}

pub(super) fn call<D: Domain>(domain: &mut D, operation: Operation) -> Result<D::Value, D::Error> {
    use Operation::*;
    let result = match operation {
        Open => open(domain)?,
        Close => close(domain)?,
        Read => read(domain)?,
        Write => write(domain)?,
        Fopen => open_stream(domain)?,
        Fclose | Fileno | Feof | Ferror => indicator(domain, operation)?,
        Fflush => {
            let token = domain.argument(0)?;
            domain.flush(token)?;
            if !domain.standard_streams().contains(&token) || token == 0 {
                domain
                    .files()
                    .flush(token)
                    .map_err(|message| domain.error(&message))?;
            }
            0
        }
        Fseek | Ftell | Rewind | Lseek => return seek(domain, operation),
        Setbuf | Setvbuf => set_buffering(domain, operation)?,
        Print { to, list, checked } => {
            let index = to.format_index() + if checked { to.checks() } else { 0 };
            print(domain, to, list, index)?
        }
        Scan { from, list, binary } => {
            let index = usize::from(!matches!(from, Text::Standard));
            let pattern = text(domain, index)?;
            let arguments = variable_arguments(domain, index, list)?;
            scan_call(domain, from, &pattern, arguments, binary)?
        }
        Putchar | Fputc => {
            let byte = domain.parameter(0, 8)?;
            let stream = if matches!(operation, Fputc) {
                stream_argument(domain, 1)?
            } else {
                Stream::Standard(1)
            };
            return Ok(if put(domain, stream, vec![byte.clone()])? {
                byte
            } else {
                domain.constant(EOF)
            });
        }
        Puts | Fputs => {
            let start = domain.argument(0)?;
            let mut text = string(domain, start, None)?;
            let stream = if matches!(operation, Fputs) {
                stream_argument(domain, 1)?
            } else {
                text.push(domain.constant(b'\n'.into()));
                Stream::Standard(1)
            };
            if put(domain, stream, text)? { 0 } else { EOF }
        }
        Fwrite => {
            let start = domain.argument(0)?;
            let size = domain.argument(1)?;
            let count = domain.argument(2)?;
            let stream = stream_argument(domain, 3)?;
            let total = check_size(domain, start, size.checked_mul(count))?;
            let bytes = domain.read(start, total as usize)?;
            if total != 0 && put(domain, stream, bytes)? {
                count
            } else {
                0
            }
        }
        Fread => {
            let start = domain.argument(0)?;
            let size = domain.argument(1)?;
            let count = domain.argument(2)?;
            let stream = stream_argument(domain, 3)?;
            let total = check_size(domain, start, size.checked_mul(count))?;
            let (bytes, _) = take(domain, stream, total, false)?;
            domain.write(start, &bytes)?;
            (bytes.len() as u64).checked_div(size).unwrap_or(0)
        }
        Getchar | Fgetc => {
            let stream = if matches!(operation, Fgetc) {
                stream_argument(domain, 0)?
            } else {
                Stream::Standard(0)
            };
            return Ok(match next(domain, stream)? {
                Some(byte) => byte,
                None => domain.constant(EOF),
            });
        }
        Fgets | Gets => read_line(domain, matches!(operation, Fgets))?,
        Getline => return get_line(domain),
    };
    Ok(domain.constant(result))
}

fn stream_argument<D: Domain>(domain: &mut D, index: usize) -> Result<Stream, D::Error> {
    let token = domain.argument(index)?;
    stream(domain, token)
}

fn stream<D: Domain>(domain: &mut D, token: u64) -> Result<Stream, D::Error> {
    if token != 0
        && let Some(index) = domain
            .standard_streams()
            .iter()
            .position(|&stream| stream == token)
    {
        return Ok(Stream::Standard(index));
    }
    match domain.files().stream(token) {
        Ok(_) => Ok(Stream::File(token)),
        Err(message) => Err(domain.error(&message)),
    }
}

/// The next byte of the stream, or `None` at its end.
fn next<D: Domain>(domain: &mut D, stream: Stream) -> Result<Option<D::Value>, D::Error> {
    match stream {
        Stream::Standard(0) => domain.input(true),
        Stream::Standard(_) => Err(domain.error("unsupported read from an output stream")),
        Stream::File(token) => {
            domain.tick()?;
            match domain.files().read(token) {
                Ok(byte) => Ok(byte.map(D::loaded)),
                Err(message) => Err(domain.error(&message)),
            }
        }
    }
}

/// Up to `limit` bytes of the stream. A line ends after its newline; the
/// second result tells whether it was found.
fn take<D: Domain>(
    domain: &mut D,
    stream: Stream,
    limit: u64,
    line: bool,
) -> Result<(Vec<D::Value>, bool), D::Error> {
    let mut bytes = Vec::new();
    while (bytes.len() as u64) < limit {
        let Some(byte) = next(domain, stream)? else {
            break;
        };
        let ends = line && domain.equal(&byte, b'\n'.into())?;
        bytes.push(byte);
        if ends {
            return Ok((bytes, true));
        }
    }
    Ok((bytes, false))
}

/// Writes to the stream. Returns whether the stream accepts output.
fn put<D: Domain>(domain: &mut D, stream: Stream, bytes: Vec<D::Value>) -> Result<bool, D::Error> {
    match stream {
        Stream::Standard(0) => Err(domain.error("unsupported write to standard input")),
        Stream::Standard(index) => domain.print(index, bytes).map(|()| true),
        Stream::File(token) => {
            let zero = D::stored(domain.constant(0));
            let bytes: Vec<D::Byte> = bytes.into_iter().map(D::stored).collect();
            domain
                .files()
                .write(token, &bytes, zero)
                .map_err(|message| domain.error(&message))
        }
    }
}

fn text<D: Domain>(domain: &mut D, index: usize) -> Result<Vec<u8>, D::Error> {
    let start = domain.argument(index)?;
    known_text(domain, start)
}

/// A string whose bytes each have only one possible value.
fn known_text<D: Domain>(domain: &mut D, start: u64) -> Result<Vec<u8>, D::Error> {
    let mut text = Vec::new();
    for byte in string(domain, start, None)? {
        text.push(domain.resolve(&byte)? as u8);
    }
    Ok(text)
}

fn path<D: Domain>(domain: &mut D) -> Result<String, D::Error> {
    String::from_utf8(text(domain, 0)?).map_err(|_| domain.error("file path is not UTF-8"))
}

fn descriptor<D: Domain>(domain: &mut D) -> Result<u32, D::Error> {
    let descriptor = domain.parameter(0, 32)?;
    Ok(domain.resolve(&descriptor)? as u32)
}

fn open<D: Domain>(domain: &mut D) -> Result<u64, D::Error> {
    let flags = domain.parameter(1, 32)?;
    let flags = domain.resolve(&flags)? as u32;
    let access = Access::of_flags(domain.image().isa, flags);
    let Some(access) = access.filter(|_| domain.image().format == Format::Elf) else {
        return Err(domain.error(&format!("open: unsupported flags 0x{flags:x}")));
    };
    let path = path(domain)?;
    if matches!(path.as_str(), "/proc/self/status" | "/proc/self/maps") {
        domain.observe(&path);
    }
    let token = domain.allocate(1)?;
    domain
        .files()
        .open_descriptor(token, path, access)
        .map_err(|message| domain.error(&message))
}

fn close<D: Domain>(domain: &mut D) -> Result<u64, D::Error> {
    let descriptor = descriptor(domain)?;
    let Some(token) = domain.files().descriptor(descriptor) else {
        return Err(domain.error(&format!("close: unsupported descriptor {descriptor}")));
    };
    domain
        .files()
        .close_descriptor(token)
        .map_err(|message| domain.error(&message))
}

fn read<D: Domain>(domain: &mut D) -> Result<u64, D::Error> {
    let descriptor = descriptor(domain)?;
    let start = domain.argument(1)?;
    let count = domain.argument(2)?;
    let count = check_size(domain, start, Some(count))?;
    let file = domain.files().descriptor(descriptor);
    let mut bytes = Vec::new();
    match file {
        Some(token) => {
            while (bytes.len() as u64) < count {
                domain.tick()?;
                let byte = domain
                    .files()
                    .read_descriptor(token)
                    .map_err(|message| domain.error(&message))?;
                let Some(byte) = byte else {
                    break;
                };
                bytes.push(D::loaded(byte));
            }
        }
        None if descriptor == 0 || domain.reads_standard_input(descriptor) => {
            (bytes, _) = take(domain, Stream::Standard(0), count, false)?;
        }
        None => return Err(domain.error(&format!("unsupported read fd {descriptor}"))),
    }
    domain.write(start, &bytes)?;
    Ok(bytes.len() as u64)
}

fn write<D: Domain>(domain: &mut D) -> Result<u64, D::Error> {
    let descriptor = descriptor(domain)?;
    let file = domain.files().descriptor(descriptor);
    if file.is_none() && !matches!(descriptor, 1 | 2) {
        return Err(domain.error(&format!("unsupported write fd {descriptor}")));
    }
    let start = domain.argument(1)?;
    let count = domain.argument(2)?;
    let count = check_size(domain, start, Some(count))?;
    let bytes = domain.read(start, count as usize)?;
    if let Some(token) = file {
        let zero = D::stored(domain.constant(0));
        let bytes: Vec<D::Byte> = bytes.into_iter().map(D::stored).collect();
        let written = domain.files().write_descriptor(token, &bytes, zero);
        written.map_err(|message| domain.error(&message))?;
    } else {
        domain.output(descriptor as usize, bytes)?;
    }
    Ok(count)
}

/// Moves in a file or tells the position there.
fn seek<D: Domain>(domain: &mut D, operation: Operation) -> Result<D::Value, D::Error> {
    let token = if matches!(operation, Operation::Lseek) {
        let descriptor = descriptor(domain)?;
        let Some(token) = domain.files().descriptor(descriptor) else {
            return Err(domain.error(&format!("lseek: unsupported descriptor {descriptor}")));
        };
        token
    } else {
        match stream_argument(domain, 0)? {
            Stream::File(token) => token,
            Stream::Standard(_) => {
                return Err(domain.error("unsupported seek on a standard stream"));
            }
        }
    };
    let (offset, whence) = match operation {
        Operation::Fseek | Operation::Lseek => {
            let bits = super::integers::width_bits(domain, super::Width::Long);
            let offset = domain.parameter(1, bits)?;
            let offset = domain.sign_extend(&offset, bits)?;
            let whence = domain.parameter(2, 32)?;
            (
                domain.resolve(&offset)? as i64,
                domain.resolve(&whence)? as u32,
            )
        }
        Operation::Rewind => (0, 0),
        _ => (0, 1),
    };
    let moved = domain.files().seek(token, offset, whence);
    let Some(position) = moved.map_err(|message| domain.error(&message))? else {
        let address = domain.errno_address()?;
        let invalid = domain.constant(22);
        domain.store(address, &invalid, 4)?;
        return Ok(domain.constant(u64::MAX));
    };
    Ok(domain.constant(match operation {
        Operation::Ftell | Operation::Lseek => position,
        _ => 0,
    }))
}

fn open_stream<D: Domain>(domain: &mut D) -> Result<u64, D::Error> {
    let path = path(domain)?;
    let mode = text(domain, 1)?;
    let token = domain.allocate(1)?;
    domain
        .files()
        .open(token, path, &mode)
        .map_err(|message| domain.error(&message))?;
    Ok(token)
}

fn indicator<D: Domain>(domain: &mut D, operation: Operation) -> Result<u64, D::Error> {
    let token = domain.argument(0)?;
    match stream(domain, token)? {
        Stream::Standard(index) if matches!(operation, Operation::Fileno) => Ok(index as u64),
        Stream::Standard(_) => Err(domain.error(&format!(
            "unsupported operation on standard FILE pointer 0x{token:x}"
        ))),
        Stream::File(token) => domain
            .files()
            .indicator(token, operation)
            .map_err(|message| domain.error(&message)),
    }
}

fn set_buffering<D: Domain>(domain: &mut D, operation: Operation) -> Result<u64, D::Error> {
    let token = domain.argument(0)?;
    let stream = stream(domain, token)?;
    let format = domain.image().format;
    let mode = if matches!(operation, Operation::Setbuf) {
        if domain.argument(1)? != 0 {
            return Err(domain.error("setbuf with a caller-owned buffer is unsupported"));
        }
        default_buffering_mode(format)
    } else {
        let mode = domain.parameter(2, 32)?;
        domain.resolve(&mode)? as u32
    };
    let accepted = valid_buffering_mode(mode, format)
        && match stream {
            Stream::Standard(index) => domain.set_buffering(index, mode),
            Stream::File(_) => true,
        };
    Ok(if accepted { 0 } else { EOF })
}

/// The arguments after the format at `index`, which a `va_list` holds for
/// the functions that take one.
fn variable_arguments<D: Domain>(
    domain: &mut D,
    index: usize,
    list: bool,
) -> Result<Arguments, D::Error> {
    if list {
        let list = domain.argument(index + 1)?;
        return Arguments::of_list(domain, list);
    }
    if crate::eval::cxx::follows_apple(domain.image()) {
        return Err(domain.error("variadic I/O hooks require the ELF AArch64 calling convention"));
    }
    Ok(Arguments::from(index + 1))
}

/// Prints to `to` with the format that argument `index` points at.
fn print<D: Domain>(domain: &mut D, to: Text, list: bool, index: usize) -> Result<u64, D::Error> {
    let stream = match to {
        Text::Standard => Some(Stream::Standard(1)),
        Text::Stream => Some(stream_argument(domain, 0)?),
        Text::Buffer | Text::Bounded | Text::Allocated => None,
    };
    let pattern = text(domain, index)?;
    let mut arguments = variable_arguments(domain, index, list)?;
    let text = format(domain, &pattern, &mut arguments)?;
    if let Some(stream) = stream {
        return put_text(domain, stream, text);
    }
    let mut destination = domain.argument(0)?;
    let capacity = match to {
        Text::Bounded => domain.argument(1)?,
        Text::Allocated => {
            let block = domain.request(text.len() as u64 + 1, 0)?;
            if block == 0 {
                return Ok(EOF);
            }
            domain.store_word(destination, block)?;
            destination = block;
            u64::MAX
        }
        _ => u64::MAX,
    };
    store_text(domain, destination, capacity, text)
}

fn put_text<D: Domain>(
    domain: &mut D,
    stream: Stream,
    text: Vec<D::Value>,
) -> Result<u64, D::Error> {
    let length = text.len() as u64;
    Ok(if put(domain, stream, text)? {
        length
    } else {
        EOF
    })
}

/// Writes the text to the stream that `token` stands for. Returns its length.
pub(in crate::eval) fn print_text<D: Domain>(
    domain: &mut D,
    token: u64,
    text: Vec<D::Value>,
) -> Result<u64, D::Error> {
    let stream = stream(domain, token)?;
    put_text(domain, stream, text)
}

/// Writes what fits of the text and a terminator into the buffer. Returns
/// the length of the whole text.
pub(in crate::eval) fn store_text<D: Domain>(
    domain: &mut D,
    destination: u64,
    capacity: u64,
    mut text: Vec<D::Value>,
) -> Result<u64, D::Error> {
    let length = text.len() as u64;
    if capacity != 0 {
        text.truncate((capacity - 1).min(length) as usize);
        text.push(domain.constant(0));
        domain.write(destination, &text)?;
    }
    Ok(length)
}

/// The text that the format and the `va_list` at these addresses give.
pub(in crate::eval) fn formatted<D: Domain>(
    domain: &mut D,
    pattern: u64,
    list: u64,
) -> Result<Vec<D::Value>, D::Error> {
    let mut arguments = Arguments::of_list(domain, list)?;
    let pattern = known_text(domain, pattern)?;
    format(domain, &pattern, &mut arguments)
}

/// Reads the string at `start` as the format and the `va_list` tell.
pub(in crate::eval) fn scanned<D: Domain>(
    domain: &mut D,
    start: u64,
    pattern: u64,
    list: u64,
) -> Result<u64, D::Error> {
    let mut arguments = Arguments::of_list(domain, list)?;
    let pattern = known_text(domain, pattern)?;
    let input = Input {
        text: string(domain, start, None)?,
        standard: false,
        binary: false,
    };
    Ok(scan(domain, &pattern, &input, &mut arguments)?.0)
}

fn scan_call<D: Domain>(
    domain: &mut D,
    from: Text,
    pattern: &[u8],
    mut arguments: Arguments,
    binary: bool,
) -> Result<u64, D::Error> {
    if matches!(from, Text::Buffer) {
        let start = domain.argument(0)?;
        let input = Input {
            text: string(domain, start, None)?,
            standard: false,
            binary,
        };
        return Ok(scan(domain, pattern, &input, &mut arguments)?.0);
    }
    if matches!(from, Text::Stream) && !matches!(stream_argument(domain, 0)?, Stream::Standard(0)) {
        return Err(domain.error("formatted input is modeled for standard input only"));
    }
    let input = Input {
        text: domain.remaining_input(),
        standard: true,
        binary,
    };
    let (result, consumed) = scan(domain, pattern, &input, &mut arguments)?;
    for _ in 0..consumed {
        domain.input(true)?;
    }
    Ok(result)
}

fn read_line<D: Domain>(domain: &mut D, bounded: bool) -> Result<u64, D::Error> {
    let destination = domain.argument(0)?;
    let (stream, limit) = if bounded {
        let size = domain.parameter(1, 32)?;
        let size = domain.resolve(&size)? as i32;
        let stream = stream_argument(domain, 2)?;
        if size <= 0 {
            return Ok(0);
        }
        (stream, size as u64 - 1)
    } else {
        (Stream::Standard(0), domain.largest())
    };
    let (mut bytes, ended) = take(domain, stream, limit, true)?;
    if bytes.is_empty() && limit != 0 {
        return Ok(0);
    }
    if ended && !bounded {
        bytes.pop();
    }
    bytes.push(domain.constant(0));
    domain.write(destination, &bytes)?;
    Ok(destination)
}

fn get_line<D: Domain>(domain: &mut D) -> Result<D::Value, D::Error> {
    let line = domain.argument(0)?;
    let capacity = domain.argument(1)?;
    let stream = stream_argument(domain, 2)?;
    let limit = domain.largest();
    let (mut bytes, _) = take(domain, stream, limit, true)?;
    let failure = domain.constant(u64::MAX);
    if bytes.is_empty() {
        return Ok(failure);
    }
    let length = domain.constant(bytes.len() as u64);
    bytes.push(domain.constant(0));
    let size = bytes.len() as u64;
    let mut destination = domain.word(line)?;
    if destination == 0 || domain.word(capacity)? < size {
        destination = domain.request(size, 0)?;
        if destination == 0 {
            return Ok(failure);
        }
        domain.store_word(line, destination)?;
        domain.store_word(capacity, size)?;
    }
    domain.write(destination, &bytes)?;
    Ok(length)
}
