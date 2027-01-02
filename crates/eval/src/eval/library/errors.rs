//! The messages of the error numbers of Linux.

use super::{Hook, strings};
use crate::eval::domain::Domain;
use vlk_base::target::{Format, Isa};

pub(super) fn call<D: Domain>(domain: &mut D, hook: Hook) -> Result<Option<D::Value>, D::Error> {
    let result = match hook {
        Hook::ErrorText => {
            let number = domain.parameter(0, 32)?;
            let number = domain.resolve(&number)? as u32;
            let mut text = message(domain, number)?;
            text.push(0);
            let place = domain.allocate(text.len() as u64)?;
            let text: Vec<D::Value> = text.iter().map(|&b| domain.constant(b.into())).collect();
            domain.write(place, &text)?;
            place
        }
        Hook::PrintError => {
            let prefix = domain.argument(0)?;
            let errno = domain.errno_address()?;
            let number = domain.load(errno, 4)?;
            let number = domain.resolve(&number)? as u32;
            let mut text = if prefix == 0 {
                Vec::new()
            } else {
                strings::string(domain, prefix, None)?
            };
            let separator: &[u8] = if text.is_empty() { b"" } else { b": " };
            let rest = [separator, &message(domain, number)?, b"\n"].concat();
            text.extend(rest.into_iter().map(|b| domain.constant(b.into())));
            domain.print(2, text)?;
            0
        }
        _ => return Ok(None),
    };
    Ok(Some(domain.constant(result)))
}

fn message<D: Domain>(domain: &D, number: u32) -> Result<Vec<u8>, D::Error> {
    let image = domain.image();
    // These numbers are of other errors there.
    let other = matches!(image.isa, Isa::Mips32 | Isa::Mips64) && (35..1134).contains(&number);
    if image.format != Format::Elf || other {
        return Err(domain.error("the messages of errors require Linux ELF"));
    }
    Ok(match MESSAGES.get(number as usize) {
        Some(text) if !text.is_empty() => text.as_bytes().to_vec(),
        _ => format!("Unknown error {}", number as i32).into_bytes(),
    })
}

const MESSAGES: [&str; 134] = [
    "Success",
    "Operation not permitted",
    "No such file or directory",
    "No such process",
    "Interrupted system call",
    "Input/output error",
    "No such device or address",
    "Argument list too long",
    "Exec format error",
    "Bad file descriptor",
    "No child processes",
    "Resource temporarily unavailable",
    "Cannot allocate memory",
    "Permission denied",
    "Bad address",
    "Block device required",
    "Device or resource busy",
    "File exists",
    "Invalid cross-device link",
    "No such device",
    "Not a directory",
    "Is a directory",
    "Invalid argument",
    "Too many open files in system",
    "Too many open files",
    "Inappropriate ioctl for device",
    "Text file busy",
    "File too large",
    "No space left on device",
    "Illegal seek",
    "Read-only file system",
    "Too many links",
    "Broken pipe",
    "Numerical argument out of domain",
    "Numerical result out of range",
    "Resource deadlock avoided",
    "File name too long",
    "No locks available",
    "Function not implemented",
    "Directory not empty",
    "Too many levels of symbolic links",
    "",
    "No message of desired type",
    "Identifier removed",
    "Channel number out of range",
    "Level 2 not synchronized",
    "Level 3 halted",
    "Level 3 reset",
    "Link number out of range",
    "Protocol driver not attached",
    "No CSI structure available",
    "Level 2 halted",
    "Invalid exchange",
    "Invalid request descriptor",
    "Exchange full",
    "No anode",
    "Invalid request code",
    "Invalid slot",
    "",
    "Bad font file format",
    "Device not a stream",
    "No data available",
    "Timer expired",
    "Out of streams resources",
    "Machine is not on the network",
    "Package not installed",
    "Object is remote",
    "Link has been severed",
    "Advertise error",
    "Srmount error",
    "Communication error on send",
    "Protocol error",
    "Multihop attempted",
    "RFS specific error",
    "Bad message",
    "Value too large for defined data type",
    "Name not unique on network",
    "File descriptor in bad state",
    "Remote address changed",
    "Can not access a needed shared library",
    "Accessing a corrupted shared library",
    ".lib section in a.out corrupted",
    "Attempting to link in too many shared libraries",
    "Cannot exec a shared library directly",
    "Invalid or incomplete multibyte or wide character",
    "Interrupted system call should be restarted",
    "Streams pipe error",
    "Too many users",
    "Socket operation on non-socket",
    "Destination address required",
    "Message too long",
    "Protocol wrong type for socket",
    "Protocol not available",
    "Protocol not supported",
    "Socket type not supported",
    "Operation not supported",
    "Protocol family not supported",
    "Address family not supported by protocol",
    "Address already in use",
    "Cannot assign requested address",
    "Network is down",
    "Network is unreachable",
    "Network dropped connection on reset",
    "Software caused connection abort",
    "Connection reset by peer",
    "No buffer space available",
    "Transport endpoint is already connected",
    "Transport endpoint is not connected",
    "Cannot send after transport endpoint shutdown",
    "Too many references: cannot splice",
    "Connection timed out",
    "Connection refused",
    "Host is down",
    "No route to host",
    "Operation already in progress",
    "Operation now in progress",
    "Stale file handle",
    "Structure needs cleaning",
    "Not a XENIX named type file",
    "No XENIX semaphores available",
    "Is a named type file",
    "Remote I/O error",
    "Disk quota exceeded",
    "No medium found",
    "Wrong medium type",
    "Operation canceled",
    "Required key not available",
    "Key has expired",
    "Key has been revoked",
    "Key was rejected by service",
    "Owner died",
    "State not recoverable",
    "Operation not possible due to RF-kill",
    "Memory page has hardware error",
];
