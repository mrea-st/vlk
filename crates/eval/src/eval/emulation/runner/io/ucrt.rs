use vlk_base::target::Isa;
use vlk_types::types::{CallKind, Convention};

use super::{Runner, Stop, error};
use crate::eval::library::streams::{formatted, print_text, scanned, store_text};

impl Runner<'_> {
    pub(in crate::eval::emulation::runner) fn windows_ucrt_io(
        &mut self,
        name: &str,
        values: &[u64],
    ) -> Result<u64, Stop> {
        let options = values[0];
        let values = &values[1..];
        let output = name == "__stdio_common_vsprintf";
        let scan = name == "__stdio_common_vsscanf";
        if options & !if output { 3 } else { 0 } != 0 || options == 3 {
            return Err(error(format!("{name}: unsupported options 0x{options:x}")));
        }
        let format_index = if output || scan { 2 } else { 1 };
        let (format, list) = (values[format_index], values[format_index + 2]);
        if values[format_index + 1] != 0 {
            return Err(error(format!("{name}: explicit locales are unsupported")));
        }
        let convention = if self.program.image().isa == Isa::I386 {
            Convention::Cdecl
        } else {
            Convention::Win64
        };
        let unlimited = if self.program.image().isa == Isa::I386 {
            u64::from(u32::MAX)
        } else {
            u64::MAX
        };
        let mut domain = self.domain(convention, CallKind::Invoke);
        if scan {
            if values[1] != unlimited {
                return Err(error(format!("{name}: bounded input is unsupported")));
            }
            return scanned(&mut domain, values[0], format, list);
        }
        let text = formatted(&mut domain, format, list)?;
        if !output {
            return print_text(&mut domain, values[0], text);
        }
        let capacity = values[1];
        if capacity == 0 && options & 2 != 0 {
            return Ok(text.len() as u64);
        }
        if capacity == 0 || values[0] == 0 {
            return Err(error(format!("{name}: invalid output buffer")));
        }
        if text.len() as u64 >= capacity && options & 2 == 0 {
            return Err(error(format!(
                "{name}: truncation without standard snprintf options is unsupported"
            )));
        }
        store_text(&mut domain, values[0], capacity, text)
    }
}
