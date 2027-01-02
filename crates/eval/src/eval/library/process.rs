use super::Hook;
use crate::eval::domain::Domain;
use std::collections::BTreeMap;
use vlk_base::target::Format;
use vlk_ir::ir::{Cond, semantics};
use vlk_prototypes::prototypes::syscalls;

/// What the system keeps for the program.
#[derive(Clone)]
pub(in crate::eval) struct Process<V> {
    signal_handlers: BTreeMap<u32, V>,
    alarm: V,
    traced: bool,
    /// The running thread and what each ended one returned, by number.
    thread: u64,
    ended: BTreeMap<u64, V>,
    threads: u64,
    /// Where `strtok` goes on.
    pub(super) token: u64,
    /// The places that hold the addresses of the tables of characters.
    pub(super) characters: [u64; 3],
}

const INITIAL_THREAD: u64 = 1;
const ESRCH: u64 = 3;

impl<V> Process<V> {
    pub(in crate::eval) fn new(zero: V) -> Self {
        Self {
            signal_handlers: BTreeMap::new(),
            alarm: zero,
            traced: false,
            thread: INITIAL_THREAD,
            ended: BTreeMap::new(),
            threads: INITIAL_THREAD,
            token: 0,
            characters: [0; 3],
        }
    }

    /// Lets a new thread run. Returns the one that waits for its end.
    pub(in crate::eval) fn start_thread(&mut self) -> u64 {
        self.threads += 1;
        std::mem::replace(&mut self.thread, self.threads)
    }

    pub(in crate::eval) fn end_thread(&mut self, waiting: u64, returned: V) {
        let ended = std::mem::replace(&mut self.thread, waiting);
        self.ended.insert(ended, returned);
    }

    pub(in crate::eval) fn handler(&self, signal: u32) -> Option<&V> {
        self.signal_handlers.get(&signal)
    }
}

/// Begins a thread, which runs to its end before its creator goes on. Returns the thread
/// that waits, the function it runs and the argument.
pub(in crate::eval) fn create_thread<D: Domain>(
    domain: &mut D,
) -> Result<(u64, u64, D::Value), D::Error> {
    let place = domain.argument(0)?;
    let start = domain.argument(2)?;
    let bits = u32::from(vlk_arch::arch::pointer_bits(domain.image().isa));
    let argument = domain.parameter(3, bits)?;
    let waiting = domain.process().start_thread();
    let thread = domain.process().thread;
    domain.store_word(place, thread)?;
    Ok((waiting, start, argument))
}

pub(super) fn call<D: Domain>(domain: &mut D, hook: Hook) -> Result<Option<D::Value>, D::Error> {
    let result = match hook {
        Hook::Synchronize => 0,
        Hook::ThreadSelf => domain.process().thread,
        Hook::ThreadJoin => {
            let thread = domain.argument(0)?;
            let place = domain.argument(1)?;
            match domain.process().ended.remove(&thread) {
                Some(returned) => {
                    if place != 0 {
                        let width = vlk_arch::arch::pointer_bytes(domain.image().isa);
                        domain.store(place, &returned, width)?;
                    }
                    0
                }
                None => ESRCH,
            }
        }
        Hook::Signal => return signal(domain).map(Some),
        Hook::Alarm => {
            let seconds = domain.parameter(0, 32)?;
            return Ok(Some(std::mem::replace(
                &mut domain.process().alarm,
                seconds,
            )));
        }
        Hook::Time => {
            let destination = domain.argument(0)?;
            let time = domain.time()?;
            if destination != 0 {
                domain.store_word(destination, time)?;
            }
            time
        }
        Hook::Process => u64::from(domain.conditions().process_id),
        Hook::ParentProcess => parent(domain),
        Hook::Debugger => {
            domain.observe("debugger presence");
            u64::from(domain.conditions().debugger_present)
        }
        Hook::Ptrace => trace(domain, 0)?,
        Hook::Dumpable => control(domain, 0)?,
        Hook::MemoryProtect => protect(domain, 0)?,
        Hook::SystemCall => {
            let number = domain.argument(0)?;
            match syscalls::of(domain.image().isa, number).map(|call| call.name) {
                Some("ptrace") => trace(domain, 1)?,
                Some("prctl") => control(domain, 1)?,
                Some("mprotect") => protect(domain, 1)?,
                Some("getpid") => u64::from(domain.conditions().process_id),
                Some("getppid") => parent(domain),
                name => return Err(domain.error(&unsupported_system_call(name, number))),
            }
        }
        _ => return Ok(None),
    };
    Ok(Some(domain.constant(result)))
}

pub(in crate::eval) fn unsupported_system_call(name: Option<&str>, number: u64) -> String {
    match name {
        Some(name) => format!("unsupported Linux syscall {number} ({name})"),
        None => format!("unsupported Linux syscall {number}"),
    }
}

/// Accepts a signal that can be caught, and returns the previous handler.
fn signal<D: Domain>(domain: &mut D) -> Result<D::Value, D::Error> {
    if domain.image().format != Format::Elf {
        return Err(domain.error("signal model requires Linux ELF"));
    }
    let signal = domain.parameter(0, 32)?;
    let signal = domain.resolve(&signal)? as u32;
    if !(1..=64).contains(&signal) || matches!(signal, 9 | 19 | 32 | 33) {
        return Err(domain.error(&format!("unsupported signal number {signal}")));
    }
    let bits = u32::from(vlk_arch::arch::pointer_bits(domain.image().isa));
    let handler = domain.parameter(1, bits)?;
    let failure = domain.constant(semantics::mask(bits));
    if domain.decide((Cond::Eq, &handler, &failure), true)? {
        return Err(domain.error("unsupported SIG_ERR handler"));
    }
    let previous = domain.process().signal_handlers.insert(signal, handler);
    Ok(previous.unwrap_or_else(|| domain.constant(0)))
}

fn parent<D: Domain>(domain: &mut D) -> u64 {
    domain.observe("getppid");
    u64::from(domain.conditions().parent_process_id)
}

fn trace<D: Domain>(domain: &mut D, first: usize) -> Result<u64, D::Error> {
    let request = domain.argument(first)?;
    if request != 0 {
        return Err(domain.error(&format!("unsupported ptrace request {request}")));
    }
    domain.observe("ptrace(PTRACE_TRACEME)");
    if domain.process().traced || !domain.conditions().ptrace_traceme_succeeds {
        return Ok(u64::MAX);
    }
    domain.process().traced = true;
    Ok(0)
}

fn control<D: Domain>(domain: &mut D, first: usize) -> Result<u64, D::Error> {
    let operation = domain.parameter(first, 32)?;
    let operation = domain.resolve(&operation)?;
    if operation != 4 {
        if domain.skips_unknown_calls() {
            return Ok(0);
        }
        return Err(domain.error(&format!("unsupported prctl operation {operation}")));
    }
    domain.observe("prctl(PR_SET_DUMPABLE)");
    Ok(if domain.conditions().dumpable {
        0
    } else {
        u64::MAX
    })
}

fn protect<D: Domain>(domain: &mut D, first: usize) -> Result<u64, D::Error> {
    let address = domain.argument(first)?;
    let length = domain.argument(first + 1)?;
    let access = domain.argument(first + 2)?;
    let error = domain.protect(address, length, access)?;
    if error == 0 {
        return Ok(0);
    }
    let address = domain.errno_address()?;
    let error = domain.constant(error.into());
    domain.store(address, &error, 4)?;
    Ok(u64::MAX)
}
