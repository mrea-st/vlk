use std::collections::BTreeSet;

use serde::{Deserialize, Serialize};

use vlk_base::error::{Error, Result};
use vlk_base::target::{Format, Isa};
use vlk_loader::loader::{Image, Section};
use vlk_program::program::Program;

const MAX_STEP_LIMIT: usize = 10_000_000;
const MAX_MEMORY_LIMIT: usize = 256 << 20;
const MAX_TIME_LIMIT_MS: u64 = 60_000;
const PAGE_SIZE: u64 = 4096;

mod elf;
mod pe;

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(default, rename_all = "camelCase", deny_unknown_fields)]
pub struct Options {
    pub stop_address: Option<String>,
    pub step_limit: usize,
    /// Limit for distinct bytes written and mapped bytes saved.
    pub memory_limit: usize,
    /// Maximum elapsed milliseconds; unset by default, as for emulation.
    pub time_limit_ms: Option<u64>,
}

impl Default for Options {
    fn default() -> Self {
        Self {
            stop_address: None,
            step_limit: 1_000_000,
            memory_limit: 64 << 20,
            time_limit_ms: None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct Region {
    pub address: String,
    pub size: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct Report {
    pub entry: String,
    /// Entry address of the recovered image, when unpacking was observed.
    pub new_entry: Option<String>,
    pub steps: usize,
    pub stop_reason: String,
    pub error: Option<String>,
    /// Whether unpacked code was reached.
    pub status: String,
    /// Mapped load regions in the input image.
    pub mapped_regions: Vec<Region>,
    pub written_regions: Vec<Region>,
    pub executed_regions: Vec<Region>,
    /// Whether a written address was reached.
    pub unpacked: bool,
}

pub struct Output {
    pub report: Report,
    /// The recovered image, in the format of the input.
    pub image: Option<Vec<u8>>,
}

/// The regions the loader maps: the load segments of an ELF file, the
/// sections of a PE file.
pub(crate) fn mapped(image: &Image) -> &[Section] {
    if image.load_segments.is_empty() {
        &image.sections
    } else {
        &image.load_segments
    }
}

pub fn run_image(program: &Program, options: &Options) -> Result<Output> {
    let image = program.image();
    let windows = image.format == Format::Pe && matches!(image.isa, Isa::X86_64 | Isa::I386);
    if image.format != Format::Elf && !windows {
        return Err(Error::Emulation(
            "emulation based unpacking requires a Linux ELF image or a Windows PE image for x86"
                .to_owned(),
        ));
    }
    if !windows {
        elf::machine(image.isa)?;
    }
    let regions = mapped(image);
    if regions.is_empty() {
        return Err(Error::Emulation(
            "image has no mapped load regions".to_owned(),
        ));
    }
    let (entry, heap_start, heap_end) = check_request(image, regions, options)?;
    let emulation_options = crate::emulation::Options {
        step_limit: options.step_limit,
        time_limit_ms: options.time_limit_ms,
        skip_calls: true,
        ..Default::default()
    };
    let run = crate::eval::emulation::runner::run_for_unpack(
        program,
        entry,
        &emulation_options,
        options,
    )?;
    let unpacked = matches!(
        run.reason.as_str(),
        "requested address" | "written code reached"
    );
    let stop_address = vlk_base::addr::parse(&run.address);
    // A program mapped into allocated memory is recovered alone.
    let program = match run.mapped_program.filter(|_| windows && unpacked) {
        Some(base) => Some((base, pe::mapped(&run.memory, base, options.memory_limit)?)),
        None => None,
    };
    let program_regions: Vec<Section> = program
        .iter()
        .map(|(base, file)| Section {
            name: "unpacked".to_owned(),
            vaddr: *base,
            size: file.len() as u64,
            file_offset: None,
            file_size: 0,
            executable: true,
            loaded: true,
            read_only: false,
        })
        .collect();
    let regions = if program.is_some() {
        &program_regions[..]
    } else {
        regions
    };
    if unpacked
        && stop_address.is_none_or(|address| {
            !in_regions(address, regions) && !(address >= heap_start && address < heap_end)
        })
    {
        return Err(Error::Emulation(format!(
            "reached code outside the image and bounded heap at {}",
            run.address
        )));
    }
    let extra_segments = if program.is_some() {
        Vec::new()
    } else {
        heap_segments(
            &run.written_regions,
            heap_start,
            heap_end,
            stop_address.filter(|_| unpacked),
        )
    };
    let mut mapped = regions
        .iter()
        .filter(|section| section.loaded && section.size != 0)
        .map(|section| (section.vaddr, section.size))
        .collect::<Vec<_>>();
    mapped.extend(
        extra_segments
            .iter()
            .map(|section| (section.vaddr, section.size)),
    );
    let mapped_regions = to_regions(merge_ranges(mapped));
    let mut written = Vec::new();
    for (address, size) in &run.written_regions {
        let Some(end) = address.checked_add(*size) else {
            continue;
        };
        for section in regions {
            if let Some(range) = intersect(*address, end, section.vaddr, section.size) {
                written.push(range);
            }
        }
        if let Some(range) = intersect(*address, end, heap_start, heap_end - heap_start) {
            written.push(range);
        }
    }
    let written_regions = to_regions(merge_ranges(written));
    let mut executed = regions
        .iter()
        .filter(|section| {
            run.executed_addresses
                .iter()
                .any(|address| contains(section.vaddr, section.size, *address))
                || stop_address.is_some_and(|address| {
                    unpacked && contains(section.vaddr, section.size, address)
                })
        })
        .map(|section| (section.vaddr, section.size))
        .collect::<Vec<_>>();
    executed.extend(extra_segments.iter().filter_map(|section| {
        let reached = run
            .executed_addresses
            .iter()
            .any(|address| contains(section.vaddr, section.size, *address))
            || stop_address
                .is_some_and(|address| unpacked && contains(section.vaddr, section.size, address));
        reached.then_some((section.vaddr, section.size))
    }));
    let executed_regions = to_regions(merge_ranges(executed));
    let new_entry = unpacked.then(|| run.address.clone());
    let report = Report {
        entry: vlk_base::addr::format(entry),
        new_entry,
        steps: run.steps,
        stop_reason: run.reason.clone(),
        error: run.error.clone(),
        status: if unpacked {
            "unpacked".to_owned()
        } else {
            "no unpacking observed".to_owned()
        },
        mapped_regions,
        written_regions,
        executed_regions,
        unpacked,
    };
    let recovered = if unpacked {
        let rebuilt = rebuilt_image(
            image,
            &run,
            program.as_ref().map(|(_, file)| file.as_slice()),
            windows,
            &extra_segments,
            options,
        );
        let rebuilt = rebuilt?;
        Some(rebuilt)
    } else {
        None
    };
    Ok(Output {
        report,
        image: recovered,
    })
}

/// Checks the limits in `options` and that the entry point and the requested
/// stop address are in mapped memory. Returns the entry point and the bounds
/// of the heap.
fn check_request(image: &Image, regions: &[Section], options: &Options) -> Result<(u64, u64, u64)> {
    if options.step_limit > MAX_STEP_LIMIT {
        return Err(Error::Emulation(format!(
            "stepLimit exceeds {MAX_STEP_LIMIT}"
        )));
    }
    if options.memory_limit > MAX_MEMORY_LIMIT {
        return Err(Error::Emulation(format!(
            "memoryLimit exceeds {MAX_MEMORY_LIMIT} bytes"
        )));
    }
    if options
        .time_limit_ms
        .is_some_and(|limit| limit > MAX_TIME_LIMIT_MS)
    {
        return Err(Error::Emulation(format!(
            "timeLimitMs exceeds {MAX_TIME_LIMIT_MS}"
        )));
    }
    let mapped_size = regions
        .iter()
        .filter(|section| section.loaded && section.size != 0)
        .try_fold(0usize, |total, section| {
            usize::try_from(section.size)
                .ok()
                .and_then(|size| total.checked_add(size))
        });
    let Some(mapped_size) = mapped_size else {
        return Err(Error::Emulation("mapped image size overflows".to_owned()));
    };
    if mapped_size > options.memory_limit || mapped_size > MAX_MEMORY_LIMIT {
        return Err(Error::Emulation(format!(
            "mapped image exceeds the {}-byte unpacking memory limit",
            options.memory_limit
        )));
    }
    let Some(entry) = image.entry else {
        return Err(Error::Emulation("image has no entry point".to_owned()));
    };
    let (heap_start, heap_end) = match crate::emulation::Memory::heap_range_for_unpack(image) {
        Ok(range) => range,
        Err(error) => return Err(Error::Emulation(error)),
    };
    if !image
        .section_at(entry)
        .is_some_and(|section| section.executable)
    {
        return Err(Error::Emulation(
            "entry point is not in an executable region".to_owned(),
        ));
    }
    if let Some(stop) = &options.stop_address {
        let Some(address) = vlk_base::addr::parse(stop) else {
            return Err(Error::Emulation(format!("invalid stop address: {stop}")));
        };
        if !image
            .section_at(address)
            .is_some_and(|section| section.loaded)
            && !(address >= heap_start && address < heap_end)
        {
            return Err(Error::Emulation(format!(
                "stop address {stop} is outside mapped image regions"
            )));
        }
    }

    Ok((entry, heap_start, heap_end))
}

/// Writes the unpacked program as a file of the input's format: the program
/// mapped into allocated memory when there is one, otherwise the input with
/// the memory that the run changed.
fn rebuilt_image(
    image: &Image,
    run: &crate::emulation::Report,
    program: Option<&[u8]>,
    windows: bool,
    extra_segments: &[Section],
    options: &Options,
) -> Result<Vec<u8>> {
    let Some(entry) = vlk_base::addr::parse(&run.address) else {
        return Err(Error::Emulation(format!(
            "invalid emulation stop address: {}",
            run.address
        )));
    };
    if let Some(file) = program {
        pe::rebuild(
            file,
            &[],
            entry,
            &[],
            &run.windows_exports,
            options.memory_limit,
        )
    } else if windows {
        pe::rebuild(
            image.input(),
            &run.memory,
            entry,
            extra_segments,
            &run.windows_exports,
            options.memory_limit,
        )
    } else {
        elf::rebuild(
            image,
            &run.memory,
            entry,
            extra_segments,
            options.memory_limit,
        )
    }
}

/// Copies the changed bytes over the file ranges that hold them; `placed`
/// lists the address, size and file offset of each.
fn apply_changes(
    output: &mut [u8],
    placed: &[(u64, u64, usize)],
    changes: &[crate::emulation::MemoryChange],
) {
    for change in changes {
        let end = change.address + change.bytes.len() as u64;
        for &(start, size, offset) in placed {
            let Some((from, size)) = intersect(change.address, end, start, size) else {
                continue;
            };
            let source = (from - change.address) as usize;
            let target = offset + (from - start) as usize;
            output[target..target + size as usize]
                .copy_from_slice(&change.bytes[source..source + size as usize]);
        }
    }
}

fn contains(start: u64, size: u64, address: u64) -> bool {
    address >= start && address.saturating_sub(start) < size
}

fn in_regions(address: u64, regions: &[Section]) -> bool {
    regions
        .iter()
        .any(|region| region.loaded && contains(region.vaddr, region.size, address))
}

fn intersect(start: u64, end: u64, region_start: u64, region_size: u64) -> Option<(u64, u64)> {
    let region_end = region_start.checked_add(region_size)?;
    let overlap_start = start.max(region_start);
    let overlap_end = end.min(region_end);
    (overlap_start < overlap_end).then(|| (overlap_start, overlap_end - overlap_start))
}

fn heap_segments(
    written_regions: &[(u64, u64)],
    heap_start: u64,
    heap_end: u64,
    entry: Option<u64>,
) -> Vec<Section> {
    let mut pages = BTreeSet::new();
    for (address, size) in written_regions {
        let Some(end) = address.checked_add(*size) else {
            continue;
        };
        let Some((start, size)) = intersect(*address, end, heap_start, heap_end - heap_start)
        else {
            continue;
        };
        let Some(end) = start.checked_add(size) else {
            continue;
        };
        let mut page = start & !(PAGE_SIZE - 1);
        while page < end {
            pages.insert(page);
            let Some(next) = page.checked_add(PAGE_SIZE) else {
                break;
            };
            page = next;
        }
    }
    if let Some(entry) = entry
        && entry >= heap_start
        && entry < heap_end
    {
        pages.insert(entry & !(PAGE_SIZE - 1));
    }

    let mut regions: Vec<(u64, u64)> = Vec::new();
    for page in pages {
        if let Some((start, size)) = regions.last_mut()
            && start.saturating_add(*size) == page
        {
            *size = size.saturating_add(PAGE_SIZE);
        } else {
            regions.push((page, PAGE_SIZE));
        }
    }
    regions
        .into_iter()
        .map(|(vaddr, size)| Section {
            name: "unpacked".to_owned(),
            vaddr,
            size,
            file_offset: None,
            file_size: 0,
            executable: true,
            loaded: true,
            read_only: false,
        })
        .collect()
}

fn merge_ranges(mut ranges: Vec<(u64, u64)>) -> Vec<(u64, u64)> {
    ranges.retain(|(_, size)| *size != 0);
    ranges.sort_by_key(|(start, _)| *start);
    let mut merged: Vec<(u64, u64)> = Vec::with_capacity(ranges.len());
    for (start, size) in ranges {
        let Some(end) = start.checked_add(size) else {
            continue;
        };
        if let Some((last_start, last_size)) = merged.last_mut()
            && start <= last_start.saturating_add(*last_size)
        {
            *last_size = (*last_start + *last_size).max(end) - *last_start;
        } else {
            merged.push((start, size));
        }
    }
    merged
}

fn to_regions(ranges: Vec<(u64, u64)>) -> Vec<Region> {
    ranges
        .into_iter()
        .map(|(address, size)| Region {
            address: vlk_base::addr::format(address),
            size,
        })
        .collect()
}
