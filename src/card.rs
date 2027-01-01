use serde::Serialize;

use crate::analysis::{Analysis, refs};
use crate::error::LiftError;
use crate::ir::StmtKind;
use crate::loader::{Function, Image, NameSource};
use crate::project::{Offset, Place};
use crate::types::{CType, Structure};
use crate::{addr, disasm};

const PREVIEW_MAX_BYTES: u64 = 256;
const BASE_TOKENS: usize = 96;
const TOKENS_PER_LINE: usize = 6;
pub const DEFAULT_BUDGET: usize = 240;

#[derive(Debug, Clone, Copy, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum HardReason {
    BoundaryUnknown,
    NameUnknown,
}

/// A memory access type in a recovered structure.
#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct StructureField {
    /// Byte offset from the structure pointer, written in hexadecimal.
    pub offset: String,
    /// The name of the member it is in.
    pub name: String,
    pub r#type: String,
    /// Width of the access in bytes.
    pub size: u64,
}

/// An inferred layout; its access types need not be the original source types.
#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct StructureLayout {
    pub name: String,
    /// What a project file knows it by, where it has a place for that.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub place: Option<Place>,
    /// Where the array of these elements is in the structure at that place.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub element: Option<Offset>,
    /// Known array stride in bytes, or null when no stride was established.
    pub element_size: Option<u64>,
    /// End of the last observed field, excluding unobserved trailing bytes.
    pub minimum_size: u64,
    /// Observed access views; overlapping entries do not prove a source union.
    pub fields: Vec<StructureField>,
}

impl StructureLayout {
    /// The layout of `layout`, whose array members' elements may be among `known`. A
    /// flexible array member's size is one element.
    pub fn of(layout: &Structure, known: &[Structure], pointer: u8) -> Self {
        let mut minimum_size = 0;
        let mut fields = Vec::new();
        let cells = crate::types::unions::cells(&layout.fields, pointer);
        for (offset, ty) in &layout.fields {
            let size = match ty {
                CType::Array(element) => {
                    let stride = crate::render::element_size(element, known, pointer).unwrap_or(0);
                    crate::analysis::extent(layout, *offset, stride)
                        .map_or(stride, |count| count * stride)
                }
                ty => ty.size(pointer).map_or(0, u64::from),
            };
            minimum_size = minimum_size.max(offset.saturating_add(size));
            let mut cells = cells.iter();
            let cell = cells.find(|(start, bytes, _)| (*start..start + bytes).contains(offset));
            let member = cell.map_or(*offset, |(start, ..)| *start);
            fields.push(StructureField {
                offset: addr::format(*offset),
                name: layout.member(member).into_owned(),
                r#type: ty.to_string(),
                size,
            });
        }
        Self {
            name: layout.name.clone(),
            place: None,
            element: None,
            element_size: layout.size,
            minimum_size,
            fields,
        }
    }
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct Card {
    pub addr: String,
    pub name: Option<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub aliases: Vec<String>,
    pub name_sources: Vec<NameSource>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub library: Option<crate::loader::library::Evidence>,
    pub size: Option<u64>,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub size_estimated: bool,
    pub section: Option<String>,
    pub hard_reasons: Vec<HardReason>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub lift_error: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub blocks: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub unsupported: Option<usize>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub strings: Vec<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub name_hints: Vec<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub accesses: Vec<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub structures: Vec<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub structure_layouts: Vec<StructureLayout>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub identified: Option<String>,
    pub simplification: crate::passes::deobfuscation::Simplification,
    pub disasm_preview: Vec<String>,
    pub approx_tokens: usize,
}

/// A card sized to roughly `budget` tokens; a larger budget adds disassembly lines.
pub fn build(
    image: &Image,
    function: &Function,
    analysis: Result<&Analysis, &LiftError>,
    identified: Option<String>,
    budget: usize,
) -> Card {
    let lines = budget.saturating_sub(BASE_TOKENS) / TOKENS_PER_LINE;
    let preview_len = crate::analysis::size_of(image, function).min(PREVIEW_MAX_BYTES);
    let disasm_preview = disasm::preview(image, function.addr, preview_len, lines);

    let mut hard_reasons = Vec::new();
    if function.size.is_none() {
        hard_reasons.push(HardReason::BoundaryUnknown);
    }
    if function.name.is_none() && function.sources.contains(&NameSource::Entry) {
        hard_reasons.push(HardReason::NameUnknown);
    }

    let (analysis, lift_error) = match analysis {
        Ok(analysis) => (Some(analysis), None),
        Err(error) => (None, Some(error.to_string())),
    };
    let strings = analysis.map(|a| a.strings()).unwrap_or_default();
    Card {
        addr: addr::format(function.addr),
        name: function.name.clone(),
        aliases: function.aliases.clone(),
        name_sources: function.sources.clone(),
        library: function.library.as_deref().cloned(),
        size: function.size,
        size_estimated: function.size_estimated,
        section: image.section_at(function.addr).map(|s| s.name.clone()),
        hard_reasons,
        lift_error,
        blocks: analysis.map(|a| a.ir.code.blocks.len()),
        unsupported: analysis.map(|a| {
            a.ir.code
                .blocks
                .iter()
                .flat_map(|block| &block.stmts)
                .filter(|stmt| matches!(&stmt.kind, StmtKind::Unsupported { .. }))
                .count()
        }),
        name_hints: refs::name_hints(&strings),
        strings,
        accesses: analysis.map(|a| a.ir.access_lines()).unwrap_or_default(),
        structures: analysis
            .map(|a| {
                a.ir.types
                    .structures
                    .iter()
                    .map(|layout| {
                        crate::render::structure_definition(
                            layout,
                            &a.ir.types.structures,
                            crate::arch::pointer_bytes(a.ir.isa),
                        )
                        .trim_end()
                        .to_owned()
                    })
                    .collect()
            })
            .unwrap_or_default(),
        simplification: analysis.map(|a| a.simplification).unwrap_or_default(),
        structure_layouts: analysis
            .map(|a| {
                let known = &a.ir.types.structures;
                let pointer = crate::arch::pointer_bytes(a.ir.isa);
                known
                    .iter()
                    .map(|layout| StructureLayout::of(layout, known, pointer))
                    .collect()
            })
            .unwrap_or_default(),
        identified,
        approx_tokens: disasm_preview.len() * TOKENS_PER_LINE + BASE_TOKENS,
        disasm_preview,
    }
}
