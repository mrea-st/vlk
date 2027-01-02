use vlk_arch::arch::RegisterIndex;
use vlk_loader::loader::Image;
use vlk_types::types::{CType, Convention, Extension};

/// How a call returns a value of an integer, pointer or floating type.
pub(super) struct Place {
    pub bits: u32,
    pub extension: Option<Extension>,
    /// The register of the low word, and that of the high word of a value
    /// wider than a register.
    pub registers: &'static [RegisterIndex],
}

impl Place {
    /// The value the registers hold together for the result `value`.
    pub fn held(&self, value: u64) -> u64 {
        let value = value & vlk_ir::ir::semantics::mask(self.bits);
        self.extension
            .map_or(value, |extension| extension.apply(value))
    }
}

/// How the library function `name` returns its value, or `None` when it
/// returns none. A function without a known declaration fills a register.
pub(super) fn place(name: &str, image: &Image, convention: Convention) -> Option<Place> {
    let pointer = u32::from(vlk_arch::arch::pointer_bits(image.isa));
    let prototype = vlk_prototypes::prototypes::for_image(name, image);
    let ty = prototype.map(|prototype| &prototype.ret);
    if ty == Some(&CType::Void) {
        return None;
    }
    if let Some(precision) = ty.and_then(CType::precision) {
        let registers = convention.float_results();
        return Some(Place {
            bits: precision.bits().into(),
            extension: None,
            registers: &registers[..registers.len().min(1)],
        });
    }
    let bits = match ty {
        Some(ty) => match ty.integer() {
            Some((64, _)) if !always_wide(ty) => {
                let model = vlk_arch::arch::DataModel::of(image.isa, image.format);
                if is_long(ty) {
                    u32::from(model.long) * 8
                } else {
                    pointer
                }
            }
            Some((bits, _)) => bits,
            None => pointer,
        },
        None => pointer,
    };
    let registers = convention.integer_results();
    Some(Place {
        bits,
        extension: ty.and_then(|ty| convention.result_extension(ty)),
        registers: &registers[..(bits.div_ceil(pointer) as usize).min(registers.len())],
    })
}

fn words(ty: &CType) -> impl Iterator<Item = &str> {
    match ty {
        CType::Named(name) => name.as_str(),
        _ => "",
    }
    .split_whitespace()
}

/// Whether a 64-bit integer type has 64 bits in every data model.
fn always_wide(ty: &CType) -> bool {
    matches!(ty, CType::Int { .. })
        || words(ty).filter(|word| *word == "long").count() == 2
        || words(ty).any(|word| word.ends_with("int64_t") || word.ends_with("intmax_t"))
}

fn is_long(ty: &CType) -> bool {
    words(ty).any(|word| word == "long")
}
