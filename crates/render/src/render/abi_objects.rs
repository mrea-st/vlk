use std::collections::BTreeSet;

pub(super) use vlk_analysis::passes::abi_objects::Source;
use vlk_ir::ir::FunctionIr;
use vlk_types::types::{CType, Param};

/// A value passed in memory, with the name of the C object it is.
pub struct Object {
    pub name: String,
    /// Where in the named C object this memory starts: a value split
    /// between registers and the stack has only its tail here.
    pub offset: u64,
    pub size: u64,
    pub source: Source,
    pub output: bool,
    pub defined_bits: Vec<(u64, u64)>,
}

/// The variable that holds an object's address, with its name and the
/// object's.
#[derive(Clone)]
pub(super) struct Binding {
    pub register: u16,
    pub name: String,
    pub object: String,
    pub offset: u64,
}

/// Binds each object to a variable that holds its address, and takes the
/// variables as the parameters in place of the registers that carried the
/// objects' addresses.
pub(super) fn prepare(ir: &mut FunctionIr, objects: &[Object]) -> Option<Vec<Binding>> {
    let mut names: BTreeSet<String> = ir.params.iter().map(|param| param.name.clone()).collect();
    names.extend(ir.stack_params.iter().map(|param| param.name.clone()));
    names.extend(objects.iter().map(|object| object.name.clone()));
    let memory: Vec<_> = objects
        .iter()
        .map(|object| vlk_analysis::passes::abi_objects::Object {
            offset: object.offset,
            size: object.size,
            source: object.source,
            output: object.output,
            defined_bits: object.defined_bits.clone(),
        })
        .collect();
    let bindings = vlk_analysis::passes::abi_objects::prepare(ir, &memory)?;
    let bindings: Vec<Binding> = bindings
        .into_iter()
        .zip(objects)
        .map(|(binding, object)| {
            let base = format!("{}_address", object.name);
            let mut name = base.clone();
            let mut suffix = 1;
            while names.contains(&name) {
                name = format!("{base}_{suffix}");
                suffix += 1;
            }
            names.insert(name.clone());
            Binding {
                register: binding.register,
                name,
                object: object.name.clone(),
                offset: binding.offset,
            }
        })
        .collect();
    if bindings.is_empty() {
        return Some(bindings);
    }
    ir.params.retain(|param| {
        !objects
            .iter()
            .any(|object| matches!(object.source, Source::Register(index) if index == param.index))
    });
    ir.params.extend(bindings.iter().map(|binding| Param {
        index: binding.register,
        name: binding.name.clone(),
        ty: CType::pointer_to(CType::int(1, false)),
    }));
    Some(bindings)
}
