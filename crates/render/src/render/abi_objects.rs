use std::collections::BTreeSet;

use vlk_ir::ir::FunctionIr;

/// The variable that holds an object's address, with its name and the
/// object's.
#[derive(Clone)]
pub(super) struct Binding {
    pub register: u16,
    pub name: String,
    pub object: String,
    pub offset: u64,
}

/// Names each variable that holds the address of an object after the
/// object, so that it collides with no parameter, object or symbol.
pub(super) fn bindings(
    ir: &FunctionIr,
    pointers: &[vlk_analysis::passes::abi_plan::Pointer],
    objects: &[String],
    symbols: &super::Symbols,
) -> Vec<Binding> {
    let mut names: BTreeSet<String> = ir.params.iter().map(|param| param.name.clone()).collect();
    names.extend(ir.stack_params.iter().map(|param| param.name.clone()));
    names.extend(objects.iter().cloned());
    let symbol = |name: &String| {
        symbols.reserved_names.contains(name)
            || symbols
                .functions
                .values()
                .chain(symbols.data.values())
                .any(|symbol| vlk_types::types::sanitize(symbol) == *name)
    };
    let mut bindings = Vec::new();
    for (pointer, object) in pointers.iter().zip(objects) {
        let base = format!("{object}_address");
        let mut name = base.clone();
        let mut suffix = 1;
        while names.contains(&name) || symbol(&name) {
            name = format!("{base}_{suffix}");
            suffix += 1;
        }
        names.insert(name.clone());
        bindings.push(Binding {
            register: pointer.register,
            name,
            object: object.clone(),
            offset: pointer.offset,
        });
    }
    bindings
}
