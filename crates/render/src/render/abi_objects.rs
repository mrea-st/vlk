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
    let mut names = super::names::Names::over(
        [
            &symbols.reserved_names,
            &symbols.shared().functions,
            &symbols.shared().data,
        ],
        ir.params
            .iter()
            .map(|param| param.name.clone())
            .chain(ir.stack_params.iter().map(|param| param.name.clone()))
            .chain(objects.iter().cloned()),
    );
    let mut bindings = Vec::new();
    for (pointer, object) in pointers.iter().zip(objects) {
        let name = super::vacant_name(&format!("{object}_address"), &mut names);
        bindings.push(Binding {
            register: pointer.register,
            name,
            object: object.clone(),
            offset: pointer.offset,
        });
    }
    bindings
}
