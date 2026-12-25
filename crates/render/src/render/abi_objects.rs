use vlk_arch::arch::RegisterIndex;

/// The variable that holds an object's address, with its name and the
/// object's.
#[derive(Clone)]
pub(super) struct Binding {
    pub register: RegisterIndex,
    pub name: String,
    pub object: String,
    pub offset: u64,
}

/// Names each variable that holds the address of an object after the
/// object, so that it collides with no parameter, object or symbol.
pub(super) fn bindings(
    pointers: &[vlk_analysis::passes::abi_plan::Pointer],
    objects: &[String],
    names: &mut super::names::Names<'_>,
) -> Vec<Binding> {
    let mut bindings = Vec::new();
    for (pointer, object) in pointers.iter().zip(objects) {
        let name = super::vacant_name(&format!("{object}_address"), names);
        bindings.push(Binding {
            register: pointer.register,
            name,
            object: object.clone(),
            offset: pointer.offset,
        });
    }
    bindings
}
