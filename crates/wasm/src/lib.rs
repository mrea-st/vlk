//! The decompiler for a WebAssembly host: the bytes of a file in, its functions and their C
//! out.
//!
//! A panic throws a `WebAssembly.RuntimeError` with its message. The module cannot be used
//! after it, nor after the stack or the memory ran out, and is to be instantiated again.

use vlk::service::Step;
use wasm_bindgen::prelude::wasm_bindgen;
use wasm_bindgen::{JsError, throw_val};

#[wasm_bindgen]
extern "C" {
    #[wasm_bindgen(js_namespace = WebAssembly)]
    type RuntimeError;
    #[wasm_bindgen(constructor, js_namespace = WebAssembly)]
    fn new(message: &str) -> RuntimeError;
}

#[wasm_bindgen(start)]
fn start() {
    std::panic::set_hook(Box::new(|panic| {
        throw_val(RuntimeError::new(&panic.to_string()).into());
    }));
}

#[wasm_bindgen]
pub struct Binary(vlk::service::Binary);

#[wasm_bindgen(getter_with_clone)]
pub struct Function {
    #[wasm_bindgen(readonly)]
    pub address: u64,
    #[wasm_bindgen(readonly)]
    pub name: Option<String>,
    /// Whether the file holds its code, which an imported function has elsewhere.
    #[wasm_bindgen(readonly, js_name = hasCode)]
    pub has_code: bool,
}

#[wasm_bindgen(getter_with_clone)]
pub struct Line {
    #[wasm_bindgen(readonly)]
    pub address: u64,
    #[wasm_bindgen(readonly)]
    pub instruction: String,
    #[wasm_bindgen(readonly)]
    pub comment: Option<String>,
}

/// Work that one instance does without another.
#[wasm_bindgen(getter_with_clone)]
pub struct Part {
    /// What `findPart` takes.
    #[wasm_bindgen(readonly)]
    pub work: Vec<u8>,
    /// The parts of the step, by their places, that have to be done before.
    #[wasm_bindgen(readonly)]
    pub after: Vec<u32>,
}

#[wasm_bindgen]
impl Binary {
    /// Opens the file with the contents `bytes`. `name` stands for it in messages, and
    /// `options` is the JSON of those `vlk.open` takes in a script.
    #[wasm_bindgen(constructor)]
    pub fn new(name: String, bytes: Vec<u8>, options: Option<String>) -> Result<Self, JsError> {
        let options = serde_json::from_str(options.as_deref().unwrap_or("{}"))?;
        let binary = vlk::service::Binary::from_bytes(name, bytes, &options)?;
        Ok(Self(binary))
    }

    pub fn functions(&self) -> Vec<Function> {
        let image = self.0.image();
        let functions = self.0.functions().into_iter();
        let functions = functions.map(|function| Function {
            address: function.addr,
            has_code: image.has_code(function.addr),
            name: function.name,
        });
        functions.collect()
    }

    /// The instructions of the function at `address`, which wait for nothing.
    pub fn disassemble(&self, address: u64) -> Result<Vec<Line>, JsError> {
        let lines = self.0.disasm(address, usize::MAX)?.into_iter();
        let lines = lines.map(|line| Line {
            address: line.addr,
            instruction: line.instruction,
            comment: line.comment,
        });
        Ok(lines.collect())
    }

    /// Divides one of the steps 0, 1 and 2 of what the first `decompile` otherwise does
    /// before it, so that instances with the same file and options share the work. This one
    /// is to be given what was found in the steps before. None where there is no such step.
    pub fn divide(&self, step: usize) -> Result<Option<Vec<Part>>, JsError> {
        let Some(step) = Step::ALL.get(step) else {
            return Ok(None);
        };
        let parts = self.0.divide(*step)?.into_iter().map(|part| {
            Ok(Part {
                work: postcard::to_stdvec(&part.work)?,
                after: part.after.into_iter().map(|at| at as u32).collect(),
            })
        });
        parts.collect::<Result<_, JsError>>().map(Some)
    }

    /// Does the work of a part. The result is for `addFound` of the others.
    #[wasm_bindgen(js_name = findPart)]
    pub fn find_part(&self, work: &[u8]) -> Result<Vec<u8>, JsError> {
        Ok(self.0.find_part(&postcard::from_bytes(work)?)?)
    }

    #[wasm_bindgen(js_name = addFound)]
    pub fn add_found(&mut self, found: &[u8]) -> Result<(), JsError> {
        Ok(self.0.add_found(found)?)
    }

    /// Joins what was found, so that `decompile` need not.
    pub fn share(&mut self) -> Result<(), JsError> {
        Ok(self.0.share(None)?)
    }

    /// The C of the function at `address`.
    pub fn decompile(&mut self, address: u64) -> Result<String, JsError> {
        Ok(self.0.decompile(address, None)?)
    }
}
