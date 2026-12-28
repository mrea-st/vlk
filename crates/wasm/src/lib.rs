//! The decompiler for a WebAssembly host: the bytes of a file in, its functions and their C
//! out.
//!
//! A panic throws a `WebAssembly.RuntimeError` with its message. The module cannot be used
//! after it, nor after the stack or the memory ran out, and is to be instantiated again.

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

    /// The C of the function at `address`.
    pub fn decompile(&mut self, address: u64) -> Result<String, JsError> {
        Ok(self.0.decompile(address, None)?)
    }
}
