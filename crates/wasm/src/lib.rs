//! The decompiler for a WebAssembly host: the bytes of a file in, its functions and their C
//! out.
//!
//! A panic throws a `WebAssembly.RuntimeError` with its message. The module cannot be used
//! after it, nor after the stack or the memory ran out, and is to be instantiated again.

mod body;
mod index;
mod outside;
mod project;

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

/// The architectures of a universal file that `arch` in the options of a `Binary` can name,
/// as a JSON list. Any other file has none.
#[wasm_bindgen]
pub fn architectures(bytes: &[u8]) -> Result<String, JsError> {
    Ok(serde_json::to_string(&vlk::loader::architectures(bytes)?)?)
}

/// Whether vlk takes `name` for a function, a variable or data in a project file.
#[wasm_bindgen(js_name = isName)]
#[must_use]
pub fn is_name(name: &str) -> bool {
    vlk::project::is_name(name)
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

/// What `findPart` gives. Each is there once.
#[wasm_bindgen]
pub struct Found {
    found: Vec<u8>,
    analyses: Vec<u8>,
}

#[wasm_bindgen]
impl Found {
    /// What `addFound` of the others takes.
    #[wasm_bindgen(js_name = takeFound)]
    pub fn take_found(&mut self) -> Vec<u8> {
        std::mem::take(&mut self.found)
    }

    /// What `addAnalyses` takes; empty where there are none.
    #[wasm_bindgen(js_name = takeAnalyses)]
    pub fn take_analyses(&mut self) -> Vec<u8> {
        std::mem::take(&mut self.analyses)
    }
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

    /// The functions, texts, imports and exports with how often each is used, as JSON.
    pub fn index(&self) -> String {
        index::of(&self.0).to_string()
    }

    /// The instructions of the function at `address`, which wait for nothing, as a JSON list.
    pub fn assembly(&self, address: u64) -> Result<String, JsError> {
        Ok(index::assembly(&self.0, address)?.to_string())
    }

    /// The functions whose instructions use what is at `address`, each with how often, as a
    /// JSON list.
    pub fn users(&self, address: u64) -> String {
        let users = self.0.users().of(address).iter();
        let users = users.map(|(user, times)| serde_json::json!([index::hex(*user), times]));
        users.collect::<serde_json::Value>().to_string()
    }

    /// The C of the function at `address` line by line, as JSON: the words of each line with
    /// what they are and stand for, the instructions it is read from, the parts to fold, and
    /// what it calls how often, and the target in a project file of each variable that has one.
    pub fn body(&mut self, address: u64) -> Result<String, JsError> {
        Ok(body::of(&mut self.0, address)?.to_string())
    }

    /// The lines of the C of the function `user` that use what is at `address`, as a JSON
    /// list.
    pub fn places(&mut self, address: u64, user: u64) -> Result<String, JsError> {
        Ok(body::places(&mut self.0, address, user)?.to_string())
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

    /// Does the work of a part. With `analyses` it gives those it made too.
    #[wasm_bindgen(js_name = findPart)]
    pub fn find_part(&self, work: &[u8], analyses: bool) -> Result<Found, JsError> {
        let mut made = Vec::new();
        let work = postcard::from_bytes(work)?;
        let found = self.0.find_part(&work, analyses.then_some(&mut made))?;
        Ok(Found {
            found,
            analyses: made,
        })
    }

    #[wasm_bindgen(js_name = addFound)]
    pub fn add_found(&mut self, found: &[u8]) -> Result<(), JsError> {
        Ok(self.0.add_found(found)?)
    }

    /// Takes analyses another instance made, so that this one need not make them again. They
    /// stay outside the memory of the module, which reads each when a function needs it.
    #[wasm_bindgen(js_name = addAnalyses)]
    pub fn add_analyses(&mut self, analyses: outside::Bytes) {
        self.0
            .add_analyses(Box::new(outside::Outside::new(analyses)));
    }

    /// Joins what was found, so that `decompile` need not.
    pub fn share(&mut self) -> Result<(), JsError> {
        Ok(self.0.share(None)?)
    }

    /// Gives up what functions share, where the memory to find it is missing: the C of each
    /// then has the structures it shows itself.
    #[wasm_bindgen(js_name = shareNothing)]
    pub fn share_nothing(&mut self) {
        self.0.share_nothing();
    }

    /// Takes the names, types and comments of a project file in place of those it has. False
    /// where they change what is code, and what functions share is to be found again.
    #[wasm_bindgen(js_name = setProject)]
    pub fn set_project(&mut self, text: &str) -> Result<bool, JsError> {
        Ok(project::set(&mut self.0, text)?)
    }

    /// The text of the project file with the names, types and comments it has.
    pub fn project(&mut self) -> Result<String, JsError> {
        Ok(project::text(&mut self.0)?)
    }

    /// The C of the function at `address`.
    pub fn decompile(&mut self, address: u64) -> Result<String, JsError> {
        Ok(self.0.decompile(address, None)?)
    }
}
