use std::cell::RefCell;
use std::time::Instant;

use vlk::analysis::refs::Reference;
use vlk::ir::FunctionIr;
use vlk::render::{FunctionSymbols, Printed, Symbols, Unit};
use vlk::service::Binary;

/// Functions printed one by one into the text of a program, which is joined at the end.
#[derive(Default)]
pub struct Program(RefCell<Printed>);

impl Program {
    pub fn decompile(
        &self,
        binary: &mut Binary,
        address: u64,
        deadline: Option<Instant>,
    ) -> vlk::error::Result<String> {
        Ok(self.printed(binary.decompile_unit(address, deadline)?))
    }

    pub fn render(
        &self,
        ir: &FunctionIr,
        references: &[Reference],
        symbols: &Symbols,
        data_ranges: &[(u64, u64)],
    ) -> String {
        let symbols = FunctionSymbols::new(symbols);
        self.printed(
            vlk::render::render_with_symbols(ir, references, &symbols, data_ranges, None)
                .expect("no deadline to pass"),
        )
    }

    pub fn printed(&self, unit: Unit) -> String {
        let code = unit.code();
        self.0.borrow_mut().add(unit);
        code
    }

    pub fn joined(&self, text: &str) -> String {
        self.0.borrow().joined(text).into_owned()
    }
}

/// `code` with each call of `callee` through a pointer to it, as to a function whose
/// definition takes other arguments, written as a plain call.
pub fn called_directly(code: &str, callee: &str) -> String {
    let through = format!("){callee})(");
    let mut direct = code.to_owned();
    while let Some(at) = direct.find(&through) {
        let mut depth = 1;
        let pointer = direct[..at]
            .rfind(|character| {
                depth += match character {
                    ')' => 1,
                    '(' => -1,
                    _ => 0,
                };
                depth == 0
            })
            .expect("the start of the pointer's type");
        assert!(direct[..pointer].ends_with('('), "{code}");
        direct.replace_range(pointer - 1..at + through.len(), &format!("{callee}("));
    }
    direct
}

/// What the printed function `code` is without what it needs declared.
pub fn body(code: &str) -> &str {
    code.split_once("/* end vlk prelude */\n")
        .map_or(code, |(_, body)| body)
}
