//! Every change the decompiling pipeline makes to a function's IR goes
//! through `observer::checked`, so the rewrite validation sees it.
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

use syn::visit::Visit;

const PIPELINE: [(&str, Option<&str>); 2] = [
    ("crates/analysis/src/analysis/optimization.rs", None),
    ("crates/analysis/src/passes/mod.rs", Some("optimize")),
];

fn name(function: &syn::ItemFn) -> &syn::Ident {
    let syn::ItemFn {
        sig: syn::Signature { ident, .. },
        ..
    } = function;
    ident
}

/// What the crates say of the functions of one name.
#[derive(Clone)]
struct Function {
    module: String,
    /// Whether it takes IR that it may change.
    changing: bool,
    /// Whether it runs its work through `checked`.
    checked: bool,
    body: syn::Block,
}

type Functions = BTreeMap<String, Vec<Function>>;

/// Whether `ty` lets its holder change the IR of a function.
fn changes_ir(ty: &syn::Type) -> bool {
    struct Named(bool);
    impl<'ast> Visit<'ast> for Named {
        fn visit_ident(&mut self, ident: &'ast syn::Ident) {
            self.0 |= ident == "FunctionIr" || ident == "Code" || ident == "Block";
        }
    }
    let syn::Type::Reference(reference) = ty else {
        return false;
    };
    let mut named = Named(false);
    named.visit_type(&reference.elem);
    reference.mutability.is_some() && named.0
}

/// Each function of the crates, as `module::function` with the module named
/// by its file, or as `Type::function`.
fn functions(root: &Path) -> Functions {
    struct Bodies<'a> {
        module: &'a str,
        owner: Option<String>,
        found: &'a mut Functions,
    }
    impl Bodies<'_> {
        fn add(&mut self, signature: &syn::Signature, body: &syn::Block) {
            let mut calls = Calls::default();
            calls.visit_block(body);
            let owner = self.owner.as_deref().unwrap_or(self.module);
            let function = Function {
                module: self.module.to_owned(),
                changing: signature.inputs.iter().any(
                    |input| matches!(input, syn::FnArg::Typed(input) if changes_ir(&input.ty)),
                ),
                checked: calls.checked,
                body: body.clone(),
            };
            let name = format!("{owner}::{}", signature.ident);
            self.found.entry(name).or_default().push(function);
        }
    }
    impl<'ast> Visit<'ast> for Bodies<'_> {
        fn visit_item_fn(&mut self, function: &'ast syn::ItemFn) {
            let syn::ItemFn {
                sig: signature,
                block,
                ..
            } = function;
            self.add(signature, block);
            syn::visit::visit_item_fn(self, function);
        }
        fn visit_item_impl(&mut self, item: &'ast syn::ItemImpl) {
            let owner = match item.self_ty.as_ref() {
                syn::Type::Path(path) => {
                    path.path.segments.last().map(|last| last.ident.to_string())
                }
                _ => None,
            };
            let outer = std::mem::replace(&mut self.owner, owner);
            syn::visit::visit_item_impl(self, item);
            self.owner = outer;
        }
        fn visit_impl_item_fn(&mut self, function: &'ast syn::ImplItemFn) {
            let syn::ImplItemFn {
                sig: signature,
                block,
                ..
            } = function;
            self.add(signature, block);
            syn::visit::visit_impl_item_fn(self, function);
        }
    }
    #[derive(Default)]
    struct Calls {
        checked: bool,
    }
    impl<'ast> Visit<'ast> for Calls {
        fn visit_expr_call(&mut self, call: &'ast syn::ExprCall) {
            if last(&call.func).is_some_and(|name| name.starts_with("checked")) {
                self.checked = true;
            }
            syn::visit::visit_expr_call(self, call);
        }
    }
    let mut found = BTreeMap::new();
    let mut work = vec![root.join("src"), root.join("crates")];
    while let Some(directory) = work.pop() {
        for entry in fs::read_dir(&directory).expect("read source directory") {
            let path = entry.expect("source entry").path();
            if path.is_dir() {
                work.push(path);
                continue;
            }
            if path.extension().is_none_or(|extension| extension != "rs") {
                continue;
            }
            let module = match path.file_stem().and_then(|stem| stem.to_str()) {
                Some("mod") => path
                    .parent()
                    .and_then(|parent| parent.file_name())
                    .and_then(|name| name.to_str())
                    .expect("module directory")
                    .to_owned(),
                Some(stem) => stem.to_owned(),
                None => continue,
            };
            let source = fs::read_to_string(&path).expect("read source");
            let syntax = syn::parse_file(&source).expect("parse source");
            Bodies {
                module: &module,
                owner: None,
                found: &mut found,
            }
            .visit_file(&syntax);
        }
    }
    found
}

fn last(func: &syn::Expr) -> Option<String> {
    match func {
        syn::Expr::Path(path) => path
            .path
            .segments
            .last()
            .map(|segment| segment.ident.to_string()),
        _ => None,
    }
}

/// `module::function` of a called path, the module being the segment before
/// the function's, or `here` for a bare name.
fn callee(func: &syn::Expr, here: &str) -> Option<String> {
    let syn::Expr::Path(path) = func else {
        return None;
    };
    let segments: Vec<String> = path
        .path
        .segments
        .iter()
        .map(|segment| segment.ident.to_string())
        .collect();
    match segments.as_slice() {
        [function] => Some(format!("{here}::{function}")),
        [.., module, function] => Some(format!("{module}::{function}")),
        [] => None,
    }
}

/// Whether `expr` hands the function's IR over to be changed: `&mut ir`, or
/// `ir` where it is a mutable reference already.
fn hands_over(expr: &syn::Expr) -> bool {
    let named =
        |expr: &syn::Expr| matches!(expr, syn::Expr::Path(path) if path.path.is_ident("ir"));
    match expr {
        syn::Expr::Reference(reference) => reference.mutability.is_some() && named(&reference.expr),
        other => named(other),
    }
}

/// Whether `name`, called as `module::function`, leaves the IR alone or
/// changes it only through `checked`: the function of that module, or, for a
/// name a module re-exports, every function of that name. `within` are the
/// functions whose bodies led here.
fn runs_checked(functions: &Functions, name: &str, within: &mut Vec<String>) -> bool {
    if within.iter().any(|outer| outer == name) {
        return true;
    }
    let found: Vec<&Function> = match functions.get(name) {
        Some(found) => found.iter().collect(),
        None => {
            let function = name.rsplit("::").next().unwrap_or(name);
            functions
                .iter()
                .filter(|(other, _)| other.rsplit("::").next() == Some(function))
                .flat_map(|(_, found)| found)
                .collect()
        }
    };
    within.push(name.to_owned());
    let checked = !found.is_empty()
        && found.iter().all(|function| {
            !function.changing || function.checked || {
                let mut body = Pipeline::new(&function.module, None, functions, within.clone());
                body.inside = true;
                body.visit_block(&function.body);
                body.unchecked.is_empty()
            }
        });
    within.pop();
    checked
}

const CHANGING: [&str; 19] = [
    "iter_mut",
    "first_mut",
    "last_mut",
    "get_mut",
    "retain",
    "push",
    "insert",
    "remove",
    "clear",
    "swap",
    "sort",
    "sort_by",
    "drain",
    "truncate",
    "extend",
    "append",
    "splice",
    "split_off",
    "dedup",
];

/// Whether `expr` is the field `name` of what `base` tells.
fn field(expr: &syn::Expr, name: &str, base: impl Fn(&syn::Expr) -> bool) -> bool {
    matches!(expr, syn::Expr::Field(field)
        if matches!(&field.member, syn::Member::Named(member) if member == name)
            && base(&field.base))
}

fn code(expr: &syn::Expr) -> bool {
    let ir = |expr: &syn::Expr| matches!(expr, syn::Expr::Path(path) if path.path.is_ident("ir"));
    field(expr, "code", ir)
}

fn blocks(expr: &syn::Expr) -> bool {
    match expr {
        syn::Expr::Field(inner) => field(expr, "blocks", code) || blocks(&inner.base),
        syn::Expr::Index(index) => blocks(&index.expr),
        syn::Expr::MethodCall(call) => blocks(&call.receiver),
        _ => false,
    }
}

struct Pipeline<'a> {
    module: &'a str,
    only: Option<&'a str>,
    inside: bool,
    functions: &'a Functions,
    /// The functions whose own statements are looked at already.
    within: Vec<String>,
    /// The closures that take IR only to read it.
    readers: BTreeSet<String>,
    unchecked: Vec<String>,
}
impl<'a> Pipeline<'a> {
    fn new(
        module: &'a str,
        only: Option<&'a str>,
        functions: &'a Functions,
        within: Vec<String>,
    ) -> Self {
        Self {
            module,
            only,
            inside: false,
            functions,
            within,
            readers: BTreeSet::new(),
            unchecked: Vec::new(),
        }
    }
}
impl<'ast> Visit<'ast> for Pipeline<'_> {
    fn visit_item_fn(&mut self, function: &'ast syn::ItemFn) {
        let inside = self.only.is_none_or(|only| name(function) == only);
        let outer = std::mem::replace(&mut self.inside, inside);
        syn::visit::visit_item_fn(self, function);
        self.inside = outer;
    }
    fn visit_expr_call(&mut self, call: &'ast syn::ExprCall) {
        // What a checked call runs is the checked change itself.
        if last(&call.func).is_some_and(|name| name.starts_with("checked")) {
            return;
        }
        if self.inside && call.args.iter().any(hands_over) {
            let name = callee(&call.func, self.module).unwrap_or_default();
            let reader = last(&call.func).is_some_and(|name| self.readers.contains(&name));
            if !reader && !runs_checked(self.functions, &name, &mut self.within) {
                self.unchecked.push(name);
            }
        }
        syn::visit::visit_expr_call(self, call);
    }
    fn visit_expr_method_call(&mut self, call: &'ast syn::ExprMethodCall) {
        if self.inside
            && CHANGING.contains(&call.method.to_string().as_str())
            && blocks(&call.receiver)
        {
            self.unchecked
                .push(format!("ir.code.blocks...{}()", call.method));
        }
        syn::visit::visit_expr_method_call(self, call);
    }
    fn visit_local(&mut self, local: &'ast syn::Local) {
        if let syn::Pat::Ident(name) = &local.pat
            && let Some(init) = &local.init
            && let syn::Expr::Closure(closure) = init.expr.as_ref()
            && closure
                .inputs
                .iter()
                .all(|input| matches!(input, syn::Pat::Type(input) if !changes_ir(&input.ty)))
        {
            self.readers.insert(name.ident.to_string());
        }
        syn::visit::visit_local(self, local);
    }
    fn visit_expr_assign(&mut self, assign: &'ast syn::ExprAssign) {
        let whole = matches!(assign.left.as_ref(), syn::Expr::Unary(syn::ExprUnary {
            op: syn::UnOp::Deref(_),
            expr,
            ..
        }) if hands_over(expr));
        if self.inside && (whole || code(&assign.left) || blocks(&assign.left)) {
            self.unchecked.push("an assignment to the IR".to_owned());
        }
        syn::visit::visit_expr_assign(self, assign);
    }
    fn visit_expr_reference(&mut self, reference: &'ast syn::ExprReference) {
        if self.inside && reference.mutability.is_some() {
            if code(&reference.expr) {
                self.unchecked.push("&mut ir.code".to_owned());
            } else if blocks(&reference.expr) {
                self.unchecked.push("&mut ir.code.blocks".to_owned());
            }
        }
        syn::visit::visit_expr_reference(self, reference);
    }
}

/// The changes `syntax`, the pipeline file of `module`, makes to the IR
/// outside `checked`, in its function `only` or in all of them.
fn unchecked_steps(
    syntax: &syn::File,
    module: &str,
    only: Option<&str>,
    functions: &Functions,
    local: &BTreeSet<String>,
) -> Vec<String> {
    let within = local.iter().cloned().collect();
    let mut pipeline = Pipeline::new(module, only, functions, within);
    pipeline.visit_file(syntax);
    pipeline.unchecked
}

#[test]
fn unchecked_steps_are_found() {
    let mut functions = Functions::new();
    let mut add = |module: &str, source: &str| {
        let function: syn::ItemFn = syn::parse_str(source).expect("parse");
        let syn::ItemFn {
            sig: signature,
            block,
            ..
        } = &function;
        let changing =
            |input: &syn::FnArg| matches!(input, syn::FnArg::Typed(input) if changes_ir(&input.ty));
        functions
            .entry(format!("{module}::{}", name(&function)))
            .or_default()
            .push(Function {
                module: module.to_owned(),
                changing: signature.inputs.iter().any(changing),
                checked: name(&function) == "checked_pass",
                body: block.as_ref().clone(),
            });
    };
    add(
        "pipeline",
        "fn tidy(ir: &mut FunctionIr) { ir.code.blocks.clear(); }",
    );
    add("passes", "fn checked_pass(ir: &mut FunctionIr) {}");
    add("passes", "fn reads(ir: &FunctionIr) -> bool { true }");
    add(
        "passes",
        "fn both(ir: &mut FunctionIr) {
            let count = |ir: &FunctionIr| ir.code.blocks.len();
            count(ir);
            checked_pass(ir);
            ir.code.addresses = addresses(&ir.code.blocks);
        }",
    );
    add(
        "passes",
        "fn hides(ir: &mut FunctionIr) { both(ir); super::pipeline::tidy(ir); }",
    );
    add(
        "passes",
        "fn replaces(ir: &mut FunctionIr) { *ir = other(); }",
    );
    let syntax = syn::parse_file(
        "fn run(ir: &mut FunctionIr) {
            tidy(ir);
            vlk_analysis::observer::checked(\"tidy\", ir, |ir| tidy(ir));
            passes::checked_pass(ir);
            ir.code.blocks.retain(|_| true);
            for block in &mut ir.code.blocks {}
            ir.code = other();
            replace(&mut ir.code);
            let _ = passes::reads(&ir);
            let _ = passes::reads(ir);
            passes::both(ir);
            passes::hides(ir);
            passes::replaces(ir);
            unknown(ir);
        }",
    )
    .expect("parse");
    assert_eq!(
        unchecked_steps(&syntax, "pipeline", None, &functions, &BTreeSet::new()),
        [
            "pipeline::tidy",
            "ir.code.blocks...retain()",
            "&mut ir.code.blocks",
            "an assignment to the IR",
            "&mut ir.code",
            "passes::hides",
            "passes::replaces",
            "pipeline::unknown",
        ]
    );
}

#[test]
fn the_pipeline_changes_the_ir_only_through_checked_passes() {
    let root = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."));
    let functions = functions(root);
    // The pipeline's own functions are checked statement by statement.
    let mut local = BTreeSet::new();
    let mut syntaxes = Vec::new();
    for (file, only) in PIPELINE {
        let source = fs::read_to_string(root.join(file)).expect("read pipeline source");
        let syntax = syn::parse_file(&source).expect("parse pipeline source");
        let module = Path::new(file)
            .file_stem()
            .and_then(|stem| stem.to_str())
            .map(|stem| if stem == "mod" { "passes" } else { stem })
            .expect("pipeline module");
        for item in &syntax.items {
            if let syn::Item::Fn(function) = item
                && only.is_none_or(|only| name(function) == only)
            {
                local.insert(format!("{module}::{}", name(function)));
            }
        }
        syntaxes.push((file, module, only, syntax));
    }
    let mut unchecked = Vec::new();
    for (file, module, only, syntax) in &syntaxes {
        unchecked.extend(
            unchecked_steps(syntax, module, *only, &functions, &local)
                .into_iter()
                .map(|name| format!("{file}: {name}")),
        );
    }
    assert!(
        unchecked.is_empty(),
        "pipeline steps that change the IR outside observer::checked:\n{}",
        unchecked.join("\n")
    );
}
