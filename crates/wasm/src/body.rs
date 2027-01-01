//! The C of a function and the places where it uses something, in the shapes
//! `web/engine.js` reads.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use serde_json::{Value, json};
use vlk::render::listing::{Kind, Line, Listing, Target, Token, reads};
use vlk::service::{Binary, Recovered};

use crate::index::hex;

/// A fold hides more lines than this.
const SHORT: usize = 2;

fn tokens<'a>(tokens: impl IntoIterator<Item = &'a Token>, names: &Names<'_>) -> Value {
    let token = |token: &Token| {
        let kind = match token.kind {
            Kind::Keyword => "k",
            Kind::Type => "t",
            Kind::Function => "f",
            Kind::Text => "s",
            Kind::Number => "n",
            Kind::Name => "v",
            Kind::Comment => "c",
            Kind::Other => "",
        };
        match (&token.target, names.address(token)) {
            (_, Some(address)) => json!([kind, token.text, hex(address)]),
            (Some(Target::Variable), _) => json!([kind, token.text, token.text]),
            (Some(Target::Member), _) => {
                let of = names.members.get(&token.text).and_then(Option::as_deref);
                json!([
                    kind,
                    token.text,
                    format!("{}.{}", of.unwrap_or_default(), token.text)
                ])
            }
            _ if token.kind == Kind::Type && names.structures.contains_key(&token.text) => {
                json!([kind, token.text, format!("struct {}", token.text)])
            }
            _ => json!([kind, token.text]),
        }
    };
    tokens.into_iter().map(token).collect()
}

struct Names<'a> {
    binary: &'a Binary,
    /// The recovered structures that a project file can name, by their tags.
    structures: BTreeMap<String, Recovered>,
    /// The tag of the one that has a member of this name, nothing where several do.
    members: HashMap<String, Option<String>>,
}

impl<'a> Names<'a> {
    fn new(binary: &'a Binary, recovered: Vec<Recovered>) -> Self {
        let mut members = HashMap::new();
        for structure in &recovered {
            for name in structure.members.values() {
                let of = members.entry(name.clone());
                of.and_modify(|of| *of = None)
                    .or_insert_with(|| Some(structure.name.clone()));
            }
        }
        let named = recovered.into_iter().filter(|one| one.place.is_some());
        Self {
            binary,
            structures: named.map(|one| (one.name.clone(), one)).collect(),
            members,
        }
    }

    /// The structure that `line` declares.
    fn declared(&self, line: &Line) -> Option<&Recovered> {
        let mut tokens = line.tokens.iter();
        let tag = tokens.find(|token| token.kind == Kind::Type)?;
        let opens = tokens.next()?.text.trim_start().starts_with('{');
        self.structures.get(&tag.text).filter(|_| opens)
    }
}

impl Names<'_> {
    /// Where what the token names is, by the address the index has for it.
    fn address(&self, token: &Token) -> Option<u64> {
        match token.target {
            Some(Target::Address(address)) => Some(self.binary.users().known(address)),
            _ => None,
        }
    }
}

pub(crate) fn of(binary: &mut Binary, address: u64) -> vlk::error::Result<Value> {
    let mut listing = binary.listing(address, None)?;
    let variables = binary.variables(address, &listing, None)?;
    let recovered = binary.structures_of(address, None)?;
    listing.lines[listing.heading].origin = Some(address);
    let names = Names::new(binary, recovered);
    let instructions: Vec<u64> = binary
        .disasm(address, usize::MAX)?
        .iter()
        .map(|line| line.addr)
        .collect();
    let origins: Vec<_> = listing.lines.iter().map(|line| line.origin).collect();
    let mut seen: HashMap<u64, usize> = HashMap::new();
    let read = reads(&origins, &instructions);
    let mut members = BTreeMap::new();
    let lines = listing.lines.iter().zip(read).map(|(line, read)| {
        let mut content = tokens(&line.tokens, &names);
        if let (Some(structure), Value::Array(content)) = (names.declared(line), &mut content) {
            for (token, content) in line.tokens.iter().zip(content) {
                if token.kind == Kind::Name
                    && let Some(target) = structure.member(&token.text)
                {
                    let member = format!("{}.{}", structure.name, token.text);
                    *content = json!(["v", token.text, member]);
                    members.insert(member, target);
                }
            }
        }
        let Some((origin, read)) = line.origin.zip(read) else {
            return json!([null, line.indent, content]);
        };
        let times = seen.entry(origin).or_default();
        let mark = match *times {
            0 => hex(origin),
            times => format!("{origin:#x}.{times}"),
        };
        *times += 1;
        json!([mark, line.indent, content, [read.start, read.end]])
    });
    let lines: Value = lines.collect();
    let folds = [
        (&listing.declarations, "Declarations"),
        (&listing.comments, "Comments"),
        (&listing.variables, "Local variables"),
    ];
    let folds = folds.into_iter().filter(|(lines, _)| lines.len() > SHORT);
    let folds: Value = folds
        .map(|(lines, name)| json!([lines.start, lines.end, name]))
        .collect();
    let mut calls: BTreeMap<u64, usize> = BTreeMap::new();
    for token in code(&listing).flat_map(|(_, line)| &line.tokens) {
        if token.kind == Kind::Function
            && let Some(called) = names.address(token).filter(|called| *called != address)
        {
            *calls.entry(called).or_default() += 1;
        }
    }
    let calls: Value = calls
        .into_iter()
        .map(|(called, times)| json!([hex(called), times]))
        .collect();
    let structures: BTreeMap<String, _> = (names.structures.values())
        .map(|one| (format!("struct {}", one.name), one))
        .collect();
    let users: BTreeMap<_, Vec<String>> = (structures.iter())
        .map(|(name, one)| (name, one.functions.iter().map(|user| hex(*user)).collect()))
        .collect();
    let targets: BTreeMap<_, _> = structures
        .iter()
        .map(|(name, one)| (name, one.target()))
        .collect();
    let unapplied = binary.unapplied(&listing).into_iter();
    let unapplied: Value = unapplied.map(|entry| json!(entry)).collect();
    Ok(json!({
        "lines": lines, "folds": folds, "calls": calls, "variables": variables,
        "structures": targets, "members": members, "users": users, "unapplied": unapplied
    }))
}

/// The lines after the declarations, which name things without using them, each by its number.
fn code(listing: &Listing) -> impl Iterator<Item = (usize, &Line)> {
    let numbered = (1..).zip(&listing.lines);
    numbered.skip(listing.declarations.end)
}

/// The lines of the function `user` that use what is at `address`: a call with its arguments,
/// or else the whole line.
pub(crate) fn places(binary: &mut Binary, address: u64, user: u64) -> vlk::error::Result<Value> {
    let listing = binary.listing(user, None)?;
    let names = Names::new(binary, Vec::new());
    let mut places = Vec::new();
    for (number, line) in code(&listing) {
        for (at, token) in line.tokens.iter().enumerate() {
            if names.address(token) == Some(address) {
                let used = call(&line.tokens[at..]);
                let used = used.unwrap_or_else(|| line.tokens.clone());
                places.push(json!([number, tokens(&used, &names)]));
            }
        }
    }
    if places.is_empty() {
        for (number, line) in loaded(binary, &listing, address, user)? {
            places.push(json!([number, tokens(&line.tokens, &names)]));
        }
    }
    Ok(places.into())
}

/// The lines with an instruction that names `address`, which the C does not.
fn loaded<'a>(
    binary: &Binary,
    listing: &'a Listing,
    address: u64,
    user: u64,
) -> vlk::error::Result<Vec<(usize, &'a Line)>> {
    let users = binary.users();
    let ends: BTreeSet<u64> = listing
        .lines
        .iter()
        .filter_map(|line| line.origin)
        .collect();
    let lines = binary.disasm(user, usize::MAX)?.into_iter();
    let sites = lines.filter(|line| line.names.map(|named| users.known(named)) == Some(address));
    let mut left: BTreeSet<u64> = sites
        .filter_map(|line| ends.range(line.addr..).next().copied())
        .collect();
    let first = |(_, line): &(usize, &Line)| line.origin.is_some_and(|at| left.remove(&at));
    Ok(code(listing).filter(first).collect())
}

/// The call that `tokens` begin with, up to its closing bracket.
fn call(tokens: &[Token]) -> Option<Vec<Token>> {
    let (function, arguments) = tokens.split_first()?;
    if function.kind != Kind::Function || !arguments.first()?.text.starts_with('(') {
        return None;
    }
    let mut call = vec![function.clone()];
    let mut depth = 0;
    for token in arguments {
        if token.kind == Kind::Other {
            for (at, sign) in token.text.char_indices() {
                depth += i32::from(sign == '(') - i32::from(sign == ')');
                if depth == 0 {
                    call.push(Token {
                        text: token.text[..=at].to_owned(),
                        ..token.clone()
                    });
                    return Some(call);
                }
            }
        }
        call.push(token.clone());
    }
    Some(call)
}
