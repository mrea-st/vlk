//! JavaScript handles for live symbolic states and opaque bit-vector terms.

use std::collections::BTreeMap;

use serde::de::DeserializeOwned;
use serde_json::{Value, json};

use crate::error::Result;
use crate::ir::Cond;
use crate::operations::BinaryRef;
use crate::service::Session;
use crate::symbolic::{State, Step, Term, invalid};

const STATE_LIMIT: usize = 256;
const TERM_LIMIT: usize = 65_536;

#[derive(Default)]
pub(super) struct Registry {
    states: BTreeMap<usize, State>,
    terms: Vec<Term>,
    /// How many terms went with the last state that held them; handles are not used again.
    released: usize,
    next: usize,
}

impl Registry {
    fn insert(&mut self, state: State, reserved: usize) -> Result<usize> {
        if self.states.len() >= STATE_LIMIT.saturating_sub(reserved) {
            return Err(invalid("symbolic state limit reached"));
        }
        let index = self.next;
        self.next = self
            .next
            .checked_add(1)
            .ok_or_else(|| invalid("state handle overflow"))?;
        self.states.insert(index, state);
        Ok(index)
    }

    fn term(&mut self, term: Term) -> Result<Value> {
        if self.terms.len() >= TERM_LIMIT {
            return Err(invalid("symbolic term limit reached"));
        }
        let id = self.released + self.terms.len();
        self.terms.push(term);
        Ok(json!({"id": id}))
    }

    fn lookup(&self, value: &Value) -> Result<Term> {
        let id: usize = field(value, "id")?;
        id.checked_sub(self.released)
            .and_then(|index| self.terms.get(index))
            .cloned()
            .ok_or_else(|| invalid("unknown term handle"))
    }
}

fn field<T: DeserializeOwned>(value: &Value, name: &str) -> Result<T> {
    match serde_json::from_value(value.get(name).cloned().unwrap_or(Value::Null)) {
        Ok(value) => Ok(value),
        Err(error) => Err(invalid(format!("invalid symbolic {name}: {error}"))),
    }
}

pub(super) fn handle(
    session: &mut Session,
    registry: &mut Registry,
    request: Value,
    deadline: Option<std::time::Instant>,
) -> Result<Value> {
    let bin: BinaryRef = field(&request, "bin")?;
    let action: String = field(&request, "action")?;
    let binary = bin.open(session, deadline)?;
    if action == "create" {
        let start: String = field(&request, "start")?;
        let options = field(&request, "options")?;
        let start_state = State::new(binary, &start, &options)?;
        start_state.limit(deadline);
        return registry.insert(start_state, 0).map(|id| json!(id));
    }
    let id: usize = field(&request, "state")?;
    let Some(mut state) = registry.states.remove(&id) else {
        return Err(invalid("unknown symbolic state handle"));
    };
    state.limit(deadline);
    if action == "dispose" {
        if registry.states.is_empty() {
            registry.released += registry.terms.len();
            registry.terms.clear();
        }
        return Ok(Value::Null);
    }
    let result = (|| match action.as_str() {
        "fork" => {
            let id = registry.insert(state.clone(), 1)?;
            Ok(json!(id))
        }
        "term" => {
            let term = state.symbolic()?;
            registry.term(term)
        }
        "constant" => {
            let value: crate::addr::Word = field(&request, "value")?;
            let constant = value.value()?;
            registry.term(Term::constant(constant))
        }
        "readRegister" => {
            let register_index = field(&request, "index")?;
            let register = state.read_register(register_index)?;
            registry.term(register)
        }
        "writeRegister" => {
            let term = registry.lookup(&request["term"])?;
            let register_index = field(&request, "index")?;
            state.write_register(register_index, term)?;
            Ok(Value::Null)
        }
        "readMemory" => {
            let at: crate::addr::Word = field(&request, "at")?;
            let memory_address = at.value()?;
            let read_size = field(&request, "size")?;
            let terms = state.read_memory(binary, memory_address, read_size)?;
            if terms.len() > TERM_LIMIT.saturating_sub(registry.terms.len()) {
                return Err(invalid("symbolic term limit reached"));
            }
            let handles: Vec<Value> = terms
                .into_iter()
                .map(|term| registry.term(term))
                .collect::<Result<_>>()?;
            Ok(json!(handles))
        }
        "writeMemory" => {
            let at: crate::addr::Word = field(&request, "at")?;
            let values: Vec<Value> = field(&request, "terms")?;
            let terms: Vec<Term> = values
                .iter()
                .map(|value| registry.lookup(value))
                .collect::<Result<_>>()?;
            let write_address = at.value()?;
            state.write_memory(binary, write_address, &terms)?;
            Ok(Value::Null)
        }
        "constrain" => {
            let lhs = registry.lookup(&request["lhs"])?;
            let rhs = registry.lookup(&request["rhs"])?;
            let condition: String = field(&request, "condition")?;
            let cond = match condition.as_str() {
                "eq" => Cond::Eq,
                "ne" => Cond::Ne,
                "ult" => Cond::Cc,
                "ule" => Cond::Ls,
                "ugt" => Cond::Hi,
                "uge" => Cond::Cs,
                "slt" => Cond::Lt,
                "sle" => Cond::Le,
                "sgt" => Cond::Gt,
                "sge" => Cond::Ge,
                _ => return Err(invalid("unknown symbolic condition")),
            };
            let bit_count = field(&request, "bits")?;
            state.constrain(cond, &lhs, &rhs, bit_count)?;
            Ok(Value::Null)
        }
        "satisfiable" => {
            let satisfiable = state.satisfiable()?;
            Ok(json!(satisfiable))
        }
        "evaluate" => {
            let term = registry.lookup(&request["term"])?;
            let solution_count = field(&request, "count")?;
            let values = state.evaluate(&term, solution_count)?;
            Ok(json!(
                values
                    .into_iter()
                    .map(crate::addr::format)
                    .collect::<Vec<_>>()
            ))
        }
        "bounds" => {
            let term = registry.lookup(&request["term"])?;

            let bounds = state.bounds(&term)?;
            Ok(json!(bounds.map(|(min, max)| [
                crate::addr::format(min),
                crate::addr::format(max)
            ])))
        }
        "address" => Ok(json!(crate::addr::format(state.address()))),
        "step" => {
            let words: Vec<crate::addr::Word> = field(&request, "until")?;
            let until = words
                .iter()
                .map(crate::addr::Word::value)
                .collect::<Result<Vec<_>>>()?;
            let step = state.step(binary, &until)?;
            match step {
                Step::Reached => Ok(
                    json!({"reason": "address", "address": crate::addr::format(state.address())}),
                ),
                Step::Stopped(reason) => Ok(json!({"reason": reason})),
                Step::Branch(states) => {
                    if states.len() > STATE_LIMIT.saturating_sub(registry.states.len() + 1) {
                        return Err(invalid("symbolic state limit reached"));
                    }
                    let mut ids = Vec::new();
                    for state in states {
                        let id = registry.insert(state, 1)?;
                        ids.push(id);
                    }
                    Ok(json!({"reason": "branch", "states": ids}))
                }
            }
        }
        _ => Err(invalid("unknown symbolic action")),
    })();
    registry.states.insert(id, state);
    result
}
