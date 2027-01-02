use super::{Evaluation, State, Term};
use crate::eval::random::{MODULUS, MULTIPLIER, NONZERO};
use vlk_base::target::Format;
use vlk_smt::smt;
use vlk_types::types::Convention;

#[derive(Clone)]
pub(super) enum Random {
    Concrete(crate::eval::random::Random),
    Additive { words: Vec<Term>, position: usize },
    Multiplicative(Term),
}

impl Random {
    pub(super) fn of(format: Format) -> Self {
        Self::Concrete(crate::eval::random::Random::of(format))
    }
}

impl State {
    pub(super) fn seed(
        &mut self,
        binary: &dyn crate::emulation::Executable,
        convention: Convention,
    ) -> Evaluation<Term> {
        let format = binary.image().format;
        let seed = self.argument(binary, convention, 0)?;
        self.require_defined(&seed, 32)?;
        if let Some(seed) = seed.concrete {
            self.random =
                Random::Concrete(crate::eval::random::Random::seeded(format, seed as u32));
            return Ok(Term::constant(0));
        }
        let seed = smt::low(&seed.text, 32);
        let concrete = self
            .solver
            .borrow_mut()
            .query(self.constraints.iter().map(String::as_str), Some(&seed))?;
        if let Some(value) = concrete {
            let other = format!("(not (= {seed} {}))", smt::constant(value));
            let unique = !self.possible(&other)?;
            if unique {
                self.random =
                    Random::Concrete(crate::eval::random::Random::seeded(format, value as u32));
                return Ok(Term::constant(0));
            }
        }
        if format == Format::MachO {
            self.random = Random::Multiplicative(self.bind(seed)?);
            return Ok(Term::constant(0));
        }
        let seed = self.bind(format!(
            "(ite (= {seed} {}) {} {seed})",
            smt::constant(0),
            smt::constant(1)
        ))?;
        let mut value = smt::signed(&seed.text, 32);
        let mut words = vec![seed];
        for _ in 1..31 {
            let next = format!(
                "(bvsub (bvmul {} (bvsrem {value} {})) (bvmul {} (bvsdiv {value} {})))",
                smt::constant(16807),
                smt::constant(127773),
                smt::constant(2836),
                smt::constant(127773)
            );
            let next = format!(
                "(ite (bvslt {next} {}) (bvadd {next} {}) {next})",
                smt::constant(0),
                smt::constant(2147483647)
            );
            let word = self.bind(next)?;
            value.clone_from(&word.text);
            words.push(word);
        }
        self.random = Random::Additive { words, position: 0 };
        for _ in 0..310 {
            self.random_next()?;
        }
        Ok(Term::constant(0))
    }

    pub(super) fn random_next(&mut self) -> Evaluation<Term> {
        self.tick()?;
        let (words, position) = match &mut self.random {
            Random::Concrete(random) => return Ok(Term::constant(random.next().into())),
            Random::Multiplicative(state) => {
                let next = next_state(&state.text);
                let next = self.bind(next)?;
                self.random = Random::Multiplicative(next.clone());
                return Ok(next);
            }
            Random::Additive { words, position } => (words, *position),
        };
        let front = (position + 3) % 31;
        let next_position = (position + 1) % 31;
        let sum = next_word(&words[front].text, &words[position].text);
        let sum = self.bind(sum)?;
        let result = self.bind(format!("(bvlshr {} {})", sum.text, smt::constant(1)))?;
        let Random::Additive { words, position } = &mut self.random else {
            unreachable!("binding a term does not change random state");
        };
        words[front] = sum;
        *position = next_position;
        Ok(result)
    }
}

fn next_word(front: &str, rear: &str) -> String {
    smt::low(&format!("(bvadd {front} {rear})"), 32)
}

fn next_state(state: &str) -> String {
    let zero = smt::constant(0);
    format!(
        "(bvurem (bvmul (ite (= {state} {zero}) {} {state}) {}) {})",
        smt::constant(NONZERO),
        smt::constant(MULTIPLIER),
        smt::constant(MODULUS)
    )
}

#[cfg(test)]
mod tests {
    use crate::emulation::{Executable, Loaded};
    #[test]
    fn symbolic_seeds_match_concrete_sequences() {
        use super::*;
        use crate::symbolic::Options;
        use vlk_ir::ir::Cond;

        if !smt::Proofs::available() {
            return;
        }
        let fixtures = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
            .join("tests/fixtures");
        for (name, convention) in [
            ("metrics/l0_arith.x86_64.O0.debug.elf", Convention::SysV),
            ("arm64_macho.o", Convention::Aapcs64),
        ] {
            let binary = Loaded::open(&fixtures.join(name));
            let format = binary.image().format;
            let address = *binary
                .image()
                .functions
                .keys()
                .next()
                .expect("fixture function");
            let mut state = State::new(
                &binary,
                &vlk_base::addr::format(address),
                &Options::default(),
            )
            .expect("random state");
            let seed = state.symbolic().expect("symbolic seed");
            state
                .registers
                .insert(convention.arguments()[0], seed.clone());
            assert!(state.seed(&binary, convention).is_ok());
            assert!(!matches!(state.random, Random::Concrete(_)));
            // Zero stands for another seed, and the other two seed the
            // additive generator through their signed value;
            // random_sequence_matches_native compares the concrete generator
            // with glibc on more seeds.
            for value in [0, 0x8000_0000, u32::MAX] {
                let mut fork = state.clone();
                fork.constrain(Cond::Eq, &seed, &Term::constant(u64::from(value)), 32)
                    .expect("seed constraint");
                let mut concrete = crate::eval::random::Random::seeded(format, value);
                for _ in 0..4 {
                    let Ok(actual) = fork.random_next() else {
                        panic!("symbolic random word");
                    };
                    let expected = u64::from(concrete.next());
                    let wrong = format!("(not (= {} {}))", actual.text, smt::constant(expected));
                    assert!(
                        !fork.possible(&wrong).expect("random equivalence"),
                        "{name}: seed {value}"
                    );
                }
            }
        }
    }

    #[test]
    fn smt_additive_random_word() {
        use vlk_smt::smt::Proofs;
        if !Proofs::available() {
            return;
        }
        let mut proofs = Proofs::default();
        let result = super::next_word("r0", "r1");
        let reference = "((_ zero_extend 32) (bvadd ((_ extract 31 0) r0) ((_ extract 31 0) r1)))";
        proofs.predicate("additive random word wraps at 32 bits", &result, reference);
        proofs.counterexample(
            "random state preserves bit 31",
            &result,
            &vlk_smt::smt::low(reference, 31),
        );
        proofs.check();
    }
}
