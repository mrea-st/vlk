use vlk_base::target::Isa;
use vlk_loader::loader::Image;

use super::{Program, Summary};

fn program() -> Program {
    let program = Program::new(Image::from_code(Isa::X86_64, 0, vec![0xc3]));
    program.facts().summaries.insert(0, Summary::default());
    program.facts().result_reads.insert(0, true);
    program
}

#[test]
fn changing_the_image_drops_every_fact() {
    let mut program = program();
    program.image_mut().go = true;
    assert!(program.facts().summaries.get(0).is_none());
    assert!(program.facts().result_reads.get(0).is_none());
}

#[test]
fn naming_a_function_as_before_keeps_the_facts() {
    let mut program = program();
    let name = |name: &'static str| {
        move |image: &mut Image| {
            for function in image.functions.values_mut() {
                function.name = Some(name.to_owned());
            }
        }
    };
    let ((), renamed) = program.rename(name("first"));
    assert!(renamed && program.facts().summaries.get(0).is_none());
    program.facts().summaries.insert(0, Summary::default());
    let ((), renamed) = program.rename(name("first"));
    assert!(!renamed && program.facts().summaries.get(0).is_some());
}
