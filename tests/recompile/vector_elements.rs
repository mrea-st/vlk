use super::*;

#[test]
fn printed_byte_insertions_preserve_other_lanes_and_read_one_memory_byte() {
    let mut source = String::from(".text\n");
    for memory in [false, true] {
        for lane in 0..16 {
            let name = format!("insert_{memory}_{lane}");
            let operand = if memory { "(%rsi)" } else { "%esi" };
            writeln!(source, ".globl {name}\n.type {name},@function\n{name}:\nmovdqu (%rdi), %xmm0\npinsrb ${}, {operand}, %xmm0\nmovdqu %xmm0, (%rdx)\nmovl $7, %eax\nret\n.size {name}, .-{name}", lane + 16).unwrap();
        }
    }
    let mut checked = syntax::Checked::default();
    let mut binary =
        common::compiler::assembled("byte-insertions", "x86_64-unknown-linux-gnu", &source);
    for memory in [false, true] {
        for lane in 0..16 {
            let name = format!("insert_{memory}_{lane}");
            let address = binary.find(&name).unwrap().addr;
            let ir = &binary.analysis(address, None).unwrap().ir;
            let argument_type = ir.declaration.params[1].ty.to_string();
            let code = checked
                .program
                .decompile(&mut binary, address, None)
                .unwrap();
            assert!(!code.contains("unsupported"), "{code}");
            let value = if memory {
                "(uintptr_t)byte"
            } else {
                "0xffffffabU"
            };
            checked.add(
                &name,
                &code,
                &format!(
                    "size_t page = sysconf(_SC_PAGESIZE); uint8_t *p = mmap(0,2*page,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANON,-1,0); if(p==MAP_FAILED || mprotect(p+page,page,PROT_NONE)) return 2; uint8_t *byte=p+page-1; *byte=0xab; uint8_t input[16], output[16], expected[16]; for(unsigned i=0;i<16;++i) input[i]=i*13+7; memcpy(expected,input,16); expected[{lane}]=0xab; if({name}((void *)input,({argument_type})({value}),(void *)output)!=7 || memcmp(output,expected,16)) return 1; munmap(p,2*page);"
                ),
            );
        }
    }
    checked.run("#include <string.h>\n#include <sys/mman.h>\n#include <unistd.h>\n");
}

/// The lane an extraction names counts within the vector, a register takes it
/// zero-extended, and memory only its bytes.
#[test]
fn printed_vector_extractions_select_lanes_and_zero_extend_registers() {
    let mut forms = Vec::new();
    for (instruction, bytes) in [("pextrb", 1), ("pextrw", 2), ("pextrd", 4), ("pextrq", 8)] {
        for prefix in ["", "v"] {
            for lane in 0..16 / bytes {
                for memory in [false, true] {
                    let instruction = format!("{prefix}{instruction}");
                    let name = format!("extract_{instruction}_{lane}_{memory}");
                    forms.push((name, instruction, bytes, lane, memory));
                }
            }
        }
    }
    let mut source = String::from(".text\n");
    for (name, instruction, bytes, lane, memory) in &forms {
        let target = match (memory, bytes) {
            (true, _) => "(%rsi)",
            (false, 8) => "%rax",
            (false, _) => "%eax",
        };
        // Only the low bits of the number select the lane.
        let number = if instruction.starts_with('v') {
            lane + 16 / bytes
        } else {
            *lane
        };
        writeln!(source, ".globl {name}\n.type {name},@function\n{name}:\nmovdqu (%rdi), %xmm0\nmovq $-1, %rax\n{instruction} ${number}, %xmm0, {target}\nret\n.size {name}, .-{name}").unwrap();
    }
    let mut binary =
        common::compiler::assembled("x64-extractions", "x86_64-unknown-linux-gnu", &source);
    let mut checked = syntax::Checked::default();
    for (name, _, bytes, lane, memory) in &forms {
        let address = binary.find(name).unwrap().addr;
        let code = checked
            .program
            .decompile(&mut binary, address, None)
            .unwrap();
        assert!(!code.contains("unsupported"), "{code}");
        let check = if *memory {
            let output = binary
                .analysis(address, None)
                .unwrap()
                .ir
                .declaration
                .params[1]
                .ty
                .to_string();
            format!(
                "{name}((void *)a, ({output})(out + 1)); if (out[0] != 0xa5 || memcmp(out + 1, a + {lane} * {bytes}, {bytes}) || out[{bytes} + 1] != 0xa5) return 1;"
            )
        } else {
            // The ABI leaves what is above a 32-bit result open.
            let register = if *bytes == 8 { "uint64_t" } else { "uint32_t" };
            format!("if (({register}){name}((void *)a) != expected) return 1;")
        };
        checked.add(
            name,
            &code,
            &format!(
                "unsigned char a[16]; for (unsigned i = 0; i < 16; ++i) a[i] = 0x80 + i; unsigned char out[17]; memset(out, 0xa5, sizeof out); uint64_t expected = 0; memcpy(&expected, a + {lane} * {bytes}, {bytes}); {check}"
            ),
        );
    }
    checked.run("#include <string.h>\n");
}

#[test]
fn a_frame_survives_a_call_to_a_callee_that_stores_a_vector_lane() {
    let mut binary = common::compiler::assembled(
        "extraction-caller",
        "x86_64-unknown-linux-gnu",
        ".text\n.globl extract\n.type extract,@function\nextract:\npushq %rbp\nmovq %rsp, %rbp\nmovdqu (%rdi), %xmm0\npextrw $0, %xmm0, (%rsi)\nmovl $7, %eax\npopq %rbp\nret\n.size extract, .-extract\n\
         .globl extraction_caller\n.type extraction_caller,@function\nextraction_caller:\npushq %rbp\nmovq %rsp,%rbp\nsubq $16,%rsp\nmovq $123,-8(%rbp)\ncall extract\nmovq -8(%rbp),%rax\naddq $16,%rsp\npopq %rbp\nret\n.size extraction_caller,.-extraction_caller\n",
    );
    let program = common::Program::default();
    let mut code = String::new();
    for name in ["extract", "extraction_caller"] {
        let address = binary.find(name).unwrap().addr;
        let printed = program.decompile(&mut binary, address, None).unwrap();
        assert!(!printed.contains("undefined"), "{printed}");
        code.push_str(&printed);
    }
    syntax::run_printed(
        &program.joined(&code),
        "",
        "uint16_t input[8]={9}; uint16_t out=0; if(extraction_caller((void *)input,(void *)&out)!=123 || out!=9) return 1;",
    );
}
