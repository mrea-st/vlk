use super::*;

/// A 32-bit target's structure compiled on the host keeps the target's
/// layout: each pointer member, function pointers, arrays of pointers and
/// pointers to pointers included, takes 4 bytes, while the pointers of the
/// function bodies stay the host's.
#[test]
fn a_32_bit_targets_structures_keep_its_pointer_size_on_the_host() {
    let code = "struct stream;\n\
        struct counts { unsigned short freq; unsigned short len; };\n\
        struct state {\n    \
            __attribute__((aligned(4))) struct stream *owner;\n    \
            unsigned char *window;\n    \
            uint32_t pending;\n    \
            int (*step)(struct state *s, int flush);\n    \
            char **names;\n    \
            char *labels[2];\n    \
            struct counts tree[2];\n    \
            uint32_t next; /* struct state * */\n\
        };\n\
        int32_t first(struct state *s) { unsigned char *w = s->window; return (int32_t)(uintptr_t)w; }\n";
    let narrowed = narrow_member_pointers(code);
    assert!(
        narrowed.contains("int32_t first(struct state *s) { unsigned char *w = s->window;"),
        "{narrowed}"
    );
    let scratch = scratch_dir("member-pointers");
    let source = scratch.join("layout.c");
    std::fs::write(
        &source,
        format!(
            "#include <stddef.h>\n#include <stdint.h>\n{narrowed}\
            _Static_assert(offsetof(struct state, window) == 4, \"window\");\n\
            _Static_assert(offsetof(struct state, pending) == 8, \"pending\");\n\
            _Static_assert(offsetof(struct state, step) == 12, \"step\");\n\
            _Static_assert(offsetof(struct state, names) == 16, \"names\");\n\
            _Static_assert(sizeof(*((struct state *)0)->names) == 4, \"name\");\n\
            _Static_assert(offsetof(struct state, labels) == 20, \"labels\");\n\
            _Static_assert(offsetof(struct state, tree) == 28, \"tree\");\n\
            _Static_assert(sizeof(struct state) == 40, \"size\");\n"
        ),
    )
    .unwrap();
    let checked = Command::new(compiler())
        .args(FLAGS)
        .args(target_flags(Isa::Arm32))
        .arg("-fsyntax-only")
        .arg(&source)
        .output()
        .unwrap();
    assert!(
        checked.status.success(),
        "{}",
        String::from_utf8_lossy(&checked.stderr)
    );
}
