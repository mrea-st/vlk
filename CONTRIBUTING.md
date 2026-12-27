# Contributing

Issues and pull requests are welcome. For a wrong or unreadable decompilation, an issue with the
input file, or how to build it, and the function's address is the most useful report.

Before sending a change:

```bash
cargo fmt --all
cargo clippy --workspace --all-targets --features validate -- -D warnings
cargo test --workspace
```

[Architecture](docs/ARCHITECTURE.md) describes how vlk is built, [Testing](docs/TESTING.md) the test
suite and its binaries, and [SMT checks](docs/SMT_RULES.md) the proofs of the rewrites.
