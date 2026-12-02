#!/usr/bin/env bash
# Check every proof, compile the program to sBPF, and run it against p-token: the
# scenarios, then FUZZ_CASES random cases (500,000 unless given).
set -euo pipefail
cd "$(dirname "$0")/.."

lake build
mkdir -p build
lake exe lean-svm build LeanToken.Program LeanToken.entrypoint -o build/lean_token.so
# Run from `runner/` so its pinned Rust toolchain applies: every scenario, then
# random instructions on random states, the same ones each time.
(cd runner && cargo run --release && cargo run --release -- fuzz "${FUZZ_CASES:-500000}" 1)
