#!/usr/bin/env bash
# Check every proof, compile the program to sBPF, and run it against p-token.
set -euo pipefail
cd "$(dirname "$0")/.."

lake build
mkdir -p build
lake exe lean-svm build LeanToken.Program LeanToken.entrypoint -o build/lean_token.so
# Run from `runner/` so its pinned Rust toolchain applies.
(cd runner && cargo run --release)
