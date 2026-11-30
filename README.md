# lean-token

An SPL Token program written in Lean 4, compiled to Solana sBPF v3 by
[`lean-svm`](https://github.com/aeyakovenko/lean-svm), with its behaviour proved in
Lean and checked against [`p-token`](https://github.com/solana-program/token) in
LiteSVM.

> **Status: early.** Only `Transfer` is implemented; every other instruction is
> rejected. Not audited. Do not deploy.

## Results

`Transfer` is run through 50 scenarios in LiteSVM against the `p-token` binary.
Both programs start from byte-identical accounts and must end with the same error,
or with the same lamports and data in every account. All 50 agree, with one
intended difference described below.

Three distinct accounts, the shape of nearly every transfer:

| Scenario | `lean-token` | `p-token` |
|---|---:|---:|
| Signed by the owner | **69 CU** | 76 CU |
| Signed by a delegate | **75 CU** | 83 CU |
| Wrapped SOL | **77 CU** | 83 CU |
| Signed by the owner while a delegate exists | **72 CU** | 81 CU |
| Zero amount | **85 CU** | 94 CU |

Other shapes go through a general account walk that is not tuned yet:

| Scenario | `lean-token` | `p-token` |
|---|---:|---:|
| Self-transfer | 136 CU | **124 CU** |
| An extra account is passed | 151 CU | **139 CU** |
| Authority is also the source or destination | 137–139 CU | **134 CU** |
| Multisig, 2 of 3 | 420 CU | **313 CU** |

Failing transfers cost 30–90 CU against 150–240 CU in `p-token`. Most of that gap
is `p-token` logging the error message, which `lean-token` does not do.

**Intended difference.** `lean-token` rejects a transfer that would push the
destination balance past `u64::MAX`. `p-token` lets it wrap, relying on the mint
supply to make such a state unreachable.

## What is proved

[`LeanToken/Proofs/Transfer.lean`](LeanToken/Proofs/Transfer.lean) proves, about
the program's entrypoint:

- **`entrypoint_plain`**: a plain transfer succeeds, moves `amount` from the source
  balance to the destination balance, and changes nothing else. The theorem states
  the resulting machine state exactly.
- **`entrypoint_plain_conserves`**: a plain transfer preserves the sum of the two
  balances as natural numbers.
- **`parseFrame_eq`**: recognizing the three-account shape never writes, never
  fails, and succeeds exactly when `Spec.FrameOk` holds.

A *plain* transfer (`Spec.Plain`) is a non-zero, covered amount between two
initialized token accounts of the same mint, signed by the source's owner, with
no delegate acting and no wrapped SOL.

Delegated, wrapped-SOL, multisig, self- and zero-amount transfers, and rejected
transfers, are not proved yet. They are covered by the differential scenarios only.

### Assumptions

- The theorems are about the Lean definitions under `lean-svm`'s machine model.
  That `lean-svm` compiles them faithfully to sBPF is assumed, not proved here.
- The Solana runtime rejects writes to accounts the program does not own.
  `Transfer` relies on this exactly as `p-token` does.
- `entrypoint_plain` depends on Lean's three standard axioms only.
  `entrypoint_plain_conserves` also inherits the `bv_decide` axioms of `lean-svm`'s
  memory lemmas, which trust Lean's compiled SAT-certificate checker.

## Layout

| Path | Contents |
|---|---|
| [`LeanToken/Layout.lean`](LeanToken/Layout.lean) | Record layouts and static input-buffer offsets |
| [`LeanToken/Core.lean`](LeanToken/Core.lean) | Error codes, field addressing, key comparison, walking serialized accounts |
| [`LeanToken/Authority.lean`](LeanToken/Authority.lean) | Signature and multisig approval |
| [`LeanToken/Transfer.lean`](LeanToken/Transfer.lean) | `Transfer` |
| [`LeanToken/Program.lean`](LeanToken/Program.lean) | General input parsing, dispatch, entrypoint |
| [`LeanToken/Proofs/Transfer.lean`](LeanToken/Proofs/Transfer.lean) | Specification and proofs |
| [`runner/`](runner) | LiteSVM differential test and CU benchmark against `p-token` |

## Build and check

Requires [`elan`](https://github.com/leanprover/elan) and Rust 1.97.1.

```sh
./scripts/check.sh
```

This checks every proof, compiles `build/lean_token.so`, and runs each scenario
against the `p-token` binary shipped with LiteSVM 0.18.2
(`runner/reference/pinocchio_token_program.so`).

## License

Apache-2.0. See [LICENSE](LICENSE).
