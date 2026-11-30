# lean-token

An SPL Token program written in Lean 4, compiled to Solana sBPF v3 by
[`lean-svm`](https://github.com/aeyakovenko/lean-svm), with its behaviour proved in
Lean and checked against [`p-token`](https://github.com/solana-program/token) in
LiteSVM.

> **Status: early.** Five instructions are implemented: `Transfer`,
> `TransferChecked`, `MintTo`, `Burn` and `CloseAccount`. Every other instruction
> is rejected. Not audited. Do not deploy.

## Results

The five instructions are run through 130 scenarios in LiteSVM against the
`p-token` binary. Both programs start from byte-identical accounts and must end
with the same error, or with the same lamports and data in every account. All 130
agree, with the intended difference described below.

The usual shape of each instruction, with distinct accounts and a single signer:

| Instruction | `lean-token` | `p-token` |
|---|---:|---:|
| `Transfer` | **69 CU** | 76 CU |
| `Transfer` by a delegate | **75 CU** | 83 CU |
| `Transfer` of wrapped SOL | **77 CU** | 83 CU |
| `TransferChecked` | **96 CU** | 105 CU |
| `TransferChecked` by a delegate | **102 CU** | 113 CU |
| `MintTo` | **100 CU** | 119 CU |
| `Burn` | **119 CU** | 123 CU |
| `Burn` by a delegate | **123 CU** | 128 CU |
| `CloseAccount` | **101 CU** | 118 CU |

Unusual shapes go through a general account walk that is not tuned yet:

| Scenario | `lean-token` | `p-token` |
|---|---:|---:|
| `Transfer` to the same account | 155 CU | **124 CU** |
| `Transfer` with an extra account | 168 CU | **139 CU** |
| `Transfer`, authority is also the source | 177 CU | **134 CU** |
| `TransferChecked` to the same account | 212 CU | **158 CU** |
| `Transfer`, multisig 2 of 3 | 438 CU | **313 CU** |
| `MintTo`, multisig 2 of 3 | 417 CU | **282 CU** |

Rejected instructions average 95 CU against 214 CU in `p-token`. Most of that gap
is `p-token` logging the error message, which `lean-token` does not do.

**Intended difference.** `lean-token` rejects an instruction that would wrap a
balance or the supply around `u64`: a transfer or mint into a balance near
`u64::MAX`, or a burn larger than the supply. `p-token` lets those wrap, relying on
the supply invariant to make such states unreachable.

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

Nothing else is proved yet: not the other four instructions, and not delegated,
wrapped-SOL, multisig, self- or zero-amount transfers, or rejected ones. Those are
covered by the differential scenarios only.

### Assumptions

- The theorems are about the Lean definitions under `lean-svm`'s machine model.
  That `lean-svm` compiles them faithfully to sBPF is assumed, not proved here.
- The Solana runtime rejects writes to accounts the program does not own.
  The program relies on this exactly as `p-token` does.
- `entrypoint_plain` depends on Lean's three standard axioms only.
  `entrypoint_plain_conserves` also inherits the `bv_decide` axioms of `lean-svm`'s
  memory lemmas, which trust Lean's compiled SAT-certificate checker.

## Layout

| Path | Contents |
|---|---|
| [`LeanToken/Layout.lean`](LeanToken/Layout.lean) | Record layouts and static input-buffer offsets |
| [`LeanToken/Core.lean`](LeanToken/Core.lean) | Error codes, field addressing, key comparison, walking serialized accounts |
| [`LeanToken/State.lean`](LeanToken/State.lean) | Checks on token accounts and mints |
| [`LeanToken/Authority.lean`](LeanToken/Authority.lean) | Signature, multisig and delegate approval |
| [`LeanToken/Instruction/`](LeanToken/Instruction) | One file per instruction |
| [`LeanToken/Program.lean`](LeanToken/Program.lean) | Input parsing, dispatch, entrypoint |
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
