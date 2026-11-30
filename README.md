# lean-token

An SPL Token program written in Lean 4, compiled to Solana sBPF v3 by
[`lean-svm`](https://github.com/aeyakovenko/lean-svm), with its behaviour proved in
Lean and checked against [`p-token`](https://github.com/solana-program/token) in
LiteSVM.

> **Status: early.** Seven instructions are implemented: `Transfer`,
> `TransferChecked`, `MintTo`, `Burn`, `CloseAccount`, `InitializeMint2` and
> `InitializeAccount3`. Every other instruction is rejected. Not audited. Do not
> deploy.

## Results

The seven instructions are run through 171 scenarios in LiteSVM against the
`p-token` binary. Both programs start from byte-identical accounts and must end
with the same error, or with the same lamports and data in every account. All 171
agree, with the intended difference described below.

The usual shape of each instruction, with distinct accounts and one signer:

| Instruction | `lean-token` | `p-token` |
|---|---:|---:|
| `Transfer` | **67 CU** | 76 CU |
| `Transfer` by a delegate | **73 CU** | 83 CU |
| `Transfer` of wrapped SOL | **75 CU** | 83 CU |
| `TransferChecked` | **89 CU** | 105 CU |
| `TransferChecked` by a delegate | **95 CU** | 113 CU |
| `MintTo` | **89 CU** | 119 CU |
| `Burn` | **108 CU** | 123 CU |
| `Burn` by a delegate | **112 CU** | 128 CU |
| `CloseAccount` | **92 CU** | 118 CU |
| `InitializeMint2` | **181 CU** | 201 CU |
| `InitializeAccount3` | **221 CU** | 235 CU |

Unusual shapes go through a general account walk and are slower than `p-token`:

| Scenario | `lean-token` | `p-token` |
|---|---:|---:|
| `Transfer` to the same account | 164 CU | **124 CU** |
| `Transfer` with an extra account | 173 CU | **139 CU** |
| `Transfer`, authority is also the source | 185 CU | **134 CU** |
| `TransferChecked` with an extra account | 228 CU | **158 CU** |
| `Burn` from a system-owned account, unsigned | 160 CU | **107 CU** |
| `InitializeMint2` with an extra account | 230 CU | **209 CU** |
| `Transfer`, multisig 2 of 3 | 404 CU | **313 CU** |
| `MintTo`, multisig 2 of 3 | 376 CU | **282 CU** |

Rejected instructions mostly cost less than in `p-token`, but most of that gap is
`p-token` logging the error message, which `lean-token` does not do.

**Intended difference.** `lean-token` rejects an instruction that would wrap a
balance or the supply around `u64`: a transfer or mint into a balance near
`u64::MAX`, or a burn larger than the supply. `p-token` lets those wrap, relying on
the supply invariant to make such states unreachable.

**Rent.** The rent sysvar carries its exemption threshold as an `f64`. Only the two
values in use, 1.0 and 2.0, are supported; any other makes the initialize
instructions fail. Both are covered by scenarios.

**Compiler.** `lean-token` builds against a
[fork of `lean-svm`](https://github.com/Seinarukiro2/lean-svm/tree/sol-get-rent-sysvar)
that adds the `sol_get_rent_sysvar` syscall, one commit on top of upstream.

## What is proved

[`LeanToken/Proofs/Transfer.lean`](LeanToken/Proofs/Transfer.lean) proves, about
the program's entrypoint:

- **`entrypoint_plain`**: a plain transfer succeeds, moves `amount` from the source
  balance to the destination balance, and changes nothing else. The theorem states
  the resulting machine state exactly.
- **`entrypoint_plain_conserves`**: a plain transfer preserves the sum of the two
  balances as natural numbers.
- **`parseFrame_eq`**: recognizing the usual `Transfer` shape never writes, never
  fails, and succeeds exactly when `Spec.FrameOk` holds.

A *plain* transfer (`Spec.Plain`) is three accounts carrying a non-zero, covered
amount between two initialized token accounts of the same mint, signed by the
source's owner, with no delegate acting and no wrapped SOL.

Nothing else is proved yet: not the other six instructions, and not delegated,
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
