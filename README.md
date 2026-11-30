# lean-token

An SPL Token program written in Lean 4, compiled to Solana sBPF v3 by
[`lean-svm`](https://github.com/aeyakovenko/lean-svm), with its behaviour proved in
Lean and checked against [`p-token`](https://github.com/solana-program/token) in
LiteSVM.

> **Status: early.** Twenty-four instructions are implemented. Four are not, and
> are rejected: `Batch`, `GetAccountDataSize`, `AmountToUiAmount` and
> `UiAmountToAmount`. Not audited. Do not deploy.

## Results

The instructions are run through 385 scenarios in LiteSVM against the `p-token`
binary. Both programs start from byte-identical accounts and must end with the
same error, or with the same lamports and data in every account. All 385 agree,
with the intended difference described below.

The usual shape of each instruction, with distinct accounts and one signer:

| Instruction | `lean-token` | `p-token` |
|---|---:|---:|
| `Transfer` | **67 CU** | 76 CU |
| `TransferChecked` | **89 CU** | 105 CU |
| `MintTo` | **87 CU** | 119 CU |
| `MintToChecked` | **94 CU** | 161 CU |
| `Burn` | **106 CU** | 123 CU |
| `BurnChecked` | **123 CU** | 126 CU |
| `Approve` | **73 CU** | 126 CU |
| `ApproveChecked` | **110 CU** | 163 CU |
| `Revoke` | **63 CU** | 108 CU |
| `SetAuthority`, account owner | **86 CU** | 123 CU |
| `FreezeAccount` | **81 CU** | 145 CU |
| `ThawAccount` | **82 CU** | 141 CU |
| `CloseAccount` | **87 CU** | 118 CU |
| `InitializeMint2` | **181 CU** | 201 CU |
| `InitializeAccount3` | **222 CU** | 235 CU |
| `InitializeMint` | **83 CU** | 87 CU |
| `InitializeAccount` | **141 CU** | 150 CU |
| `InitializeAccount2` | **161 CU** | 168 CU |
| `InitializeImmutableOwner` | **24 CU** | 38 CU |
| `SyncNative` | **188 CU** | 201 CU |
| `UnwrapLamports` | **105 CU** | 139 CU |
| `WithdrawExcessLamports` | **223 CU** | 274 CU |

Some less common shapes have a loop-free path of their own:

| Scenario | `lean-token` | `p-token` |
|---|---:|---:|
| `Transfer` to the same account | **73 CU** | 124 CU |
| `TransferChecked` to the same account | **108 CU** | 158 CU |
| `Burn` from a system-owned account, unsigned | **104 CU** | 107 CU |
| `CloseAccount` of a system-owned account, unsigned | **96 CU** | 118 CU |

Everything else goes through a general account walk and is slower than `p-token`:

| Scenario | `lean-token` | `p-token` |
|---|---:|---:|
| `Transfer` with an extra account | 171 CU | **139 CU** |
| `Transfer`, authority is also the source | 198 CU | **134 CU** |
| `TransferChecked` with an extra account | 226 CU | **158 CU** |
| `Transfer`, multisig 2 of 3 | 383 CU | **313 CU** |
| `MintTo`, multisig 2 of 3 | 355 CU | **282 CU** |
| `CloseAccount`, multisig 2 of 3 | 352 CU | **269 CU** |
| `InitializeMultisig2`, 2 of 3 | 342 CU | **304 CU** |
| `InitializeMultisig`, 2 of 3 | 259 CU | **189 CU** |

Of the 152 scenarios that succeed, `lean-token` is cheaper in 101 and dearer in 51:
every multisig scenario, both instructions that create a multisig, and inputs with
a surplus account or with one account in two roles.

Rejected instructions mostly cost less than in `p-token`, but most of that gap is
`p-token` logging the error message, which `lean-token` does not do.

**Intended difference.** `lean-token` rejects an instruction that would wrap a
balance or the supply around `u64`: a transfer or mint into a balance near
`u64::MAX`, or a burn larger than the supply. `p-token` lets those wrap, relying on
the supply invariant to make such states unreachable.

**Rent.** The rent sysvar carries its exemption threshold as an `f64`. Only the two
values in use, 1.0 and 2.0, are supported; any other makes the instructions that
need the rent-exempt minimum fail. Both are covered by scenarios.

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

Nothing else is proved yet: not the other twenty-three instructions, and not delegated,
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
