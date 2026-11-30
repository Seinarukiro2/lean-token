# lean-token

An SPL Token program written in Lean 4, compiled to Solana sBPF v3 by
[`lean-svm`](https://github.com/aeyakovenko/lean-svm), with its behaviour proved in
Lean and checked against [`p-token`](https://github.com/solana-program/token) in
LiteSVM.

> **Status: early.** All twenty-eight instructions are implemented. Not audited.
> Do not deploy.

## Results

The instructions are run through 1,411 scenarios in LiteSVM against the `p-token`
binary. Both programs start from byte-identical accounts and must end with the
same error, or with the same lamports and data in every account and the same
return data. All 1,411 agree, with the intended difference described below.

The usual shape of each instruction, with distinct accounts and one signer:

| Instruction | `lean-token` | `p-token` |
|---|---:|---:|
| `Transfer` | **62 CU** | 76 CU |
| `TransferChecked` | **86 CU** | 105 CU |
| `MintTo` | **80 CU** | 119 CU |
| `MintToChecked` | **86 CU** | 161 CU |
| `Burn` | **94 CU** | 123 CU |
| `BurnChecked` | **111 CU** | 126 CU |
| `Approve` | **67 CU** | 126 CU |
| `ApproveChecked` | **111 CU** | 163 CU |
| `Revoke` | **63 CU** | 108 CU |
| `SetAuthority`, account owner | **80 CU** | 123 CU |
| `FreezeAccount` | **74 CU** | 145 CU |
| `ThawAccount` | **75 CU** | 141 CU |
| `CloseAccount` | **83 CU** | 118 CU |
| `InitializeMint2` | **179 CU** | 201 CU |
| `InitializeAccount3` | **219 CU** | 235 CU |
| `InitializeMint` | **81 CU** | 87 CU |
| `InitializeAccount` | **143 CU** | 150 CU |
| `InitializeAccount2` | **150 CU** | 168 CU |
| `InitializeImmutableOwner` | **24 CU** | 38 CU |
| `SyncNative` | **186 CU** | 201 CU |
| `UnwrapLamports` | **90 CU** | 139 CU |
| `WithdrawExcessLamports` | **215 CU** | 274 CU |
| `GetAccountDataSize` | **161 CU** | 183 CU |
| `AmountToUiAmount`, 1234500 at 6 decimals | **321 CU** | 476 CU |
| `UiAmountToAmount`, `1.5` at 6 decimals | **400 CU** | 587 CU |

Some less common shapes have a loop-free path of their own:

| Scenario | `lean-token` | `p-token` |
|---|---:|---:|
| `Transfer` to the same account | **73 CU** | 124 CU |
| `TransferChecked` to the same account | **109 CU** | 158 CU |
| `Burn` from a system-owned account, unsigned | **96 CU** | 107 CU |
| `CloseAccount` of a system-owned account, unsigned | **89 CU** | 118 CU |

Everything else is served from a table of account addresses built in one walk of
the input, and is mostly slower than `p-token`. That includes `Batch`, which runs
each of its instructions that way:

| Scenario | `lean-token` | `p-token` |
|---|---:|---:|
| `Transfer` with an extra account | 182 CU | **139 CU** |
| `Transfer`, authority is also the source | 204 CU | **134 CU** |
| `TransferChecked` with an extra account | 218 CU | **158 CU** |
| `Transfer`, multisig 2 of 3 | 366 CU | **313 CU** |
| `MintTo`, multisig 2 of 3 | 356 CU | **282 CU** |
| `CloseAccount`, multisig 2 of 3 | 342 CU | **269 CU** |
| `InitializeMultisig2`, 2 of 3 | 314 CU | **304 CU** |
| `InitializeMultisig`, 2 of 3 | 212 CU | **189 CU** |
| `Batch` of one `Transfer` | 234 CU | **200 CU** |
| `Batch` of two `Transfer`s | 394 CU | **352 CU** |
| `Batch` of eleven `Transfer`s | 2,046 CU | **1,965 CU** |
| `Batch`: `InitializeMint2`, `InitializeAccount3`, `MintTo` | 724 CU | **689 CU** |

Of the scenarios, 685 are the others over again, each as the only instruction of a
`Batch`. Of the 310 that succeed on their own, `lean-token` is cheaper in 256 and
dearer in 54: every multisig scenario, both instructions that create a multisig,
and inputs with a surplus account or with one account in two roles. Of the 320
that succeed inside a `Batch`, it is cheaper in 145 and dearer in 175.

Rejected instructions mostly cost less than in `p-token`, but most of that gap is
`p-token` logging the error message, which `lean-token` does not do.

**Intended difference.** `lean-token` rejects an instruction that would wrap a
balance or the supply around `u64`: a transfer or mint into a balance near
`u64::MAX`, or a burn larger than the supply. `p-token` lets those wrap, relying on
the supply invariant to make such states unreachable.

**Rent.** The rent sysvar carries its exemption threshold as an `f64`. Only the two
values in use, 1.0 and 2.0, are supported; any other makes the instructions that
need the rent-exempt minimum fail. Both are covered by scenarios.

**Batch.** An instruction inside a batch is preceded by one byte for the length of
its data. `lean-token` writes that length, as the `u64` the runtime would have put
there, over the eight bytes before the data: bytes of the batch it has already
read. The data is then framed like any instruction's and served by the same code.

**Compiler.** `lean-token` builds against a
[fork of `lean-svm`](https://github.com/Seinarukiro2/lean-svm/tree/sol-set-return-data)
that adds the `sol_get_rent_sysvar` and `sol_set_return_data` syscalls, two commits
on top of upstream.

## What is proved

Three files prove what the program's entrypoint does with a `Transfer` in its usual
shape: three accounts, the source and the destination distinct token accounts,
and an authority that signed and is not a multisig (`Spec.FrameOk`).

[`LeanToken/Proofs/TransferUsual.lean`](LeanToken/Proofs/TransferUsual.lean):

- **`entrypoint_usual`**: for every such input the entrypoint returns exactly
  `Spec.outcome`, error or resulting machine state. `Spec.outcome` says that a
  transfer is refused, or else paid for and settled:
  - the delegate pays with its allowance, and is removed once nothing is left of
    it; the owner pays nothing;
  - a destination balance that would wrap around is an overflow;
  - a transfer of nothing writes no more, and requires that the program owns both
    accounts;
  - otherwise the amount moves between the balances, and for wrapped SOL so do the
    lamports behind it, unless a lamport balance would wrap around.

[`LeanToken/Proofs/TransferOutcome.lean`](LeanToken/Proofs/TransferOutcome.lean):

- **`entrypoint_refused`**: a transfer that `Spec.refusal` refuses fails with exactly
  that error and writes nothing. `Spec.refusal` gives the first of these, in the
  order `spl-token` reports them: the source or the destination is not an
  initialized token account, or is frozen; the source holds less than the amount;
  the mints differ; the authority is the delegate and its allowance is too small;
  the authority is neither the delegate nor the owner.
- **`entrypoint_by_owner`**: the same outcome spelled out for the owner, tokens that
  are not wrapped SOL and a non-zero amount: refused, an overflow with nothing
  written, or the amount moved and nothing else changed.

[`LeanToken/Proofs/Transfer.lean`](LeanToken/Proofs/Transfer.lean):

- **`entrypoint_plain_conserves`**: a transfer by the owner that succeeds preserves
  the sum of the two balances as natural numbers.
- **`parseFrame_eq`**: recognizing the usual shape never writes, never fails, and
  succeeds exactly when `Spec.FrameOk` holds.

`Spec.outcome` describes the state after the delegate has paid by what the
transfer then reads from it. That those writes leave the balances and the lamports
alone, which are elsewhere in the two accounts, is not proved yet; nor is
conservation for a delegate or for wrapped SOL.

Nothing else is proved: not the other twenty-seven instructions, and no other shape
of input to `Transfer`: a transfer to the source itself, a multisig, an unsigned
authority, extra accounts. Those are covered by the differential scenarios only.

### Assumptions

- The theorems are about the Lean definitions under `lean-svm`'s machine model.
  That `lean-svm` compiles them faithfully to sBPF is assumed, not proved here.
- The Solana runtime rejects writes to accounts the program does not own.
  The program relies on this exactly as `p-token` does.
- `entrypoint_usual`, `entrypoint_refused` and `entrypoint_by_owner` depend on Lean's
  three standard axioms only. `entrypoint_plain_conserves` also inherits the
  `bv_decide` axioms of `lean-svm`'s memory lemmas, which trust Lean's compiled
  SAT-certificate checker.

## Layout

| Path | Contents |
|---|---|
| [`LeanToken/Layout.lean`](LeanToken/Layout.lean) | Record layouts and static input-buffer offsets |
| [`LeanToken/Core.lean`](LeanToken/Core.lean) | Error codes, field addressing, key comparison, walking serialized accounts |
| [`LeanToken/State.lean`](LeanToken/State.lean) | Checks on token accounts and mints |
| [`LeanToken/Authority.lean`](LeanToken/Authority.lean) | Signature, multisig and delegate approval |
| [`LeanToken/Instruction/`](LeanToken/Instruction) | The instructions, a file for each or for a few akin |
| [`LeanToken/Dispatch.lean`](LeanToken/Dispatch.lean) | The general instance of every instruction, and `Batch` |
| [`LeanToken/Program.lean`](LeanToken/Program.lean) | The entrypoint and the common shapes it runs inline |
| [`LeanToken/Proofs/`](LeanToken/Proofs) | Specifications and proofs |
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
