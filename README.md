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

For thirteen instructions in their usual shape, the proofs state what the program's
entrypoint does with every input: the error it fails with, or the machine state it
leaves. Each `entrypoint_usual` says that the entrypoint returns exactly the
`Spec.outcome` defined beside it, and each `Spec.refusal` lists what is refused
before anything is written, in the order `spl-token` reports it.

**`Transfer`**, between two distinct token accounts, by an authority that signed and
is not a multisig ([`TransferUsual.lean`](LeanToken/Proofs/TransferUsual.lean),
[`TransferOutcome.lean`](LeanToken/Proofs/TransferOutcome.lean),
[`Transfer.lean`](LeanToken/Proofs/Transfer.lean)):

- `entrypoint_usual`: the transfer is refused, or paid for and settled. The delegate
  pays with its allowance and is removed once nothing is left of it. A destination
  balance that would wrap around is an overflow. A transfer of nothing writes no
  more, and requires that the program owns both accounts. Otherwise the amount
  moves between the balances, and for wrapped SOL so do the lamports behind it.
- `entrypoint_refused`: a refused transfer fails with exactly that error and writes
  nothing.
- `entrypoint_plain_conserves`: a transfer by the owner that succeeds preserves the
  sum of the two balances as natural numbers.

**`TransferChecked`**, between two distinct token accounts of the mint it names, by
an authority that signed and is not a multisig
([`TransferChecked.lean`](LeanToken/Proofs/TransferChecked.lean)):

- `entrypoint_usual_checked`: the same outcome as for `Transfer`, with one more
  refusal: the mint or its decimals are not as stated. It rests on `process_framed`,
  which says what a transfer does on accounts wherever in the input they are.

**`MintTo`** and **`MintToChecked`**, by an authority that signed and is not a
multisig ([`MintTo.lean`](LeanToken/Proofs/MintTo.lean)):

- `entrypoint_usual`: minting is refused, for the checked form also if the mint has
  other decimals than stated; or fails with an overflow, because the
  supply or the destination balance would wrap around; or, for an amount of zero,
  writes nothing and requires that the program owns both accounts; or adds the
  amount to the supply and to the balance.
- `entrypoint_usual_mints`: minting that succeeds adds the amount to the supply and
  to the destination balance as natural numbers.

**`Burn`** and **`BurnChecked`**, by an authority that signed and is not a multisig
([`Burn.lean`](LeanToken/Proofs/Burn.lean)):

- `entrypoint_usual`: burning is refused; or paid for, by the delegate with its
  allowance and by nobody if the account is ownerless, and then fails with an
  overflow if the amount exceeds the supply, or for an amount of zero writes no
  more and requires that the program owns both accounts, or takes the amount off
  the balance and off the supply.
- `entrypoint_usual_burns`: burning that succeeds, and that no delegate paid for,
  takes the amount off the supply and off the source balance as natural numbers.

**`Approve`**, **`ApproveChecked`**, **`Revoke`**, **`SetAuthority`**,
**`FreezeAccount`**, **`ThawAccount`** and **`CloseAccount`**, by an authority that
signed and is not a multisig ([`Approve.lean`](LeanToken/Proofs/Approve.lean),
[`Revoke.lean`](LeanToken/Proofs/Revoke.lean),
[`SetAuthority.lean`](LeanToken/Proofs/SetAuthority.lean),
[`ToggleState.lean`](LeanToken/Proofs/ToggleState.lean),
[`CloseAccount.lean`](LeanToken/Proofs/CloseAccount.lean)): an `entrypoint_usual`
each.

- An approval is refused, for the checked form also if the mint or its decimals are
  not as stated, or sets the delegate and its allowance, replacing any there were.
- Revoking is refused, or removes the delegate and its allowance. The delegate may
  revoke itself.
- Setting an authority is refused, or sets or clears it. A new owner inherits
  neither the delegation nor, for wrapped SOL, the close authority; an owner cannot
  be cleared; a mint or freeze authority, once cleared, cannot be set again.
- Freezing or thawing is refused, or changes the state of the account and nothing
  else.
- Closing is refused, or moves the lamports of the account to the destination and
  hands the account back to the system program: no owner, no lamports, no data. A
  frozen account can be closed; one that holds tokens cannot, unless they are
  wrapped SOL; an ownerless one can by anybody, into the incinerator.

Together `entrypoint_usual_mints` and `entrypoint_usual_burns` say that on these
paths the supply moves by exactly what the balance does: the gap between a mint's
supply and its tokens stays what it was.

### No approval, no write

The theorems above are about an authority that signed.
[`Unapproved.lean`](LeanToken/Proofs/Unapproved.lean) proves the converse for nine
instructions, with no condition on where the accounts are or what they hold: if the
authority has not approved, the instruction is refused, in the very state it began
in. Not approved means that it did not sign, or that `Authority.verdict` returned
an error for it.

- `process_unapproved` for `Transfer`, `MintTo`, `Burn`, `Approve`, `Revoke`,
  `SetAuthority`, `FreezeAccount` and `ThawAccount`, `CloseAccount` and
  `UnwrapLamports`, their checked forms included. For `Burn` and `CloseAccount` the
  account must not be ownerless: one that is can be burned from and closed by
  anybody.
- `verdict_of_account`: an authority that is not a multisig has approved exactly if
  it signed.
- `entrypoint_unsigned_burn`, `entrypoint_unsigned_close`
  ([`Unsigned.lean`](LeanToken/Proofs/Unsigned.lean)): the entrypoint refuses these
  two on three accounts whose authority did not sign, having written nothing.

- `verdict_multisig` ([`Multisig.lean`](LeanToken/Proofs/Multisig.lean)): a multisig
  approves only if enough of its registered keys signed. When its verdict is `0`
  there are at least as many distinct registered keys as it requires, each the key
  of an account that was passed and signed. `unapproved_of_few` is the converse
  the theorems above need: short of that, the multisig has not approved.

- `route_refused` ([`General.lean`](LeanToken/Proofs/General.lean)): the same on the
  general path, for whichever instruction a request names. The dispatch, given a
  table of accounts, asks for the verdict on the account where that instruction
  keeps its authority; when the verdict is an error the request is refused, having
  written nothing, inside a `Batch` or not. `refuses_unsigned` and `refuses_few`
  say when the verdict is one: for an ordinary account that did not sign, and for
  a multisig short of signers among the accounts that follow it.

- `tabulate_fills` ([`Table.lean`](LeanToken/Proofs/Table.lean)): the table the
  general path builds on the stack holds the accounts of the input, each
  duplicate resolved to the account it names, and nothing outside the table is
  written. `processGeneral_refused` follows: on any input of up to 255 accounts,
  the general path refuses an instruction whose authority is an ordinary account
  that did not sign, having written nothing outside that table.
- `processGeneral_batch_refused`: the same for the first instruction of a `Batch`,
  which also writes the eight bytes that frame that instruction's data.
  `Batch.run_first_refused` is the step of the loop it rests on.
- **`entrypoint_unsigned`** ([`Entry.lean`](LeanToken/Proofs/Entry.lean)): from the
  entrypoint itself, on any input of up to 255 accounts, an instruction whose
  authority is an ordinary account that did not sign is refused, having written
  nothing outside the stack. This holds for every instruction that has an authority
  and every shape of its accounts: two, three, four or more, duplicates included.
  Every inline path the entrypoint takes for a common shape is shown to need the
  authority's signature, so such an input falls through them all to the general
  path.

These theorems assume the input as the runtime lays it out: the stack below it, a
duplicate entry naming an earlier account, and, for a `Batch`, the accounts an
instruction reads lying before the data of the batch. They use `bv_decide` for the
arithmetic of addresses.

The proofs show that everything such an instruction does before it asks for the
approval only reads, and that the two loops which tally a multisig's signers keep
a true count. What is not proved: `Batch` from the entrypoint, and an instruction
after the first in a `Batch`, whose state the instructions before it may have
changed; a multisig authority from the entrypoint; and the other direction for a
multisig, that enough signers are always enough.

Where a delegate pays, the outcome describes the state after its payment by what
the instruction then reads from it. That this payment leaves balances, supply and
lamports alone, which are elsewhere in the accounts, is not proved yet; nor is
conservation for a delegate or for wrapped SOL.

Nothing else is proved: not the other fifteen instructions, and no other shape of
input: an account in two roles, a multisig, an unsigned authority, extra accounts,
`Batch`. Those are covered by the differential scenarios only.

### Assumptions

- The theorems are about the Lean definitions under `lean-svm`'s machine model.
  That `lean-svm` compiles them faithfully to sBPF is assumed, not proved here.
- The Solana runtime rejects writes to accounts the program does not own.
  The program relies on this exactly as `p-token` does.
- Every `entrypoint_usual`, `entrypoint_refused` and `process_unapproved` depends on
  Lean's three standard axioms only. `verdict_multisig` also uses `bv_decide`, for
  the arithmetic of the word it tallies signers in. The three theorems about natural numbers also inherit the
  `bv_decide` axioms, their own and those of `lean-svm`'s memory lemmas, which trust
  Lean's compiled SAT-certificate checker.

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
