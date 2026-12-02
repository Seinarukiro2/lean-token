# lean-token

A model of [`p-token`](https://github.com/solana-program/token), the SPL Token
program, written in Lean 4: the same instructions, accounts and errors, with its
behaviour proved in Lean. It is not a replacement for `p-token`. It is something to
state and prove properties of the token program against, and to test `p-token`
against.

The model runs: [`lean-svm`](https://github.com/aeyakovenko/lean-svm) compiles it to
Solana sBPF v3, and it is compared with the `p-token` binary in LiteSVM on fixed
scenarios and on random ones.

What ties the model to `p-token` is testing, not proof: the theorems below are about
the Lean program, and nothing here proves that `p-token`'s bytecode behaves the same.

> **Status: early.** All twenty-eight instructions are implemented. Not audited.
> The program is upgradeable: its author holds the upgrade authority until an audit,
> and can replace it. Do not put into it what you cannot lose.

## On mainnet

The model is deployed, to show that it runs under the real runtime, not to be
used as a token program: wallets, explorers and other programs know `p-token`'s
address, not this one.

Program [`LeanysVzERLw5qxQQW9VBFPTgJ5syVdECkvY55pbjK9`](https://explorer.solana.com/address/LeanysVzERLw5qxQQW9VBFPTgJ5syVdECkvY55pbjK9),
built from [`afcefdd`](https://github.com/Seinarukiro2/lean-token/tree/afcefdd239fd8b7a7e9db41a98af2e32c33a25c5):
`scripts/check.sh` there gives the same bytes (sha256 `89c8e794…5c9c`).
Upgrade authority is a [Squads vault](https://explorer.solana.com/address/CyZRsmyaZjxDaGVxTjP39M834Qn8fmcV6QwLk5ebApeU).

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
the input, and is mostly slower than `p-token`: multisig authorities, surplus
accounts, one account in two roles, and `Batch`.

| Scenario | `lean-token` | `p-token` |
|---|---:|---:|
| `Transfer` with an extra account | 182 CU | **139 CU** |
| `Transfer`, multisig 2 of 3 | 366 CU | **313 CU** |
| `Batch` of one `Transfer` | 234 CU | **200 CU** |
| `Batch` of eleven `Transfer`s | 2,046 CU | **1,965 CU** |

Of the 310 scenarios that succeed on their own, `lean-token` is cheaper in 256;
of the 320 that succeed inside a `Batch`, in 145.

**Intended difference.** `lean-token` rejects a transfer, mint or burn that would
wrap a balance or the supply around `u64`. `p-token` lets those wrap, relying on the
supply invariant to make such states unreachable.

### Random cases

`scripts/check.sh` also runs random instructions on random states through both
programs ([`runner/src/fuzz.rs`](runner/src/fuzz.rs)): four wallets, two mints, four
token accounts, a multisig and three empty accounts with random fields, and one
instruction with accounts of the kind each place expects most of the time and
anything else the rest of it. About 28% of the cases succeed. The cases follow from
a seed, 500,000 of them on each run.

In three million cases no instruction succeeded in one program and failed in the
other, and none succeeded in both with different accounts or return data. They
differ in which error they refuse with in one way: a wrapped-SOL account recorded
as holding more than its lamports, which no chain can reach. `lean-token` refuses
with `ArithmeticOverflow`; `p-token` subtracts unchecked and the runtime refuses
the result. About 5 cases in a million.

The random cases found one defect the scenarios had missed, since fixed: a
`Transfer` or `TransferChecked` from an uninitialized account to something that is
not a token account was refused for the destination, where `p-token` refuses it
for the source.

A case is one instruction. Sequences of instructions and `Batch` are not generated,
and balances stay below 2^61.

**Rent.** Only the exemption thresholds in use, 1.0 and 2.0, are supported.

**Compiler.** `lean-token` builds against a
[fork of `lean-svm`](https://github.com/Seinarukiro2/lean-svm/tree/sol-set-return-data)
that adds the `sol_get_rent_sysvar` and `sol_set_return_data` syscalls.

## What is proved

**Outcome.** For thirteen instructions in their usual shape (distinct accounts, an
authority that signed and is not a multisig), `entrypoint_usual`, or
`entrypoint_usual_checked` for the checked transfer and approval, states exactly
what the entrypoint does with every input: the error it fails with, in the order
`spl-token` reports it, or the state it leaves. These are `Transfer`,
`TransferChecked`, `MintTo`, `MintToChecked`, `Burn`, `BurnChecked`, `Approve`,
`ApproveChecked`, `Revoke`, `SetAuthority`, `FreezeAccount`, `ThawAccount` and
`CloseAccount`.

For the instructions that take one account, `entrypoint_one` states the same of
every input with one account, whatever the account is: `InitializeImmutableOwner`,
`GetAccountDataSize`, with the return data, and, on a stack with room for the rent
they ask for, `SyncNative` without the rent sysvar and `InitializeMint2`.
`entrypoint_two` does so for `InitializeMint` and `InitializeAccount3`, of every
input with two accounts of which the second is not a duplicate; `entrypoint_three`
for `InitializeAccount2` and `entrypoint_four` for `InitializeAccount`, of every
input with that many accounts, none a duplicate, whose last, the rent sysvar, did
not sign.

On top of that:

- a refused `Transfer` writes nothing (`entrypoint_refused`);
- a `Transfer` or `TransferChecked` that succeeds, by the owner or a delegate,
  with wrapped SOL or without, preserves the sum of the two balances and the sum
  of the two accounts' lamports (`entrypoint_usual_conserves`,
  `entrypoint_usual_checked_conserves`, in
  [`Conservation.lean`](LeanToken/Proofs/Conservation.lean));
- in the usual shape, `MintTo` and `Burn` move the supply by exactly what the
  balance moves, whoever authorized the burn (`entrypoint_usual_mints`,
  `entrypoint_usual_burns`).
  Charging a delegate's allowance touches neither balances, supply nor lamports
  (`spent_reads`).
- `CloseAccount`, `UnwrapLamports` and `WithdrawExcessLamports` create no
  lamports: what leaves one account arrives at the other, and a closed account is
  left with none (`entrypoint_usual_conserves` for `CloseAccount`, `process_conserves`
  for the other two, on any two accounts that are the same or apart).

**No approval, no write.** The converse holds for every input, not only the usual
shape:

- **`entrypoint_unapproved`** ([`Entry.lean`](LeanToken/Proofs/Entry.lean)): on any
  input of up to 255 accounts, an instruction whose authority has not approved is
  refused by the entrypoint, having written nothing outside the stack. Not approved
  means it did not sign and, if it is a multisig, fewer of its signers than it
  requires are accounts after it that signed. This covers every instruction with an
  authority and every shape of accounts, duplicates included, except burning from or
  closing an ownerless account, which needs no approval.
- **`entrypoint_batch_unapproved`**: in a `Batch`, an instruction whose authority has
  not approved, in the state the instructions before it left, fails the whole
  batch, and the runtime discards what the batch wrote.
- **`entrypoint_multisig`**: on any input whose instruction's authority is a
  multisig the program owns, with enough of its signers among the accounts after
  it and none of them there unsigned, the entrypoint serves the request from a table
  of the input's accounts and the verdict on the authority is `0`, what an
  authority that signed gets. No inline path takes a multisig, so this holds for
  every shape of input.
- **`Transfer.entrypoint_multisig`**
  ([`TransferGeneral.lean`](LeanToken/Proofs/TransferGeneral.lean)): a `Transfer`
  between two distinct accounts authorized by such a multisig, on any input, does
  exactly what `General.outcome` states: refused in the order `spl-token` reports,
  or paid for and settled, wrapped SOL included. `process_general` is that outcome
  for the general instance with any verdict, so it also covers an authority short of
  approval.
- **`Transfer.entrypoint_extra`**: the same for a `Transfer` with extra accounts, four
  or more, whose authority is an ordinary account: the verdict is `0` if it signed
  and a missing signature otherwise.
- `entrypoint_multisig_checked`, `entrypoint_extra_checked`: the same for
  `TransferChecked`, with the mint and decimals it states checked as on a frame.
- `MintTo.entrypoint_multisig`, `MintTo.entrypoint_extra`, `Burn.entrypoint_multisig`,
  `Burn.entrypoint_extra` ([`MintBurnGeneral.lean`](LeanToken/Proofs/MintBurnGeneral.lean)):
  the same for `MintTo` and `Burn` and their checked forms, whose general instances
  do exactly what `MintTo.General.outcome` and `Burn.General.outcome` state with any
  verdict.
- `verdict_multisig` and `verdict_enough`
  ([`Multisig.lean`](LeanToken/Proofs/Multisig.lean)): a multisig approves only if
  at least as many distinct registered keys as it requires belong to accounts that
  were passed and signed; and it does approve then, provided no account holding one
  of its keys was passed unsigned.

**Not proved.** The outcome of the other seven instructions, and of `SyncNative`
passed the rent sysvar; for the instructions
other than the two transfers, `MintTo` and `Burn`, of their unusual shapes (extra
accounts, a multisig, of which only that it counts as a signature); a transfer to
the source itself on the general path; an account in two roles; and `Batch`. These
are covered by the differential scenarios only.

**Assumptions.**

- That `lean-svm` compiles the Lean definitions faithfully to sBPF.
- That the runtime lays out the input as it does: the stack below it, each entry
  after the one before, a duplicate naming an earlier account; and that it rejects
  writes to accounts the program does not own, as `p-token` relies on too.
- The proofs use Lean's three standard axioms, plus `bv_decide` for address
  arithmetic, which trusts Lean's compiled SAT-certificate checker.

## Layout

| Path | Contents |
|---|---|
| [`LeanToken/Layout.lean`](LeanToken/Layout.lean) | Record layouts and static input-buffer offsets |
| [`LeanToken/Core.lean`](LeanToken/Core.lean) | Error codes, field addressing, key comparison |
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

This checks every proof, compiles `build/lean_token.so`, and runs each scenario and
500,000 random cases (`FUZZ_CASES` for another number) against the `p-token` binary
shipped with LiteSVM 0.18.2 (`runner/reference/pinocchio_token_program.so`).

## License

Apache-2.0. See [LICENSE](LICENSE).
