# What explorers show of the program

Three things an explorer reads from the chain about a program. Each is written by the program's
upgrade authority, with its own keypair, once the program is deployed. None of them changes the program.

[`scripts/deploy.sh`](../scripts/deploy.sh) deploys the program and writes the first two; the
commands are here to change them later.

`<PROGRAM>` is lean-token's address, `<WALLET>` the keypair file of its upgrade authority.

## The IDL

[`idl.json`](idl.json) names the instructions and their arguments, so that an explorer shows
"Lean Token: Transfer Checked" and the amount instead of an unknown program and its bytes. It is the
IDL of SPL Token (from [solana-program/token](https://github.com/solana-program/token), Apache-2.0)
under this program's address: the instructions and the account layouts are the same.

The address in the file must be the program's own, or explorers ignore it.

```sh
npx @solana-program/program-metadata@latest write idl <PROGRAM> metadata/idl.json --keypair <WALLET>
npx @solana-program/program-metadata@latest fetch idl <PROGRAM>      # what is there now
```

## security.txt

[`security.json`](security.json): where the source is and how to report a vulnerability.

```sh
npx @solana-program/program-metadata@latest write security <PROGRAM> metadata/security.json --keypair <WALLET>
```

## The verified build

[solana-verify](https://github.com/Ellipsis-Labs/solana-verifiable-build), behind the "verified" mark,
builds the program from this repository in a Docker image and compares it with the chain. It builds
through `cargo build-sbf`, so [`verify/`](../verify) gives it a name for the program and an image in
which that command checks every proof and compiles the Lean program. The build is reproducible: CI on
Linux and a build on macOS give the same bytes.

`.github/workflows/verify-image.yml` publishes the image and prints its digest, `<DIGEST>` below.
`<COMMIT>` is the commit the deployed program was built from.

```sh
solana-verify verify-from-repo --program-id <PROGRAM> https://github.com/Seinarukiro2/lean-token \
  --commit-hash <COMMIT> --library-name lean_token --workspace-path verify \
  --base-image ghcr.io/seinarukiro2/lean-token-verify@sha256:<DIGEST>
```

Run by the upgrade authority, it also records the verification on chain, which is what explorers read.
