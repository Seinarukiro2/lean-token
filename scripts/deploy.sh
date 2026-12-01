#!/bin/sh
# Deploys lean-token and writes its IDL and security.txt. Creates no token.
# Run it yourself: it spends SOL from your wallet. About 0.53 SOL of rent for the program (it comes
# back if the program is closed) and about 0.03 SOL for the two records. While the program uploads,
# the same rent again is held in a buffer and then returned, so have about 1.2 SOL in the wallet.
#
#   WALLET=~/.config/solana/id.json PROGRAM_KEY=/path/to/program-keypair.json scripts/deploy.sh
#
# URL is the cluster (mainnet-beta unless given; localhost for a local validator), RPC its node if not
# the public one. The wallet pays and becomes the upgrade authority. PROGRAM_KEY is the keypair whose
# address the program gets; it is needed for the first deploy only and gives no rights afterwards.
# NEW_AUTHORITY, if given, is the address the upgrade authority is handed to at the end, a Squads
# vault for one: the wallet then has no say over the program, and nothing checks that anyone holds
# the key to that address, so copy it, do not type it.
# The program is built here from the commit, so what is deployed is what the commit gives. A step that
# is already done is skipped, so the script can be run again after a failure: an upload that broke
# off goes on from its buffer, whose key is kept in build/ until the deploy is through.
set -eu
URL=${URL:-mainnet-beta}
WALLET=${WALLET:-$HOME/.config/solana/id.json}
PROGRAM_KEY=${PROGRAM_KEY:-../lean-amm/keys/mainnet/programs/lean-token.json}
SOLANA=${SOLANA:-solana}
abs() { echo "$(cd "$(dirname "$1")" && pwd)/$(basename "$1")"; }
[ -f "$WALLET" ] || { echo "no wallet keypair at $WALLET: set WALLET"; exit 1; }
WALLET=$(abs "$WALLET")
cd "$(dirname "$0")/.."
[ -f "$PROGRAM_KEY" ] || { echo "no program keypair at $PROGRAM_KEY: set PROGRAM_KEY"; exit 1; }
PROGRAM_KEY=$(abs "$PROGRAM_KEY")
SO=build/lean_token.so
NEW_AUTHORITY=${NEW_AUTHORITY:-}
MAINNET=5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d
case "$URL" in
  mainnet-beta) RPC=${RPC:-https://api.mainnet-beta.solana.com} ;;
  localhost) RPC=${RPC:-http://127.0.0.1:8899} ;;
  *) RPC=${RPC:-https://api.$URL.solana.com} ;;
esac
case "$($SOLANA --version)" in
  "solana-cli 4."*|"solana-cli 5."*) ;;
  *) echo "the Solana CLI must be 4.x or later (SOLANA=/path/to/solana): $($SOLANA --version)"; exit 1 ;;
esac

PROGRAM=$(solana-keygen pubkey "$PROGRAM_KEY")
AUTHORITY=$(solana-keygen pubkey "$WALLET")
grep -q "\"publicKey\": *\"$PROGRAM\"" metadata/idl.json ||
  { echo "metadata/idl.json is for another address than $PROGRAM"; exit 1; }
git diff --quiet HEAD -- LeanToken LeanToken.lean lakefile.toml lake-manifest.json lean-toolchain ||
  { echo "the program's source differs from the last commit: commit it first, so the deploy has a commit"; exit 1; }
GENESIS=$($SOLANA genesis-hash --url "$RPC")
if [ "$URL" = mainnet-beta ] && [ "$GENESIS" != $MAINNET ]; then echo "$RPC is not mainnet"; exit 1; fi

# Every proof is checked and the program compiled from what is committed.
lake build
mkdir -p build
lake exe lean-svm build LeanToken.Program LeanToken.entrypoint -o "$SO"
HASH=$(shasum -a 256 "$SO" | cut -d' ' -f1)

echo "cluster    $URL ($RPC)"
echo "program    $PROGRAM"
echo "authority  $AUTHORITY, $($SOLANA balance --keypair "$WALLET" --url "$RPC")"
echo "commit     $(git rev-parse HEAD)"
echo "sha256     $HASH ($(wc -c < "$SO" | tr -d ' ') bytes)"
[ -z "$NEW_AUTHORITY" ] || echo "then to    $NEW_AUTHORITY, for good"
if [ "$GENESIS" = $MAINNET ]; then
  printf "This is mainnet. Type the program's address to go on: "
  read -r answer
  [ "$answer" = "$PROGRAM" ] || { echo "not the address, nothing done"; exit 1; }
fi

if $SOLANA program show "$PROGRAM" --url "$RPC" >/dev/null 2>&1; then
  echo "the program is deployed already"
else
  BUFFER=build/deploy-buffer.json
  [ -f $BUFFER ] || solana-keygen new --no-bip39-passphrase --silent --outfile $BUFFER >/dev/null
  $SOLANA program deploy "$SO" --program-id "$PROGRAM_KEY" --buffer $BUFFER --keypair "$WALLET" --url "$RPC" \
    --with-compute-unit-price "${PRIORITY:-50000}" --max-sign-attempts 30 --use-rpc
  rm -f $BUFFER
fi

# What is on chain is what was built: the program's bytes, without the room after them.
DUMP=$(mktemp)
$SOLANA program dump "$PROGRAM" "$DUMP" --url "$RPC" >/dev/null
ONCHAIN=$(head -c "$(wc -c < "$SO" | tr -d ' ')" "$DUMP" | shasum -a 256 | cut -d' ' -f1)
rm -f "$DUMP"
[ "$ONCHAIN" = "$HASH" ] || { echo "on chain is $ONCHAIN, not what was built"; exit 1; }
echo "on chain   the same bytes"

# The tool that writes the records signs with the wallet: its version and everything it depends on
# are those of metadata/package-lock.json.
npm ci --prefix metadata --ignore-scripts --silent
metadata() { metadata/node_modules/.bin/program-metadata "$@" --rpc "$RPC"; }
record() { # <seed> <file>
  if metadata fetch "$1" "$PROGRAM" >/dev/null 2>&1; then
    echo "$1: written already"
  else
    metadata write "$1" "$PROGRAM" "$2" --keypair "$WALLET"
  fi
}
record idl metadata/idl.json
# security.txt names the commit the deployed program was built from.
SECURITY=$(mktemp)
python3 -c 'import json,sys; d=json.load(open(sys.argv[1])); d["source_revision"]=sys.argv[2]; json.dump(d,sys.stdout,indent=2)' \
  metadata/security.json "$(git rev-parse HEAD)" > "$SECURITY"
record security "$SECURITY"
rm -f "$SECURITY"

# The records are written by the upgrade authority, so the handover comes last.
authority() { $SOLANA program show "$PROGRAM" --url "$RPC" | sed -n 's/^Authority: //p'; }
if [ -n "$NEW_AUTHORITY" ] && [ "$(authority)" != "$NEW_AUTHORITY" ]; then
  $SOLANA program set-upgrade-authority "$PROGRAM" --new-upgrade-authority "$NEW_AUTHORITY" \
    --skip-new-upgrade-authority-signer-check --keypair "$WALLET" --url "$RPC"
  [ "$(authority)" = "$NEW_AUTHORITY" ] || { echo "the authority is $(authority), not $NEW_AUTHORITY"; exit 1; }
fi

$SOLANA program show "$PROGRAM" --url "$RPC"
