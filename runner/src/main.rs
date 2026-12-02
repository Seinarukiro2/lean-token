//! Runs every scenario through `lean-token` and `p-token` in LiteSVM from the same
//! starting state and requires the same error, or the same resulting accounts and
//! return data.

mod fuzz;
mod scenarios;
mod state;

use {
    litesvm::LiteSVM,
    scenarios::{Expect, Owner, Scenario},
    solana_account::Account,
    solana_address::{address, Address},
    solana_instruction::Instruction,
    solana_keypair::Keypair,
    solana_message::Message,
    solana_signer::Signer,
    solana_transaction::Transaction,
    std::path::Path,
};

const P_TOKEN_ID: Address = address!("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
const LEAN_TOKEN_ID: Address = address!("LeanToken1111111111111111111111111111111111");

#[derive(PartialEq)]
struct Outcome {
    error: Option<String>,
    accounts: Vec<(u64, Vec<u8>)>,
    return_data: Vec<u8>,
}

fn run(scenario: &Scenario, program_id: Address, elf: &[u8]) -> (Outcome, u64) {
    let mut svm = LiteSVM::new();
    svm.add_program(program_id, elf).expect("load program");

    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 1_000_000_000).unwrap();

    for (address, spec) in &scenario.accounts {
        let owner = match spec.owner {
            Owner::Program => program_id,
            Owner::Other(owner) => owner,
        };
        svm.set_account(
            *address,
            Account { lamports: spec.lamports, data: spec.data.clone(), owner, ..Default::default() },
        )
        .unwrap();
    }

    let ix = Instruction {
        program_id,
        accounts: scenario.metas.clone(),
        data: scenario.data.clone(),
    };
    let mut signers = vec![&payer];
    signers.extend(scenario.signers.iter());
    let message = Message::new(&[ix], Some(&payer.pubkey()));
    let tx = Transaction::new(&signers, message, svm.latest_blockhash());

    let (error, meta) = match svm.send_transaction(tx) {
        Ok(meta) => (None, meta),
        Err(failed) => (Some(format!("{:?}", failed.err)), failed.meta),
    };
    let accounts = scenario
        .accounts
        .iter()
        .map(|(address, _)| {
            let account = svm.get_account(address).unwrap_or_default();
            (account.lamports, account.data)
        })
        .collect();
    (Outcome { error, accounts, return_data: meta.return_data.data }, meta.compute_units_consumed)
}

fn main() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let read = |path: &str| std::fs::read(root.join(path)).unwrap_or_else(|e| panic!("{path}: {e}"));
    let lean_token = read("../build/lean_token.so");
    let p_token = read("reference/pinocchio_token_program.so");

    // `fuzz <count> [seed]`: random cases instead of the scenarios.
    let args: Vec<String> = std::env::args().collect();
    if args.get(1).map(String::as_str) == Some("fuzz") {
        let count = args.get(2).and_then(|n| n.parse().ok()).unwrap_or(100_000);
        let seed = args.get(3).and_then(|n| n.parse().ok()).unwrap_or(1);
        let show = args.get(4).and_then(|n| n.parse().ok()).unwrap_or(3);
        let only = args.get(5).map(String::as_str);
        let differ = fuzz::run(count, seed, show, only, (LEAN_TOKEN_ID, &lean_token), (P_TOKEN_ID, &p_token));
        std::process::exit(if differ > 0 { 1 } else { 0 });
    }

    let mut unexpected = 0;
    for (group, scenarios) in scenarios::all() {
        println!("\n{:<44} {:>10} {:>10}  outcome", group, "lean-token", "p-token");
        for scenario in scenarios {
            let (ours, our_units) = run(&scenario, LEAN_TOKEN_ID, &lean_token);
            let (reference, reference_units) = run(&scenario, P_TOKEN_ID, &p_token);

            let pass = match scenario.expect {
                Expect::Agree => ours == reference,
                Expect::Stricter => ours.error.is_some() && reference.error.is_none(),
            };
            if !pass {
                unexpected += 1;
            }
            let outcome = match (&ours.error, pass) {
                (_, false) => format!(
                    "UNEXPECTED: ours {:?}, p-token {:?}",
                    ours.error.as_deref().unwrap_or("ok"),
                    reference.error.as_deref().unwrap_or("ok"),
                ),
                (None, true) => "ok".to_string(),
                (Some(error), true) => error.clone(),
            };
            println!(
                "  {:<42} {:>7} CU {:>7} CU  {}",
                scenario.name, our_units, reference_units, outcome
            );
        }
    }

    if unexpected > 0 {
        eprintln!("{unexpected} scenario(s) deviate from the expected outcome");
        std::process::exit(1);
    }
}
