//! Random instructions on random states, run through `lean-token` and `p-token`,
//! which must agree on the error, or on every account and the return data.
//!
//! A state is a handful of wallets, two mints, four token accounts, a multisig and
//! three empty accounts; an instruction is one of the program's, with accounts of
//! the kind each place expects most of the time and anything else the rest of it.
//! The balances of a mint never exceed its supply: `lean-token` refuses a state
//! where they do, which no chain can reach, and `p-token` does not.
//!
//! Everything follows from the seed, so a run can be repeated.

use {
    crate::state::{rent_exempt, Mint, Multisig, TokenAccount},
    litesvm::LiteSVM,
    solana_account::Account,
    solana_address::{address, Address},
    solana_instruction::{account_meta::AccountMeta, Instruction},
    solana_keypair::Keypair,
    solana_message::Message,
    solana_signer::Signer,
    solana_transaction::Transaction,
};

const NATIVE_MINT: Address = address!("So11111111111111111111111111111111111111112");
const RENT_SYSVAR: Address = address!("SysvarRent111111111111111111111111111111111");
const SYSTEM: Address = address!("11111111111111111111111111111111");
const OTHER_PROGRAM: Address = address!("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb");

/// splitmix64.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E3779B97F4A7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    /// True `percent` times in a hundred.
    fn chance(&mut self, percent: u64) -> bool {
        self.next() % 100 < percent
    }
    fn bytes(&mut self) -> [u8; 32] {
        let mut out = [0u8; 32];
        for chunk in out.chunks_mut(8) {
            chunk.copy_from_slice(&self.next().to_le_bytes());
        }
        out
    }
    fn address(&mut self) -> Address {
        Address::new_from_array(self.bytes())
    }
    fn pick<T: Copy>(&mut self, of: &[T]) -> T {
        of[self.below(of.len())]
    }
    /// An amount: often small, sometimes large, never past 2^61.
    fn amount(&mut self) -> u64 {
        match self.below(6) {
            0 => 0,
            1 => 1,
            2 | 3 => self.next() % 2_000,
            4 => self.next() % (1 << 40),
            _ => self.next() % (1 << 61),
        }
    }
}

/// Who owns an account: the program under test, or a fixed program.
#[derive(Clone, Copy, PartialEq)]
enum Owner {
    Program,
    Fixed(Address),
}

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Wallet,
    Mint,
    Token,
    Multisig,
    Empty,
    Rent,
}

struct Entry {
    address: Address,
    kind: Kind,
    owner: Owner,
    lamports: u64,
    data: Vec<u8>,
}

struct Case {
    entries: Vec<Entry>,
    metas: Vec<AccountMeta>,
    data: Vec<u8>,
    signers: Vec<usize>,
}

/// The kinds of account an instruction expects, in order, and which it writes.
/// `T` a token account, `M` a mint, `A` an authority, `W` any wallet, `R` the rent
/// sysvar, `t` `m` `g` an empty account the size of a token account, mint, multisig.
fn shape(discriminator: u8) -> (&'static str, &'static str) {
    match discriminator {
        0 => ("mR", "w-"),
        1 => ("tMWR", "w---"),
        2 => ("gR", "w-"),
        3 => ("TTA", "ww-"),
        4 => ("TWA", "w--"),
        5 => ("TA", "w-"),
        6 => ("TA", "w-"),
        7 | 14 => ("MTA", "ww-"),
        8 | 15 => ("TMA", "ww-"),
        9 => ("TWA", "ww-"),
        10 | 11 => ("TMA", "w--"),
        12 => ("TMTA", "w-w-"),
        13 => ("TMWA", "w---"),
        16 => ("tMR", "w--"),
        17 | 22 => ("T", "w"),
        18 => ("tM", "w-"),
        19 => ("g", "w"),
        20 => ("m", "w"),
        21 | 23 | 24 => ("M", "-"),
        38 => ("TWA", "ww-"),
        45 => ("TWA", "ww-"),
        _ => ("TTA", "ww-"),
    }
}

const DISCRIMINATORS: [u8; 27] = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 38, 45,
];

const TEXTS: [&str; 14] = [
    "1", "0", "1.5", "0.000001", "", ".", "abc", "+1", "18446744073709551615", "18446744073709551616",
    "1.1.1", "007.100", "+.5", "1e3",
];

/// The address of the state's `n`th account: the same in every case, so that the
/// chain under test holds a dozen accounts however many cases run.
fn place(n: u8) -> Address {
    Address::new_from_array([0xA0 + n; 32])
}

fn state(rng: &mut Rng, wallets: &[Keypair]) -> Vec<Entry> {
    let mut entries = Vec::new();
    for wallet in wallets {
        entries.push(Entry {
            address: wallet.pubkey(),
            kind: Kind::Wallet,
            owner: Owner::Fixed(SYSTEM),
            lamports: 1_000_000_000,
            data: Vec::new(),
        });
    }
    let keys: Vec<Address> = wallets.iter().map(|w| w.pubkey()).collect();
    let multisig = place(0);
    let authorities: Vec<Address> = keys.iter().copied().chain([multisig]).collect();
    let maybe = |rng: &mut Rng, of: &[Address], percent| rng.chance(percent).then(|| rng.pick(of));

    let mints = [place(1), if rng.chance(25) { NATIVE_MINT } else { place(2) }];
    // The token accounts first, so that each mint's supply covers its balances.
    let mut balances = [0u64; 2];
    let mut tokens = Vec::new();
    for slot in 0..4 {
        let which = if rng.chance(70) { 0 } else { 1 };
        let amount = rng.amount();
        let native = (mints[which] == NATIVE_MINT).then(|| rent_exempt(TokenAccount::LEN));
        let account = TokenAccount {
            mint: if rng.chance(95) { mints[which] } else { rng.address() },
            owner: rng.pick(&authorities),
            amount,
            delegate: maybe(rng, &authorities, 30),
            state: if rng.chance(85) { 1 } else { rng.below(4) as u8 },
            native,
            delegated_amount: if rng.chance(50) { rng.amount() } else { 0 },
            close_authority: maybe(rng, &authorities, 20),
        };
        balances[which] += amount;
        let lamports = match native {
            // A wrapped account holds its balance in lamports, most of the time exactly.
            Some(reserve) if rng.chance(85) => reserve + amount,
            Some(reserve) => reserve + rng.amount(),
            None if rng.chance(95) => rent_exempt(TokenAccount::LEN),
            None => rng.next() % rent_exempt(TokenAccount::LEN),
        };
        let owner = if rng.chance(95) { Owner::Program } else { Owner::Fixed(OTHER_PROGRAM) };
        tokens.push(Entry { address: place(3 + slot), kind: Kind::Token, owner, lamports, data: account.pack() });
    }
    for (which, address) in mints.into_iter().enumerate() {
        let supply = match rng.below(4) {
            0 => balances[which],
            1 => balances[which] + rng.amount(),
            2 => u64::MAX - rng.next() % 3,
            _ => balances[which] + rng.next() % 1_000,
        };
        let mint = Mint {
            authority: maybe(rng, &authorities, 85),
            supply,
            decimals: if rng.chance(80) { rng.below(10) as u8 } else { rng.next() as u8 },
            initialized: if rng.chance(92) { 1 } else { rng.below(3) as u8 },
            freeze_authority: maybe(rng, &authorities, 50),
        };
        entries.push(Entry {
            address,
            kind: Kind::Mint,
            owner: if rng.chance(96) { Owner::Program } else { Owner::Fixed(OTHER_PROGRAM) },
            lamports: rent_exempt(Mint::LEN),
            data: mint.pack(),
        });
    }
    entries.extend(tokens);

    let count = 1 + rng.below(4);
    let members: Vec<Address> = (0..count).map(|_| rng.pick(&keys)).collect();
    entries.push(Entry {
        address: multisig,
        kind: Kind::Multisig,
        owner: Owner::Program,
        lamports: rent_exempt(Multisig::LEN),
        data: Multisig {
            required: if rng.chance(90) { 1 + rng.below(count) as u8 } else { rng.below(13) as u8 },
            signers: members,
            initialized: if rng.chance(92) { 1 } else { 0 },
        }
        .pack(),
    });
    for (slot, len) in [TokenAccount::LEN, Mint::LEN, Multisig::LEN].into_iter().enumerate() {
        entries.push(Entry {
            address: place(7 + slot as u8),
            kind: Kind::Empty,
            owner: Owner::Program,
            lamports: if rng.chance(85) { rent_exempt(len) } else { rng.next() % rent_exempt(len) },
            data: vec![0; if rng.chance(92) { len } else { rng.below(400) }],
        });
    }
    entries.push(Entry { address: RENT_SYSVAR, kind: Kind::Rent, owner: Owner::Program, lamports: 0, data: Vec::new() });
    entries
}

fn instruction_data(rng: &mut Rng, discriminator: u8, authorities: &[Address]) -> Vec<u8> {
    let mut data = vec![discriminator];
    let option = |rng: &mut Rng, data: &mut Vec<u8>| {
        let tag = if rng.chance(95) { rng.below(2) as u8 } else { rng.next() as u8 };
        data.push(tag);
        if tag != 0 || rng.chance(30) {
            data.extend_from_slice(rng.pick(authorities).as_ref());
        }
    };
    match discriminator {
        0 | 20 => {
            data.push(if rng.chance(80) { rng.below(10) as u8 } else { rng.next() as u8 });
            data.extend_from_slice(rng.pick(authorities).as_ref());
            option(rng, &mut data);
        }
        2 | 19 => data.push(if rng.chance(90) { 1 + rng.below(3) as u8 } else { rng.below(14) as u8 }),
        3 | 4 | 7 | 8 | 23 | 38 | 45 => data.extend_from_slice(&rng.amount().to_le_bytes()),
        6 => {
            data.push(if rng.chance(92) { rng.below(4) as u8 } else { rng.next() as u8 });
            option(rng, &mut data);
        }
        12..=15 => {
            data.extend_from_slice(&rng.amount().to_le_bytes());
            data.push(if rng.chance(85) { rng.below(10) as u8 } else { rng.next() as u8 });
        }
        16 | 18 => data.extend_from_slice(rng.pick(authorities).as_ref()),
        24 => data.extend_from_slice(rng.pick(&TEXTS).as_bytes()),
        _ => {}
    }
    // Now and then data of the wrong length, or noise.
    match rng.below(40) {
        0 => data.truncate(rng.below(data.len() + 1)),
        1 => data.push(rng.next() as u8),
        2 => {
            let at = rng.below(data.len());
            data[at] = rng.next() as u8;
        }
        _ => {}
    }
    data
}

fn case(rng: &mut Rng, wallets: &[Keypair]) -> Case {
    let entries = state(rng, wallets);
    let keys: Vec<Address> = wallets.iter().map(|w| w.pubkey()).collect();
    let of = |kind: Kind| -> Vec<usize> {
        entries.iter().enumerate().filter(|(_, e)| e.kind == kind).map(|(i, _)| i).collect()
    };
    let (wallets_at, mints, tokens, multisig, empty, rent) =
        (of(Kind::Wallet), of(Kind::Mint), of(Kind::Token), of(Kind::Multisig)[0], of(Kind::Empty), of(Kind::Rent)[0]);
    let authorities: Vec<Address> = keys.iter().copied().chain([entries[multisig].address]).collect();

    let discriminator = if rng.chance(98) { rng.pick(&DISCRIMINATORS) } else { rng.next() as u8 };
    let (kinds, writes) = shape(discriminator);
    let mut places: Vec<(usize, bool, bool)> = Vec::new();
    let mut authority = None;
    for (kind, write) in kinds.chars().zip(writes.chars()) {
        let mut at = match kind {
            'T' => rng.pick(&tokens),
            'M' => rng.pick(&mints),
            'W' => rng.pick(&wallets_at),
            'R' => rent,
            't' => empty[0],
            'm' => empty[1],
            'g' => empty[2],
            // The authority the account before it names, most of the time.
            _ => {
                let named = places.first().and_then(|&(first, _, _)| {
                    let data = &entries[first].data;
                    let field = match (entries[first].kind, discriminator) {
                        (Kind::Token, _) if data.len() >= 64 => Some(&data[32..64]),
                        (Kind::Mint, _) if data.len() >= 36 => Some(&data[4..36]),
                        _ => None,
                    }?;
                    entries.iter().position(|e| e.address.as_ref() == field)
                });
                match named {
                    Some(at) if rng.chance(75) => at,
                    _ if rng.chance(15) => multisig,
                    _ => rng.pick(&wallets_at),
                }
            }
        };
        if rng.chance(6) {
            at = rng.below(entries.len());
        }
        let is_authority = kind == 'A';
        if is_authority {
            authority = Some(at);
        }
        let signs = entries[at].kind == Kind::Wallet && rng.chance(if is_authority { 88 } else { 8 });
        let writable = (write == 'w') != rng.chance(4);
        places.push((at, signs, writable));
    }
    // The signers of a multisig follow it; the two that initialize one take its members.
    let members = match (authority, discriminator) {
        (Some(at), _) if at == multisig => 1 + rng.below(4),
        (_, 2 | 19) => 1 + rng.below(4),
        _ if rng.chance(8) => 1 + rng.below(3),
        _ => 0,
    };
    for _ in 0..members {
        places.push((rng.pick(&wallets_at), rng.chance(85), false));
    }
    match rng.below(30) {
        0 if !places.is_empty() => {
            places.pop();
        }
        1 if !places.is_empty() => {
            let at = rng.below(places.len());
            places.remove(at);
        }
        2 if !places.is_empty() => {
            let (from, to) = (rng.below(places.len()), rng.below(places.len()));
            places[to].0 = places[from].0;
        }
        _ => {}
    }

    // Only a wallet has a key to sign with, whatever the shuffling above left.
    for place in places.iter_mut() {
        place.1 &= entries[place.0].kind == Kind::Wallet;
    }
    let metas = places
        .iter()
        .map(|&(at, signs, writable)| AccountMeta { pubkey: entries[at].address, is_signer: signs, is_writable: writable })
        .collect();
    let mut signers: Vec<usize> = places
        .iter()
        .filter(|&&(_, signs, _)| signs)
        .map(|&(at, _, _)| wallets.iter().position(|w| w.pubkey() == entries[at].address).unwrap())
        .collect();
    signers.sort();
    signers.dedup();
    let data = instruction_data(rng, discriminator, &authorities);
    Case { entries, metas, data, signers }
}

#[derive(PartialEq, Debug)]
struct Outcome {
    error: Option<String>,
    /// Lamports, data, and whether the program under test still owns it.
    accounts: Vec<(u64, Vec<u8>, bool)>,
    return_data: Vec<u8>,
}

struct Side {
    svm: LiteSVM,
    program: Address,
    payer: Keypair,
}

impl Side {
    fn new(program: Address, elf: &[u8]) -> Side {
        let mut svm = LiteSVM::new().with_sigverify(false).with_blockhash_check(false).with_transaction_history(0);
        svm.add_program(program, elf).expect("load program");
        let payer = Keypair::new();
        svm.airdrop(&payer.pubkey(), 900_000_000_000_000).unwrap();
        Side { svm, program, payer }
    }

    fn run(&mut self, case: &Case, wallets: &[Keypair]) -> Outcome {
        for entry in &case.entries {
            if entry.kind == Kind::Rent {
                continue;
            }
            let owner = match entry.owner {
                Owner::Program => self.program,
                Owner::Fixed(owner) => owner,
            };
            let account = Account { lamports: entry.lamports, data: entry.data.clone(), owner, ..Default::default() };
            self.svm.set_account(entry.address, account).unwrap();
        }
        if !case.entries.iter().any(|entry| entry.address == NATIVE_MINT) {
            self.svm.set_account(NATIVE_MINT, Account::default()).unwrap();
        }
        if !case.entries.iter().any(|entry| entry.address == place(2)) {
            self.svm.set_account(place(2), Account::default()).unwrap();
        }
        let ix = Instruction { program_id: self.program, accounts: case.metas.clone(), data: case.data.clone() };
        let mut signers = vec![&self.payer];
        signers.extend(case.signers.iter().map(|&at| &wallets[at]));
        let message = Message::new(&[ix], Some(&self.payer.pubkey()));
        let tx = Transaction::new(&signers, message, self.svm.latest_blockhash());
        let (error, return_data) = match self.svm.send_transaction(tx) {
            Ok(meta) => (None, meta.return_data.data),
            Err(failed) => (Some(format!("{:?}", failed.err)), failed.meta.return_data.data),
        };
        let accounts = case
            .entries
            .iter()
            .filter(|entry| entry.kind != Kind::Rent)
            .map(|entry| {
                let account = self.svm.get_account(&entry.address).unwrap_or_default();
                (account.lamports, account.data, account.owner == self.program)
            })
            .collect();
        Outcome { error, accounts, return_data }
    }
}

fn describe(case: &Case, ours: &Outcome, reference: &Outcome) {
    let name = |address: &Address| {
        case.entries.iter().position(|e| &e.address == address).map_or("?".to_string(), |at| format!("#{at}"))
    };
    println!("  data {:?}", case.data);
    for meta in &case.metas {
        println!(
            "  account {}{}{}",
            name(&meta.pubkey),
            if meta.is_signer { " signer" } else { "" },
            if meta.is_writable { " writable" } else { "" }
        );
    }
    for (at, entry) in case.entries.iter().enumerate() {
        let kind = match entry.kind {
            Kind::Wallet => "wallet",
            Kind::Mint => "mint",
            Kind::Token => "token",
            Kind::Multisig => "multisig",
            Kind::Empty => "empty",
            Kind::Rent => "rent",
        };
        let owned = if entry.owner == Owner::Program { "" } else { " (not the program's)" };
        println!("  #{at} {kind}{owned} {} lamports {}", entry.lamports, hex(&entry.data));
    }
    println!("  lean-token: {:?}, returns {:?}", ours.error.as_deref().unwrap_or("ok"), ours.return_data);
    println!("  p-token:    {:?}, returns {:?}", reference.error.as_deref().unwrap_or("ok"), reference.return_data);
    for (at, (a, b)) in ours.accounts.iter().zip(&reference.accounts).enumerate() {
        if a != b {
            println!("  #{at} lean-token: {} lamports, owned {}, {}", a.0, a.2, hex(&a.1));
            println!("  #{at} p-token:    {} lamports, owned {}, {}", b.0, b.2, hex(&b.1));
        }
    }
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// The one way the programs are known to differ: a wrapped-SOL account recorded as
/// holding more than its lamports, which no chain can reach. Both refuse:
/// `lean-token` itself, while `p-token` subtracts and the runtime refuses the result.
fn known(ours: &Outcome, reference: &Outcome) -> bool {
    let (Some(ours), Some(reference)) = (ours.error.as_deref(), reference.error.as_deref()) else {
        return false;
    };
    ours.ends_with("ArithmeticOverflow)")
        && ["UnbalancedInstruction)", "ReadonlyLamportChange)", "ExternalAccountDataModified)"]
            .iter()
            .any(|error| reference.ends_with(error))
}

/// `count` cases from `seed`. Returns how many the two programs disagree on, beyond
/// the differences that are known.
pub fn run(count: u64, seed: u64, show: u64, only: Option<&str>, lean_token: (Address, &[u8]), p_token: (Address, &[u8])) -> u64 {
    let mut ours = Side::new(lean_token.0, lean_token.1);
    let mut reference = Side::new(p_token.0, p_token.1);
    let (mut differ, mut expected, mut succeeded) = (0u64, 0u64, 0u64);
    let mut by_error: std::collections::BTreeMap<String, u64> = Default::default();
    let mut classes: std::collections::BTreeMap<String, u64> = Default::default();
    let mut shown = 0;
    let wallets: Vec<Keypair> = (1..=4u8).map(|n| Keypair::new_from_array([n; 32])).collect();
    for index in 0..count {
        let mut rng = Rng(seed ^ index.wrapping_mul(0xD1B54A32D192ED03));
        let case = case(&mut rng, &wallets);
        let a = ours.run(&case, &wallets);
        let b = reference.run(&case, &wallets);
        match &b.error {
            None => succeeded += 1,
            Some(error) => *by_error.entry(error.clone()).or_default() += 1,
        }
        if a != b {
            let discriminator = case.data.first().copied().unwrap_or(0);
            let known = known(&a, &b);
            if known {
                expected += 1;
            } else {
                differ += 1;
            }
            let class = format!(
                "{}instruction {:>3}: lean-token {}, p-token {}",
                if known { "known, " } else { "" },
                discriminator,
                a.error.as_deref().unwrap_or("ok"),
                b.error.as_deref().unwrap_or("ok")
            );
            *classes.entry(class.clone()).or_default() += 1;
            if shown < show && only.map_or(true, |only| class.contains(only)) {
                shown += 1;
                println!("\ncase {index} of seed {seed}, instruction {}:", case.data.first().copied().unwrap_or(0));
                describe(&case, &a, &b);
            }
        }
        if (index + 1) % 100_000 == 0 {
            eprintln!("{} cases, {differ} differ", index + 1);
        }
    }
    println!(
        "\n{count} cases from seed {seed}: {succeeded} succeed in p-token, {expected} differ as known, {differ} otherwise"
    );
    for (class, times) in classes {
        println!("  {times:>9}  {class}");
    }
    for (error, times) in by_error {
        println!("  {times:>9}  {error}");
    }
    differ
}
