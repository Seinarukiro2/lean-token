use {
    super::{
        amount_data, approve, checked_data, close_account, initialize_account, initialize_mint,
        mint_to, query, transfer, transfer_checked, wallet, AccountSpec, Expect, Owner,
        Scenario, SYSTEM_PROGRAM_ID,
    },
    crate::state::{rent_exempt, Mint, TokenAccount},
    solana_address::Address,
    solana_instruction::account_meta::AccountMeta,
    solana_keypair::Keypair,
    solana_signer::Signer,
};

/// The data of a batch: after the discriminator, each instruction as the number of
/// its accounts, the length of its data and the data.
fn pack(parts: &[(usize, &[u8])]) -> Vec<u8> {
    let mut data = vec![255];
    for (accounts, part) in parts {
        data.push(*accounts as u8);
        data.push(part.len() as u8);
        data.extend_from_slice(part);
    }
    data
}

/// One batch running `parts` in order, each on its own accounts.
fn batch(name: impl Into<String>, parts: Vec<Scenario>) -> Scenario {
    let mut scenario = Scenario {
        name: Box::leak(name.into().into_boxed_str()),
        accounts: vec![],
        metas: vec![],
        data: pack(&parts.iter().map(|p| (p.metas.len(), &p.data[..])).collect::<Vec<_>>()),
        signers: vec![],
        expect: Expect::Agree,
    };
    for part in parts {
        if part.expect == Expect::Stricter {
            scenario.expect = Expect::Stricter;
        }
        for account in part.accounts {
            if !scenario.accounts.iter().any(|(address, _)| *address == account.0) {
                scenario.accounts.push(account);
            }
        }
        scenario.metas.extend(part.metas);
        for signer in part.signers {
            if !scenario.signers.iter().any(|s| s.pubkey() == signer.pubkey()) {
                scenario.signers.push(signer);
            }
        }
    }
    scenario
}

/// The same instruction on the same accounts, with other data.
fn again(part: &Scenario, data: Vec<u8>) -> Scenario {
    Scenario {
        name: part.name,
        accounts: vec![],
        metas: part.metas.clone(),
        data,
        signers: part.signers.iter().map(Keypair::insecure_clone).collect(),
        expect: Expect::Agree,
    }
}

fn pick(scenarios: Vec<Scenario>, name: &str) -> Scenario {
    scenarios
        .into_iter()
        .find(|s| s.name == name)
        .unwrap_or_else(|| panic!("no scenario named {name:?}"))
}

fn fits(scenario: &Scenario) -> bool {
    scenario.data.len() <= 255 && scenario.metas.len() <= 255
}

/// Every scenario of every other instruction, alone in a batch.
pub fn wrapped(groups: Vec<(&'static str, Vec<Scenario>)>) -> Vec<Scenario> {
    let mut scenarios = Vec::new();
    for (group, parts) in groups {
        for part in parts.into_iter().filter(fits) {
            scenarios.push(batch(format!("{group}: {}", part.name), vec![part]));
        }
    }
    scenarios
}

/// A mint and a token account still to be initialized, and the data to do it.
struct Fresh {
    mint: Address,
    account: Address,
    authority: Keypair,
    owner: Address,
}

impl Fresh {
    fn new() -> Self {
        Self {
            mint: Address::new_unique(),
            account: Address::new_unique(),
            authority: Keypair::new(),
            owner: Address::new_unique(),
        }
    }

    fn blank(address: Address, len: usize) -> (Address, AccountSpec) {
        (address, AccountSpec { lamports: rent_exempt(len), data: vec![0; len], owner: Owner::Program })
    }

    fn part(&self, metas: Vec<AccountMeta>, data: Vec<u8>, signs: bool) -> Scenario {
        Scenario {
            name: "",
            accounts: vec![
                Self::blank(self.mint, Mint::LEN),
                Self::blank(self.account, TokenAccount::LEN),
                wallet(self.authority.pubkey()),
            ],
            metas,
            data,
            signers: if signs { vec![self.authority.insecure_clone()] } else { vec![] },
            expect: Expect::Agree,
        }
    }

    fn initialize_mint(&self) -> Scenario {
        let mut data = vec![20, 6];
        data.extend_from_slice(self.authority.pubkey().as_ref());
        data.push(0);
        self.part(vec![AccountMeta::new(self.mint, false)], data, false)
    }

    fn initialize_account(&self) -> Scenario {
        let mut data = vec![18];
        data.extend_from_slice(self.owner.as_ref());
        self.part(
            vec![AccountMeta::new(self.account, false), AccountMeta::new_readonly(self.mint, false)],
            data,
            false,
        )
    }

    fn mint_to(&self, amount: u64) -> Scenario {
        self.part(
            vec![
                AccountMeta::new(self.mint, false),
                AccountMeta::new(self.account, false),
                AccountMeta::new_readonly(self.authority.pubkey(), true),
            ],
            amount_data(7, amount),
            true,
        )
    }
}

pub fn all() -> Vec<Scenario> {
    let transfer = |name: &str| pick(transfer::all(), name);
    let plain = || transfer("transfer");
    let raw = |name: &'static str, data: Vec<u8>| {
        let mut scenario = plain();
        scenario.name = name;
        scenario.data = data;
        scenario
    };
    let transfer_data = amount_data(3, 10);
    let fresh = Fresh::new();
    let other = Fresh::new();
    let mut scenarios = vec![
        batch("two transfers on separate accounts", vec![plain(), plain()]),
        {
            let first = plain();
            let second = again(&first, amount_data(3, 20));
            let third = again(&first, amount_data(3, 30));
            batch("three transfers on the same accounts", vec![first, second, third])
        },
        {
            let first = plain();
            let mut back = again(&first, amount_data(3, 1));
            back.metas.swap(0, 1);
            batch("a transfer and one back", vec![first, back])
        },
        {
            let first = plain();
            let mut parts = (0..10).map(|i| again(&first, amount_data(3, i))).collect::<Vec<_>>();
            parts.insert(0, first);
            batch("eleven transfers on the same accounts", parts)
        },
        {
            let first = plain();
            let second = again(&first, amount_data(3, 1_000_000));
            batch("the second transfer overdraws", vec![first, second])
        },
        batch(
            "initialize a mint, an account, and mint to it",
            vec![fresh.initialize_mint(), fresh.initialize_account(), fresh.mint_to(500)],
        ),
        batch(
            "mint to an account before it is initialized",
            vec![other.initialize_mint(), other.mint_to(500), other.initialize_account()],
        ),
        batch(
            "a transfer, a checked transfer and a mint",
            vec![plain(), pick(transfer_checked::all(), "transfer"), pick(mint_to::all(), "mint")],
        ),
        batch(
            "approve, then the delegate transfers",
            vec![pick(approve::approve(), "approve"), transfer("delegate, partial allowance")],
        ),
        batch(
            "close an account, then transfer",
            vec![pick(close_account::all(), "close"), plain()],
        ),
        batch(
            "a transfer between two queries",
            vec![
                pick(query::get_account_data_size(), "get the size"),
                plain(),
                pick(query::amount_to_ui_amount(), "1234500 with 6 decimals"),
            ],
        ),
        batch(
            "a multisig transfer after a transfer",
            vec![plain(), transfer("multisig 2 of 3")],
        ),
        batch(
            "initialize two mints",
            vec![pick(initialize_mint::all(), "initialize"), pick(initialize_mint::all(), "initialize")],
        ),
        batch(
            "initialize an account twice",
            {
                let first = pick(initialize_account::all(), "initialize");
                let second = again(&first, first.data.clone());
                vec![first, second]
            },
        ),
        batch("a batch inside a batch", vec![raw("", pack(&[(3, &transfer_data)]))]),
        batch("an unknown instruction", vec![raw("", vec![100])]),
        batch("an unknown instruction after a transfer", vec![plain(), raw("", vec![100])]),
        raw("no instructions", vec![255]),
        raw("half a header", vec![255, 3]),
        raw("an instruction without data", vec![255, 3, 0]),
        raw("data cut short", {
            let mut data = pack(&[(3, &transfer_data)]);
            data.pop();
            data
        }),
        raw("one byte after the last instruction", {
            let mut data = pack(&[(3, &transfer_data)]);
            data.push(3);
            data
        }),
        raw("a header without data after the last instruction", {
            let mut data = pack(&[(3, &transfer_data)]);
            data.extend([0, 0]);
            data
        }),
        raw("more accounts asked for than given", pack(&[(4, &transfer_data)])),
        raw("the second instruction runs out of accounts", pack(&[(2, &[9]), (2, &transfer_data)])),
        raw("fewer accounts taken than the transfer needs", pack(&[(2, &transfer_data)])),
        raw("one account for a transfer", pack(&[(1, &transfer_data)])),
        raw("no accounts for a transfer", pack(&[(0, &transfer_data)])),
        raw("no accounts for an approval", pack(&[(0, &amount_data(4, 1))])),
        raw("two accounts for a checked transfer", pack(&[(2, &checked_data(12, 1, 6))])),
        raw("a transfer without an amount, one account", pack(&[(1, &[3])])),
        raw("accounts left over", pack(&[(1, &[22])])),
    ];
    // Inside a batch an instruction is refused accounts of another program even
    // where, alone, it would only read them.
    let foreign = |name: &'static str, index: usize, data: Vec<u8>| {
        let mut part = plain();
        part.data = data;
        part.accounts[index].1.owner = Owner::Other(SYSTEM_PROGRAM_ID);
        batch(name, vec![part])
    };
    scenarios.extend([
        foreign("a transfer of nothing from an account of another program", 0, amount_data(3, 0)),
        foreign("a transfer of nothing to an account of another program", 1, amount_data(3, 0)),
        foreign("a transfer from an account of another program", 0, amount_data(3, 10)),
        foreign("an approval on an account of another program", 0, amount_data(4, 10)),
        foreign("a revocation on an account of another program", 0, vec![5]),
        foreign("closing an account of another program", 0, vec![9]),
    ]);
    {
        let mut part = pick(transfer_checked::all(), "transfer");
        part.accounts[1].1.owner = Owner::Other(SYSTEM_PROGRAM_ID);
        scenarios.push(batch("a checked transfer to an account of another program", vec![part]));
    }
    scenarios
}
