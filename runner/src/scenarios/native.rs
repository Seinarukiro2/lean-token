use {
    super::{
        mint_account, token_account, wallet, AccountSpec, Expect, Fixture, MultisigSetup, Owner,
        Scenario, RENT_SYSVAR_ID, SYSTEM_PROGRAM_ID,
    },
    crate::state::{rent_exempt, Mint, Multisig, RENT_EXEMPT_LAMPORTS},
    solana_address::Address,
    solana_instruction::account_meta::AccountMeta,
    solana_keypair::Keypair,
    solana_signer::Signer,
};

fn signers(signer: Option<&Keypair>) -> Vec<Keypair> {
    signer.map(Keypair::insecure_clone).into_iter().collect()
}

/// A wrapped-SOL account holding 1,000 lamports above its reserve.
fn wrapped() -> Fixture {
    Fixture::new().with(|f| {
        f.source.native = Some(RENT_EXEMPT_LAMPORTS);
        f.source.amount = 1_000;
    })
}

fn wrapped_account(fixture: &Fixture) -> (Address, AccountSpec) {
    token_account(fixture.source_address, &fixture.source, RENT_EXEMPT_LAMPORTS + 1_000)
}

pub fn sync_native() -> Vec<Scenario> {
    let case = |name, edit: fn(&mut Fixture)| {
        let fixture = wrapped().with(edit);
        Scenario {
            name,
            accounts: vec![wrapped_account(&fixture)],
            metas: vec![AccountMeta::new(fixture.source_address, false)],
            data: vec![17],
            signers: vec![],
            expect: Expect::Agree,
        }
    };
    let sysvar = || AccountMeta::new_readonly(RENT_SYSVAR_ID, false);
    vec![
        case("balance already in sync", |_| {}),
        case("lamports were added", |_| {}).edit(|s| s.accounts[0].1.lamports += 700),
        case("stale balance", |f| f.source.amount = 5),
        case("lamports below the reserve", |_| {})
            .edit(|s| s.accounts[0].1.lamports = RENT_EXEMPT_LAMPORTS - 1),
        case("not wrapped SOL", |f| f.source.native = None),
        case("frozen", |f| f.source.state = 2),
        case("uninitialized", |f| f.source.state = 0),
        case("account of another program", |_| {})
            .edit(|s| s.accounts[0].1.owner = Owner::Other(SYSTEM_PROGRAM_ID)),
        case("no accounts", |_| {}).edit(|s| s.metas.clear()),
        case("trailing data", |_| {}).edit(|s| s.data.push(1)),
        case("with the rent sysvar", |_| {}).edit(|s| {
            s.accounts[0].1.lamports += 700;
            s.metas.push(AccountMeta::new_readonly(RENT_SYSVAR_ID, false));
        }),
        case("another account in place of the sysvar", |_| {})
            .edit(|s| s.metas.push(AccountMeta::new_readonly(Address::new_unique(), false))),
        case("rent threshold of 2.0", |_| {}).with_threshold_two(),
        case("sysvar and one more account", |_| {}).edit(|s| {
            s.metas.push(AccountMeta::new_readonly(RENT_SYSVAR_ID, false));
            s.metas.push(AccountMeta::new_readonly(Address::new_unique(), false));
        })
        .edit(|s| s.metas[1] = sysvar()),
    ]
}

/// Instruction data: all of the balance, or `amount` of it.
fn unwrap_data(amount: Option<u64>) -> Vec<u8> {
    let mut data = vec![45];
    match amount {
        None => data.push(0),
        Some(amount) => {
            data.push(1);
            data.extend_from_slice(&amount.to_le_bytes());
        }
    }
    data
}

fn build_unwrap(
    name: &'static str,
    fixture: &Fixture,
    amount: Option<u64>,
    authority: Address,
    signer: Option<&Keypair>,
) -> Scenario {
    let recipient = Address::new_unique();
    Scenario {
        name,
        accounts: vec![wrapped_account(fixture), wallet(recipient)],
        metas: vec![
            AccountMeta::new(fixture.source_address, false),
            AccountMeta::new(recipient, false),
            AccountMeta::new_readonly(authority, signer.is_some()),
        ],
        data: unwrap_data(amount),
        signers: signers(signer),
        expect: Expect::Agree,
    }
}

pub fn unwrap_lamports() -> Vec<Scenario> {
    let [a, b, c] = [(); 3].map(|_| Keypair::new());
    let by_owner = |name, amount, edit: fn(&mut Fixture)| {
        let fixture = wrapped().with(edit);
        build_unwrap(name, &fixture, amount, fixture.owner.pubkey(), Some(&fixture.owner))
    };
    let by_delegate = |name, amount, allowance| {
        let mut fixture = wrapped();
        let delegate = fixture.delegate(allowance);
        build_unwrap(name, &fixture, amount, delegate.pubkey(), Some(&delegate))
    };
    vec![
        by_owner("entire balance", None, |_| {}),
        by_owner("part of the balance", Some(400), |_| {}),
        by_owner("exactly the balance", Some(1_000), |_| {}),
        by_owner("more than the balance", Some(1_001), |_| {}),
        by_owner("zero amount", Some(0), |_| {}),
        by_owner("entire balance of an empty account", None, |f| f.source.amount = 0),
        by_owner("not wrapped SOL", None, |f| f.source.native = None),
        by_owner("frozen", None, |f| f.source.state = 2),
        by_owner("uninitialized", None, |f| f.source.state = 0),
        by_owner("wrong owner", None, |f| f.source.owner = Address::new_unique()),
        {
            let fixture = wrapped();
            build_unwrap("missing signature", &fixture, None, fixture.owner.pubkey(), None)
        },
        by_delegate("delegate, within allowance", Some(400), 500),
        by_delegate("delegate, exact allowance", Some(400), 400),
        by_delegate("delegate, allowance exceeded", Some(400), 399),
        by_delegate("delegate, entire balance", None, 1_000),
        by_owner("into itself", Some(400), |_| {}).edit(|s| s.metas[1] = s.metas[0].clone()),
        by_owner("invalid amount tag", None, |_| {}).edit(|s| s.data[1] = 2),
        by_owner("amount tag without an amount", Some(400), |_| {}).edit(|s| s.data.truncate(6)),
        by_owner("no data", None, |_| {}).edit(|s| s.data.truncate(1)),
        by_owner("two accounts", None, |_| {}).edit(|s| {
            s.metas.pop();
            s.signers.clear();
        }),
        by_owner("zero amount, account of another program", Some(0), |_| {})
            .edit(|s| s.accounts[0].1.owner = Owner::Other(SYSTEM_PROGRAM_ID)),
        {
            let multisig = MultisigSetup::new(2, &[&a, &b, &c], &[(&a, true), (&b, true)]);
            let fixture = wrapped().with(|f| f.source.owner = multisig.address);
            build_unwrap("multisig 2 of 3", &fixture, None, multisig.address, None)
                .with_multisig(multisig)
        },
    ]
}

/// Withdraw from `source`, which holds 500 lamports above its reserve.
fn build_withdraw(
    name: &'static str,
    source: (Address, AccountSpec),
    authority: Address,
    signer: Option<&Keypair>,
) -> Scenario {
    let recipient = Address::new_unique();
    let mut source = source;
    source.1.lamports = rent_exempt(source.1.data.len()) + 500;
    Scenario {
        name,
        metas: vec![
            AccountMeta::new(source.0, false),
            AccountMeta::new(recipient, false),
            AccountMeta::new_readonly(authority, signer.is_some()),
        ],
        accounts: vec![source, wallet(recipient)],
        data: vec![38],
        signers: signers(signer),
        expect: Expect::Agree,
    }
}

pub fn withdraw_excess_lamports() -> Vec<Scenario> {
    let [a, b, c] = [(); 3].map(|_| Keypair::new());
    let from_account = |name, edit: fn(&mut Fixture)| {
        let fixture = Fixture::new().with(edit);
        build_withdraw(name, fixture.source_account(), fixture.owner.pubkey(), Some(&fixture.owner))
    };
    let from_mint = |name, edit: fn(&mut Fixture)| {
        let fixture = Fixture::new().with(edit);
        build_withdraw(
            name,
            fixture.mint_account(),
            fixture.mint_authority.pubkey(),
            Some(&fixture.mint_authority),
        )
    };
    // A mint without an authority withdraws as itself, so it must be able to sign.
    let ownerless_mint = |name, signs: bool| {
        let key = Keypair::new();
        let mint = Mint { authority: None, supply: 0, decimals: 6, initialized: 1, freeze_authority: None };
        let mut scenario = build_withdraw(
            name,
            mint_account(key.pubkey(), &mint),
            key.pubkey(),
            signs.then_some(&key),
        );
        scenario.metas[0].is_signer = signs;
        scenario
    };
    vec![
        from_account("from a token account", |_| {}),
        from_account("nothing above the reserve", |_| {})
            .edit(|s| s.accounts[0].1.lamports = RENT_EXEMPT_LAMPORTS),
        from_account("below the reserve", |_| {})
            .edit(|s| s.accounts[0].1.lamports = RENT_EXEMPT_LAMPORTS - 1),
        from_account("from a frozen token account", |f| f.source.state = 2),
        from_account("from an uninitialized token account", |f| f.source.state = 0),
        from_account("from wrapped SOL", |f| f.source.native = Some(RENT_EXEMPT_LAMPORTS)),
        from_account("wrong owner", |f| f.source.owner = Address::new_unique()),
        {
            let fixture = Fixture::new();
            build_withdraw("missing signature", fixture.source_account(), fixture.owner.pubkey(), None)
        },
        from_account("into itself", |_| {}).edit(|s| s.metas[1] = s.metas[0].clone()),
        from_account("two accounts", |_| {}).edit(|s| {
            s.metas.pop();
            s.signers.clear();
        }),
        from_account("account of another size", |_| {}).edit(|s| s.accounts[0].1.data.push(0)),
        from_account("rent threshold of 2.0", |_| {}).with_threshold_two(),
        from_mint("from a mint", |_| {}),
        from_mint("from an uninitialized mint", |f| f.mint.initialized = 0),
        {
            let fixture = Fixture::new();
            build_withdraw("from a mint, by its freeze authority", fixture.mint_account(), fixture.freeze_authority.pubkey(), Some(&fixture.freeze_authority))
        },
        ownerless_mint("from a mint without an authority, as itself", true),
        ownerless_mint("from a mint without an authority, unsigned", false),
        {
            let fixture = Fixture::new().with(|f| f.mint.authority = None);
            build_withdraw("from a mint without an authority, by another", fixture.mint_account(), fixture.owner.pubkey(), Some(&fixture.owner))
        },
        {
            let multisig = MultisigSetup::new(2, &[&a, &b, &c], &[(&a, true), (&c, true)]);
            let fixture = Fixture::new().with(|f| f.source.owner = multisig.address);
            build_withdraw("from a token account, multisig 2 of 3", fixture.source_account(), multisig.address, None)
                .with_multisig(multisig)
        },
        {
            // The multisig is both the source and the authority.
            let multisig = MultisigSetup::new(2, &[&a, &b, &c], &[(&a, true), (&b, true)]);
            let address = multisig.address;
            let mut scenario = build_withdraw("from a multisig", multisig.account(), address, None);
            scenario.accounts.remove(0);
            scenario = scenario.with_multisig(multisig);
            let last = scenario.accounts.len() - 1;
            scenario.accounts[last].1.lamports = rent_exempt(Multisig::LEN) + 500;
            scenario
        },
    ]
}
