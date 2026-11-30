use {
    super::{AccountSpec, Expect, Owner, Scenario, RENT_SYSVAR_ID, SYSTEM_PROGRAM_ID},
    crate::state::{rent_exempt, Mint},
    solana_address::Address,
    solana_instruction::account_meta::AccountMeta,
};

const MINIMUM: u64 = rent_exempt(Mint::LEN);

fn data(decimals: u8, authority: Address, freeze_authority: Option<Address>) -> Vec<u8> {
    let mut data = vec![20, decimals];
    data.extend_from_slice(authority.as_ref());
    match freeze_authority {
        None => data.push(0),
        Some(freeze_authority) => {
            data.push(1);
            data.extend_from_slice(freeze_authority.as_ref());
        }
    }
    data
}

/// An empty, rent-exempt mint account initialized with 6 decimals.
fn build(name: &'static str, freeze_authority: Option<Address>) -> Scenario {
    let mint = Address::new_unique();
    Scenario {
        name,
        accounts: vec![(
            mint,
            AccountSpec { lamports: MINIMUM, data: vec![0; Mint::LEN], owner: Owner::Program },
        )],
        metas: vec![AccountMeta::new(mint, false)],
        data: data(6, Address::new_unique(), freeze_authority),
        signers: vec![],
        expect: Expect::Agree,
    }
}

fn plain(name: &'static str) -> Scenario {
    build(name, None)
}

pub fn all() -> Vec<Scenario> {
    let extra = || AccountMeta::new_readonly(Address::new_unique(), false);
    vec![
        plain("initialize"),
        build("with a freeze authority", Some(Address::new_unique())),
        plain("already initialized").edit(|s| s.accounts[0].1.data[45] = 1),
        plain("invalid initialized flag").edit(|s| s.accounts[0].1.data[45] = 2),
        plain("one lamport short of rent exempt").edit(|s| s.accounts[0].1.lamports = MINIMUM - 1),
        plain("half the rent-exempt minimum").edit(|s| s.accounts[0].1.lamports = MINIMUM / 2),
        plain("rent threshold of 2.0").with_threshold_two(),
        plain("rent threshold of 2.0, one lamport short")
            .with_threshold_two()
            .edit(|s| s.accounts[0].1.lamports = MINIMUM - 1),
        plain("no lamports").edit(|s| s.accounts[0].1.lamports = 0),
        plain("account too long").edit(|s| {
            s.accounts[0].1.data.push(0);
            s.accounts[0].1.lamports *= 2;
        }),
        plain("stale bytes are left alone").edit(|s| {
            let data = &mut s.accounts[0].1.data;
            data[1..4].fill(0xAA);
            data[36..44].fill(0xBB);
            data[46..82].fill(0xCC);
        }),
        plain("truncated data").edit(|s| s.data.truncate(34)),
        build("freeze authority tag without a key", Some(Address::new_unique()))
            .edit(|s| s.data.truncate(60)),
        plain("invalid freeze authority tag").edit(|s| s.data[34] = 2),
        plain("trailing data").edit(|s| s.data.push(9)),
        plain("no accounts").edit(|s| s.metas.clear()),
        plain("one extra account").edit(|s| s.metas.push(extra())),
        plain("two extra accounts").edit(|s| s.metas.extend([extra(), extra()])),
        plain("mint of another program")
            .edit(|s| s.accounts[0].1.owner = Owner::Other(SYSTEM_PROGRAM_ID)),
    ]
}

/// `InitializeMint`: the same, with the rent sysvar passed as an account.
fn with_sysvar(name: &'static str) -> Scenario {
    plain(name).edit(|s| {
        s.data[0] = 0;
        s.metas.push(AccountMeta::new_readonly(RENT_SYSVAR_ID, false));
    })
}

pub fn legacy() -> Vec<Scenario> {
    vec![
        with_sysvar("initialize"),
        with_sysvar("one lamport short of rent exempt")
            .edit(|s| s.accounts[0].1.lamports = MINIMUM - 1),
        with_sysvar("rent threshold of 2.0").with_threshold_two(),
        with_sysvar("already initialized").edit(|s| s.accounts[0].1.data[45] = 1),
        with_sysvar("another account in place of the sysvar")
            .edit(|s| s.metas[1] = AccountMeta::new_readonly(Address::new_unique(), false)),
        with_sysvar("the mint in place of the sysvar").edit(|s| s.metas[1] = s.metas[0].clone()),
        with_sysvar("no sysvar account").edit(|s| {
            s.metas.pop();
        }),
        with_sysvar("truncated data").edit(|s| s.data.truncate(34)),
        with_sysvar("one extra account")
            .edit(|s| s.metas.push(AccountMeta::new_readonly(Address::new_unique(), false))),
    ]
}
