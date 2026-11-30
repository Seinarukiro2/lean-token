use {
    super::{Fixture, MultisigSetup, Owner, Scenario, Expect, SYSTEM_PROGRAM_ID},
    crate::state::RENT_EXEMPT_LAMPORTS,
    solana_address::Address,
    solana_instruction::account_meta::AccountMeta,
    solana_keypair::Keypair,
    solana_signer::Signer,
};

fn data(amount: u64, decimals: u8) -> Vec<u8> {
    let mut data = super::amount_data(12, amount);
    data.push(decimals);
    data
}

/// 100 tokens with the mint's decimals, signed by `authority` if given.
fn build(name: &'static str, fixture: &Fixture, authority: Address, signer: Option<&Keypair>) -> Scenario {
    Scenario {
        name,
        accounts: vec![fixture.source_account(), fixture.destination_account(), fixture.mint_account()],
        metas: vec![
            AccountMeta::new(fixture.source_address, false),
            AccountMeta::new_readonly(fixture.mint_address, false),
            AccountMeta::new(fixture.destination_address, false),
            AccountMeta::new_readonly(authority, signer.is_some()),
        ],
        data: data(100, fixture.mint.decimals),
        signers: signer.map(Keypair::insecure_clone).into_iter().collect(),
        expect: Expect::Agree,
    }
}

fn by_owner(name: &'static str, edit: impl FnOnce(&mut Fixture)) -> Scenario {
    let fixture = Fixture::new().with(edit);
    build(name, &fixture, fixture.owner.pubkey(), Some(&fixture.owner))
}

pub fn all() -> Vec<Scenario> {
    let [a, b, c] = [(); 3].map(|_| Keypair::new());
    vec![
        by_owner("transfer", |_| {}),
        by_owner("entire balance", |_| {}).edit(|s| s.data = data(1_000, 6)),
        by_owner("zero amount", |_| {}).edit(|s| s.data = data(0, 6)),
        {
            let mut fixture = Fixture::new();
            let delegate = fixture.delegate(500);
            build("delegate", &fixture, delegate.pubkey(), Some(&delegate))
        },
        {
            let mut fixture = Fixture::new();
            let delegate = fixture.delegate(100);
            build("delegate, exact allowance", &fixture, delegate.pubkey(), Some(&delegate))
        },
        by_owner("wrapped SOL", |f| {
            f.source.native = Some(RENT_EXEMPT_LAMPORTS);
            f.destination.native = Some(RENT_EXEMPT_LAMPORTS);
        })
        .edit(|s| s.accounts[0].1.lamports += 1_000),
        by_owner("wrong decimals", |_| {}).edit(|s| s.data = data(100, 5)),
        by_owner("insufficient funds", |_| {}).edit(|s| s.data = data(1_001, 6)),
        by_owner("frozen source", |f| f.source.state = 2),
        by_owner("uninitialized destination", |f| f.destination.state = 0),
        by_owner("destination of another mint", |f| f.destination.mint = Address::new_unique()),
        by_owner("accounts of another mint", |f| {
            let other = Address::new_unique();
            f.source.mint = other;
            f.destination.mint = other;
        }),
        by_owner("uninitialized mint", |f| f.mint.initialized = 0),
        by_owner("invalid mint flag", |f| f.mint.initialized = 2),
        by_owner("mint too long", |_| {}).edit(|s| s.accounts[2].1.data.push(0)),
        by_owner("mint of another program", |_| {})
            .edit(|s| s.accounts[2].1.owner = Owner::Other(SYSTEM_PROGRAM_ID)),
        by_owner("wrong owner", |f| f.source.owner = Address::new_unique()),
        {
            let fixture = Fixture::new();
            build("missing signature", &fixture, fixture.owner.pubkey(), None)
        },
        by_owner("truncated decimals", |_| {}).edit(|s| s.data.truncate(9)),
        by_owner("three accounts", |_| {}).edit(|s| {
            s.metas.pop();
            s.signers.clear();
        }),
        by_owner("self-transfer", |_| {}).edit(|s| s.metas[2] = s.metas[0].clone()),
        by_owner("extra trailing account", |_| {})
            .edit(|s| s.metas.push(AccountMeta::new_readonly(Address::new_unique(), false))),
        {
            let multisig = MultisigSetup::new(2, &[&a, &b, &c], &[(&a, true), (&c, true)]);
            let fixture = Fixture::new().with(|f| f.source.owner = multisig.address);
            build("multisig 2 of 3", &fixture, multisig.address, None).with_multisig(multisig)
        },
        by_owner("destination balance overflow", |f| f.destination.amount = u64::MAX).stricter(),
    ]
}
