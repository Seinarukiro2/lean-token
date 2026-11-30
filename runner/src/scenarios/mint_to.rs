use {
    super::{amount_data, checked_data, Expect, Fixture, MultisigSetup, Owner, Scenario, SYSTEM_PROGRAM_ID},
    crate::state::RENT_EXEMPT_LAMPORTS,
    solana_address::Address,
    solana_instruction::account_meta::AccountMeta,
    solana_keypair::Keypair,
    solana_signer::Signer,
};

/// 100 tokens to the destination, signed by `authority` if given.
fn build(name: &'static str, fixture: &Fixture, authority: Address, signer: Option<&Keypair>) -> Scenario {
    Scenario {
        name,
        accounts: vec![fixture.mint_account(), fixture.destination_account()],
        metas: vec![
            AccountMeta::new(fixture.mint_address, false),
            AccountMeta::new(fixture.destination_address, false),
            AccountMeta::new_readonly(authority, signer.is_some()),
        ],
        data: amount_data(7, 100),
        signers: signer.map(Keypair::insecure_clone).into_iter().collect(),
        expect: Expect::Agree,
    }
}

fn by_authority(name: &'static str, edit: impl FnOnce(&mut Fixture)) -> Scenario {
    let fixture = Fixture::new().with(edit);
    build(name, &fixture, fixture.mint_authority.pubkey(), Some(&fixture.mint_authority))
}

pub fn all() -> Vec<Scenario> {
    let [a, b, c] = [(); 3].map(|_| Keypair::new());
    vec![
        by_authority("mint", |_| {}),
        by_authority("zero amount", |_| {}).edit(|s| s.data = amount_data(7, 0)),
        {
            let fixture = Fixture::new();
            build("missing signature", &fixture, fixture.mint_authority.pubkey(), None)
        },
        {
            let fixture = Fixture::new();
            build("wrong authority", &fixture, fixture.owner.pubkey(), Some(&fixture.owner))
        },
        by_authority("fixed supply", |f| f.mint.authority = None),
        by_authority("destination of another mint", |f| f.destination.mint = Address::new_unique()),
        by_authority("frozen destination", |f| f.destination.state = 2),
        by_authority("uninitialized destination", |f| f.destination.state = 0),
        by_authority("wrapped SOL destination", |f| f.destination.native = Some(RENT_EXEMPT_LAMPORTS)),
        by_authority("uninitialized mint", |f| f.mint.initialized = 0),
        by_authority("supply overflow", |f| f.mint.supply = u64::MAX),
        by_authority("truncated amount", |_| {}).edit(|s| s.data.truncate(4)),
        by_authority("two accounts", |_| {}).edit(|s| {
            s.metas.pop();
            s.signers.clear();
        }),
        by_authority("mint and destination are one account", |_| {})
            .edit(|s| s.metas[1] = s.metas[0].clone()),
        by_authority("zero amount, mint of another program", |_| {}).edit(|s| {
            s.data = amount_data(7, 0);
            s.accounts[0].1.owner = Owner::Other(SYSTEM_PROGRAM_ID);
        }),
        {
            let multisig = MultisigSetup::new(2, &[&a, &b, &c], &[(&b, true), (&c, true)]);
            let fixture = Fixture::new().with(|f| f.mint.authority = Some(multisig.address));
            build("multisig 2 of 3", &fixture, multisig.address, None).with_multisig(multisig)
        },
        {
            let multisig = MultisigSetup::new(2, &[&a, &b, &c], &[(&b, true)]);
            let fixture = Fixture::new().with(|f| f.mint.authority = Some(multisig.address));
            build("multisig, one signature short", &fixture, multisig.address, None)
                .with_multisig(multisig)
        },
        by_authority("checked", |_| {}).edit(|s| s.data = checked_data(14, 100, 6)),
        by_authority("checked, wrong decimals", |_| {}).edit(|s| s.data = checked_data(14, 100, 5)),
        by_authority("checked, truncated decimals", |_| {}).edit(|s| s.data = amount_data(14, 100)),
        by_authority("checked, two accounts", |_| {}).edit(|s| {
            s.data = checked_data(14, 100, 6);
            s.metas.pop();
            s.signers.clear();
        }),
        by_authority("destination balance overflow", |f| f.destination.amount = u64::MAX).stricter(),
    ]
}
