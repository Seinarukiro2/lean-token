use {
    super::{
        amount_data, checked_data, Expect, Fixture, MultisigSetup, Owner, Scenario, INCINERATOR_ID,
        SYSTEM_PROGRAM_ID,
    },
    crate::state::RENT_EXEMPT_LAMPORTS,
    solana_address::Address,
    solana_instruction::account_meta::AccountMeta,
    solana_keypair::Keypair,
    solana_signer::Signer,
};

/// 100 tokens from the source, signed by `authority` if given.
fn build(name: &'static str, fixture: &Fixture, authority: Address, signer: Option<&Keypair>) -> Scenario {
    Scenario {
        name,
        accounts: vec![fixture.source_account(), fixture.mint_account()],
        metas: vec![
            AccountMeta::new(fixture.source_address, false),
            AccountMeta::new(fixture.mint_address, false),
            AccountMeta::new_readonly(authority, signer.is_some()),
        ],
        data: amount_data(8, 100),
        signers: signer.map(Keypair::insecure_clone).into_iter().collect(),
        expect: Expect::Agree,
    }
}

fn by_owner(name: &'static str, edit: impl FnOnce(&mut Fixture)) -> Scenario {
    let fixture = Fixture::new().with(edit);
    build(name, &fixture, fixture.owner.pubkey(), Some(&fixture.owner))
}

fn by_delegate(name: &'static str, allowance: u64, signs: bool) -> Scenario {
    let mut fixture = Fixture::new();
    let delegate = fixture.delegate(allowance);
    build(name, &fixture, delegate.pubkey(), signs.then_some(&delegate))
}

/// Anyone may burn from an account whose owner is `owner`: nobody signs.
fn ownerless(name: &'static str, owner: Address) -> Scenario {
    let fixture = Fixture::new().with(|f| f.source.owner = owner);
    build(name, &fixture, Address::new_unique(), None)
}

pub fn all() -> Vec<Scenario> {
    let [a, b, c] = [(); 3].map(|_| Keypair::new());
    vec![
        by_owner("burn", |_| {}),
        by_owner("entire balance", |_| {}).edit(|s| s.data = amount_data(8, 1_000)),
        by_owner("zero amount", |_| {}).edit(|s| s.data = amount_data(8, 0)),
        by_owner("insufficient funds", |_| {}).edit(|s| s.data = amount_data(8, 1_001)),
        by_owner("frozen source", |f| f.source.state = 2),
        by_owner("uninitialized source", |f| f.source.state = 0),
        by_owner("wrapped SOL source", |f| f.source.native = Some(RENT_EXEMPT_LAMPORTS)),
        by_owner("source of another mint", |f| f.source.mint = Address::new_unique()),
        by_owner("uninitialized mint", |f| f.mint.initialized = 0),
        by_owner("wrong owner", |f| f.source.owner = Address::new_unique()),
        {
            let fixture = Fixture::new();
            build("missing signature", &fixture, fixture.owner.pubkey(), None)
        },
        by_delegate("delegate, partial allowance", 500, true),
        by_delegate("delegate, exact allowance", 100, true),
        by_delegate("delegate, allowance exceeded", 99, true),
        by_delegate("delegate, missing signature", 500, false),
        ownerless("source owned by the system program", SYSTEM_PROGRAM_ID),
        ownerless("source owned by the incinerator", INCINERATOR_ID),
        by_owner("truncated amount", |_| {}).edit(|s| s.data.truncate(8)),
        by_owner("two accounts", |_| {}).edit(|s| {
            s.metas.pop();
            s.signers.clear();
        }),
        by_owner("zero amount, source of another program", |_| {}).edit(|s| {
            s.data = amount_data(8, 0);
            s.accounts[0].1.owner = Owner::Other(SYSTEM_PROGRAM_ID);
        }),
        {
            let multisig = MultisigSetup::new(2, &[&a, &b, &c], &[(&a, true), (&b, true)]);
            let fixture = Fixture::new().with(|f| f.source.owner = multisig.address);
            build("multisig 2 of 3", &fixture, multisig.address, None).with_multisig(multisig)
        },
        by_owner("checked", |_| {}).edit(|s| s.data = checked_data(15, 100, 6)),
        by_owner("checked, wrong decimals", |_| {}).edit(|s| s.data = checked_data(15, 100, 5)),
        by_owner("checked, truncated decimals", |_| {}).edit(|s| s.data = amount_data(15, 100)),
        by_owner("supply below the amount", |f| f.mint.supply = 50).stricter(),
    ]
}
