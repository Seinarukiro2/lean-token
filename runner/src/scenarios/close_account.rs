use {
    super::{
        wallet, Expect, Fixture, MultisigSetup, Scenario, INCINERATOR_ID, SYSTEM_PROGRAM_ID,
    },
    crate::state::RENT_EXEMPT_LAMPORTS,
    solana_address::Address,
    solana_instruction::account_meta::AccountMeta,
    solana_keypair::Keypair,
    solana_signer::Signer,
};

/// Close the source into a wallet at `recipient`, signed by `authority` if given.
fn build(
    name: &'static str,
    fixture: &Fixture,
    recipient: Address,
    authority: Address,
    signer: Option<&Keypair>,
) -> Scenario {
    Scenario {
        name,
        accounts: vec![fixture.source_account(), wallet(recipient)],
        metas: vec![
            AccountMeta::new(fixture.source_address, false),
            AccountMeta::new(recipient, false),
            AccountMeta::new_readonly(authority, signer.is_some()),
        ],
        data: vec![9],
        signers: signer.map(Keypair::insecure_clone).into_iter().collect(),
        expect: Expect::Agree,
    }
}

fn empty() -> Fixture {
    Fixture::new().with(|f| f.source.amount = 0)
}

fn by_owner(name: &'static str, edit: impl FnOnce(&mut Fixture)) -> Scenario {
    let fixture = empty().with(edit);
    build(name, &fixture, Address::new_unique(), fixture.owner.pubkey(), Some(&fixture.owner))
}

/// Anyone may close an account whose owner is `owner`, but only into the incinerator.
fn ownerless(name: &'static str, owner: Address, recipient: Address) -> Scenario {
    let fixture = empty().with(|f| f.source.owner = owner);
    build(name, &fixture, recipient, Address::new_unique(), None)
}

pub fn all() -> Vec<Scenario> {
    let [a, b, c, closer] = [(); 4].map(|_| Keypair::new());
    vec![
        by_owner("close", |_| {}),
        by_owner("balance remains", |f| f.source.amount = 1),
        by_owner("wrapped SOL with a balance", |f| {
            f.source.amount = 1_000;
            f.source.native = Some(RENT_EXEMPT_LAMPORTS);
        }),
        by_owner("frozen", |f| f.source.state = 2),
        by_owner("uninitialized", |f| f.source.state = 0),
        by_owner("wrong owner", |f| f.source.owner = Address::new_unique()),
        {
            let fixture = empty();
            build("missing signature", &fixture, Address::new_unique(), fixture.owner.pubkey(), None)
        },
        {
            let fixture = empty().with(|f| f.source.close_authority = Some(closer.pubkey()));
            build("close authority", &fixture, Address::new_unique(), closer.pubkey(), Some(&closer))
        },
        by_owner("owner when a close authority exists", |f| {
            f.source.close_authority = Some(Address::new_unique())
        }),
        by_owner("into itself", |_| {}).edit(|s| s.metas[1] = s.metas[0].clone()),
        by_owner("two accounts", |_| {}).edit(|s| {
            s.metas.pop();
            s.signers.clear();
        }),
        by_owner("trailing instruction data", |_| {}).edit(|s| s.data.push(1)),
        ownerless("system-owned, into the incinerator", SYSTEM_PROGRAM_ID, INCINERATOR_ID),
        ownerless("incinerator-owned, into the incinerator", INCINERATOR_ID, INCINERATOR_ID),
        ownerless("system-owned, into a wallet", SYSTEM_PROGRAM_ID, Address::new_unique()),
        {
            let multisig = MultisigSetup::new(2, &[&a, &b, &c], &[(&a, true), (&c, true)]);
            let fixture = empty().with(|f| f.source.owner = multisig.address);
            build("multisig 2 of 3", &fixture, Address::new_unique(), multisig.address, None)
                .with_multisig(multisig)
        },
    ]
}
