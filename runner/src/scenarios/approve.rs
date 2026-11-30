use {
    super::{amount_data, checked_data, Expect, Fixture, MultisigSetup, Scenario},
    solana_address::Address,
    solana_instruction::account_meta::AccountMeta,
    solana_keypair::Keypair,
    solana_signer::Signer,
};

fn signers(signer: Option<&Keypair>) -> Vec<Keypair> {
    signer.map(Keypair::insecure_clone).into_iter().collect()
}

/// Approve a fresh delegate for 100 tokens, signed by `authority` if given.
fn build_approve(
    name: &'static str,
    fixture: &Fixture,
    authority: Address,
    signer: Option<&Keypair>,
    checked: bool,
) -> Scenario {
    let mut accounts = vec![fixture.source_account()];
    let mut metas = vec![AccountMeta::new(fixture.source_address, false)];
    if checked {
        accounts.push(fixture.mint_account());
        metas.push(AccountMeta::new_readonly(fixture.mint_address, false));
    }
    metas.push(AccountMeta::new_readonly(Address::new_unique(), false));
    metas.push(AccountMeta::new_readonly(authority, signer.is_some()));
    Scenario {
        name,
        accounts,
        metas,
        data: if checked { checked_data(13, 100, fixture.mint.decimals) } else { amount_data(4, 100) },
        signers: signers(signer),
        expect: Expect::Agree,
    }
}

fn by_owner(name: &'static str, checked: bool, edit: impl FnOnce(&mut Fixture)) -> Scenario {
    let fixture = Fixture::new().with(edit);
    build_approve(name, &fixture, fixture.owner.pubkey(), Some(&fixture.owner), checked)
}

/// The cases Approve and ApproveChecked share.
fn common(checked: bool) -> Vec<Scenario> {
    let [a, b, c] = [(); 3].map(|_| Keypair::new());
    let authority = if checked { 3 } else { 2 };
    vec![
        by_owner("approve", checked, |_| {}),
        by_owner("replaces an existing delegate", checked, |f| {
            f.delegate(7);
        }),
        by_owner("frozen source", checked, |f| f.source.state = 2),
        by_owner("uninitialized source", checked, |f| f.source.state = 0),
        by_owner("wrong owner", checked, |f| f.source.owner = Address::new_unique()),
        {
            let fixture = Fixture::new();
            build_approve("missing signature", &fixture, fixture.owner.pubkey(), None, checked)
        },
        by_owner("truncated data", checked, |_| {}).edit(|s| s.data.truncate(8)),
        by_owner("one account short", checked, |_| {}).edit(|s| {
            s.metas.pop();
            s.signers.clear();
        }),
        by_owner("delegate is the source account", checked, |_| {})
            .edit(|s| s.metas[authority - 1] = AccountMeta::new_readonly(s.metas[0].pubkey, false)),
        by_owner("extra trailing account", checked, |_| {})
            .edit(|s| s.metas.push(AccountMeta::new_readonly(Address::new_unique(), false))),
        {
            let multisig = MultisigSetup::new(2, &[&a, &b, &c], &[(&a, true), (&b, true)]);
            let fixture = Fixture::new().with(|f| f.source.owner = multisig.address);
            build_approve("multisig 2 of 3", &fixture, multisig.address, None, checked)
                .with_multisig(multisig)
        },
    ]
}

pub fn approve() -> Vec<Scenario> {
    common(false)
}

pub fn approve_checked() -> Vec<Scenario> {
    let mut scenarios = common(true);
    scenarios.extend([
        by_owner("wrong decimals", true, |_| {}).edit(|s| s.data = checked_data(13, 100, 5)),
        by_owner("truncated decimals", true, |_| {}).edit(|s| s.data.truncate(9)),
        by_owner("source of another mint", true, |f| f.source.mint = Address::new_unique()),
        by_owner("uninitialized mint", true, |f| f.mint.initialized = 0),
    ]);
    scenarios
}

/// Revoke the source's delegation, signed by `authority` if given.
fn build_revoke(name: &'static str, fixture: &Fixture, authority: Address, signer: Option<&Keypair>) -> Scenario {
    Scenario {
        name,
        accounts: vec![fixture.source_account()],
        metas: vec![
            AccountMeta::new(fixture.source_address, false),
            AccountMeta::new_readonly(authority, signer.is_some()),
        ],
        data: vec![5],
        signers: signers(signer),
        expect: Expect::Agree,
    }
}

fn revoke_by_owner(name: &'static str, edit: impl FnOnce(&mut Fixture)) -> Scenario {
    let fixture = Fixture::new()
        .with(|f| {
            f.delegate(500);
        })
        .with(edit);
    build_revoke(name, &fixture, fixture.owner.pubkey(), Some(&fixture.owner))
}

pub fn revoke() -> Vec<Scenario> {
    let [a, b, c] = [(); 3].map(|_| Keypair::new());
    vec![
        revoke_by_owner("revoke", |_| {}),
        revoke_by_owner("nothing delegated", |f| {
            f.source.delegate = None;
            f.source.delegated_amount = 0;
        }),
        {
            let mut fixture = Fixture::new();
            let delegate = fixture.delegate(500);
            build_revoke("by the delegate itself", &fixture, delegate.pubkey(), Some(&delegate))
        },
        {
            let mut fixture = Fixture::new();
            let delegate = fixture.delegate(500);
            build_revoke("by the delegate, unsigned", &fixture, delegate.pubkey(), None)
        },
        {
            let fixture = Fixture::new();
            let stranger = Keypair::new();
            build_revoke("by a stranger", &fixture, stranger.pubkey(), Some(&stranger))
        },
        {
            let fixture = Fixture::new();
            build_revoke("missing signature", &fixture, fixture.owner.pubkey(), None)
        },
        revoke_by_owner("frozen source", |f| f.source.state = 2),
        revoke_by_owner("uninitialized source", |f| f.source.state = 0),
        revoke_by_owner("one account", |_| {}).edit(|s| {
            s.metas.pop();
            s.signers.clear();
        }),
        revoke_by_owner("one account, uninitialized", |f| f.source.state = 0).edit(|s| {
            s.metas.pop();
            s.signers.clear();
        }),
        revoke_by_owner("no accounts", |_| {}).edit(|s| {
            s.metas.clear();
            s.signers.clear();
        }),
        revoke_by_owner("trailing data", |_| {}).edit(|s| s.data.push(1)),
        revoke_by_owner("extra trailing account", |_| {})
            .edit(|s| s.metas.push(AccountMeta::new_readonly(Address::new_unique(), false))),
        {
            let multisig = MultisigSetup::new(2, &[&a, &b, &c], &[(&a, true), (&c, true)]);
            let fixture = Fixture::new().with(|f| f.source.owner = multisig.address);
            build_revoke("multisig 2 of 3", &fixture, multisig.address, None).with_multisig(multisig)
        },
        {
            let multisig = MultisigSetup::new(2, &[&a, &b, &c], &[(&a, true)]);
            let fixture = Fixture::new().with(|f| f.source.owner = multisig.address);
            build_revoke("multisig, one signature short", &fixture, multisig.address, None)
                .with_multisig(multisig)
        },
    ]
}
