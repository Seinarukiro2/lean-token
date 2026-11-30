use {
    super::{AccountSpec, Expect, Fixture, MultisigSetup, Owner, Scenario},
    crate::state::RENT_EXEMPT_LAMPORTS,
    solana_address::Address,
    solana_instruction::account_meta::AccountMeta,
    solana_keypair::Keypair,
    solana_signer::Signer,
};

const MINT_TOKENS: u8 = 0;
const FREEZE_ACCOUNT: u8 = 1;
const ACCOUNT_OWNER: u8 = 2;
const CLOSE_ACCOUNT: u8 = 3;

fn data(authority_type: u8, new_authority: Option<Address>) -> Vec<u8> {
    let mut data = vec![6, authority_type];
    match new_authority {
        None => data.push(0),
        Some(new_authority) => {
            data.push(1);
            data.extend_from_slice(new_authority.as_ref());
        }
    }
    data
}

/// Change an authority of `target` to a fresh key, signed by `signer`.
fn build(
    name: &'static str,
    target: (Address, AccountSpec),
    authority_type: u8,
    signer: &Keypair,
) -> Scenario {
    Scenario {
        name,
        metas: vec![
            AccountMeta::new(target.0, false),
            AccountMeta::new_readonly(signer.pubkey(), true),
        ],
        accounts: vec![target],
        data: data(authority_type, Some(Address::new_unique())),
        signers: vec![signer.insecure_clone()],
        expect: Expect::Agree,
    }
}

fn on_account(name: &'static str, authority_type: u8, edit: impl FnOnce(&mut Fixture)) -> Scenario {
    let fixture = Fixture::new().with(edit);
    build(name, fixture.source_account(), authority_type, &fixture.owner)
}

fn on_mint(name: &'static str, authority_type: u8, edit: impl FnOnce(&mut Fixture)) -> Scenario {
    let fixture = Fixture::new().with(edit);
    let signer = if authority_type == FREEZE_ACCOUNT {
        &fixture.freeze_authority
    } else {
        &fixture.mint_authority
    };
    build(name, fixture.mint_account(), authority_type, signer)
}

fn clear(scenario: &mut Scenario) {
    let authority_type = scenario.data[1];
    scenario.data = data(authority_type, None);
}

fn unsign(scenario: &mut Scenario) {
    scenario.metas[1].is_signer = false;
    scenario.signers.clear();
}

pub fn all() -> Vec<Scenario> {
    let [a, b, c, closer] = [(); 4].map(|_| Keypair::new());
    vec![
        on_account("account owner", ACCOUNT_OWNER, |_| {}),
        on_account("account owner, dropping its delegate", ACCOUNT_OWNER, |f| {
            f.delegate(500);
        }),
        on_account("wrapped SOL owner, dropping its close authority", ACCOUNT_OWNER, |f| {
            f.source.native = Some(RENT_EXEMPT_LAMPORTS);
            f.source.close_authority = Some(Address::new_unique());
        }),
        on_account("account owner kept with a close authority", ACCOUNT_OWNER, |f| {
            f.source.close_authority = Some(Address::new_unique())
        }),
        on_account("account owner cannot be cleared", ACCOUNT_OWNER, |_| {}).edit(clear),
        on_account("account owner, missing signature", ACCOUNT_OWNER, |_| {}).edit(unsign),
        on_account("account owner, wrong owner", ACCOUNT_OWNER, |f| {
            f.source.owner = Address::new_unique()
        }),
        on_account("frozen account", ACCOUNT_OWNER, |f| f.source.state = 2),
        on_account("uninitialized account", ACCOUNT_OWNER, |f| f.source.state = 0),
        on_account("close authority, set by the owner", CLOSE_ACCOUNT, |_| {}),
        on_account("close authority, cleared by the owner", CLOSE_ACCOUNT, |_| {}).edit(clear),
        on_account("close authority, owner no longer may", CLOSE_ACCOUNT, |f| {
            f.source.close_authority = Some(Address::new_unique())
        }),
        {
            let fixture = Fixture::new().with(|f| f.source.close_authority = Some(closer.pubkey()));
            build("close authority, passed on", fixture.source_account(), CLOSE_ACCOUNT, &closer)
        },
        on_account("mint authority type on an account", MINT_TOKENS, |_| {}),
        on_account("freeze authority type on an account", FREEZE_ACCOUNT, |_| {}),
        on_mint("mint authority", MINT_TOKENS, |_| {}),
        on_mint("mint authority, cleared", MINT_TOKENS, |_| {}).edit(clear),
        on_mint("mint authority, fixed supply", MINT_TOKENS, |f| f.mint.authority = None),
        on_mint("mint authority, missing signature", MINT_TOKENS, |_| {}).edit(unsign),
        on_mint("freeze authority", FREEZE_ACCOUNT, |_| {}),
        on_mint("freeze authority, cleared", FREEZE_ACCOUNT, |_| {}).edit(clear),
        on_mint("freeze authority, mint has none", FREEZE_ACCOUNT, |f| f.mint.freeze_authority = None),
        on_mint("account owner type on a mint", ACCOUNT_OWNER, |_| {}),
        on_mint("close authority type on a mint", CLOSE_ACCOUNT, |_| {}),
        on_mint("uninitialized mint", MINT_TOKENS, |f| f.mint.initialized = 0),
        on_account("account of another size", ACCOUNT_OWNER, |_| {})
            .edit(|s| s.accounts[0].1.data.push(0)),
        on_account("unknown authority type", ACCOUNT_OWNER, |_| {}).edit(|s| s.data[1] = 4),
        on_account("invalid new authority tag", ACCOUNT_OWNER, |_| {}).edit(|s| s.data[2] = 2),
        on_account("new authority tag without a key", ACCOUNT_OWNER, |_| {})
            .edit(|s| s.data.truncate(20)),
        on_account("truncated data", ACCOUNT_OWNER, |_| {}).edit(|s| s.data.truncate(2)),
        on_account("one account", ACCOUNT_OWNER, |_| {}).edit(|s| {
            s.metas.pop();
            s.signers.clear();
        }),
        on_account("account of another program", ACCOUNT_OWNER, |_| {})
            .edit(|s| s.accounts[0].1.owner = Owner::Other(Address::new_unique())),
        on_account("extra trailing account", ACCOUNT_OWNER, |_| {})
            .edit(|s| s.metas.push(AccountMeta::new_readonly(Address::new_unique(), false))),
        {
            let multisig = MultisigSetup::new(2, &[&a, &b, &c], &[(&a, true), (&b, true)]);
            let fixture = Fixture::new().with(|f| f.source.owner = multisig.address);
            let mut scenario = build("multisig 2 of 3", fixture.source_account(), ACCOUNT_OWNER, &a);
            scenario.metas[1] = AccountMeta::new_readonly(multisig.address, false);
            scenario.signers.clear();
            scenario.with_multisig(multisig)
        },
    ]
}
