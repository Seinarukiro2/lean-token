use {
    super::{Expect, Fixture, MultisigSetup, Scenario},
    crate::state::RENT_EXEMPT_LAMPORTS,
    solana_address::Address,
    solana_instruction::account_meta::AccountMeta,
    solana_keypair::Keypair,
    solana_signer::Signer,
};

const FREEZE: u8 = 10;
const THAW: u8 = 11;

fn build(
    name: &'static str,
    discriminator: u8,
    fixture: &Fixture,
    authority: Address,
    signer: Option<&Keypair>,
) -> Scenario {
    Scenario {
        name,
        accounts: vec![fixture.source_account(), fixture.mint_account()],
        metas: vec![
            AccountMeta::new(fixture.source_address, false),
            AccountMeta::new_readonly(fixture.mint_address, false),
            AccountMeta::new_readonly(authority, signer.is_some()),
        ],
        data: vec![discriminator],
        signers: signer.map(Keypair::insecure_clone).into_iter().collect(),
        expect: Expect::Agree,
    }
}

fn by_authority(name: &'static str, discriminator: u8, edit: impl FnOnce(&mut Fixture)) -> Scenario {
    let fixture = Fixture::new().with(edit);
    build(
        name,
        discriminator,
        &fixture,
        fixture.freeze_authority.pubkey(),
        Some(&fixture.freeze_authority),
    )
}

pub fn all() -> Vec<Scenario> {
    let [a, b, c] = [(); 3].map(|_| Keypair::new());
    vec![
        by_authority("freeze", FREEZE, |_| {}),
        by_authority("thaw", THAW, |f| f.source.state = 2),
        by_authority("freeze a frozen account", FREEZE, |f| f.source.state = 2),
        by_authority("thaw an account that is not frozen", THAW, |_| {}),
        by_authority("freeze an uninitialized account", FREEZE, |f| f.source.state = 0),
        by_authority("thaw an uninitialized account", THAW, |f| f.source.state = 0),
        by_authority("freeze an account in an invalid state", FREEZE, |f| f.source.state = 3),
        by_authority("freeze wrapped SOL", FREEZE, |f| f.source.native = Some(RENT_EXEMPT_LAMPORTS)),
        by_authority("account of another mint", FREEZE, |f| f.source.mint = Address::new_unique()),
        by_authority("uninitialized mint", FREEZE, |f| f.mint.initialized = 0),
        by_authority("mint without a freeze authority", FREEZE, |f| f.mint.freeze_authority = None),
        {
            let fixture = Fixture::new();
            build("by the mint authority", FREEZE, &fixture, fixture.mint_authority.pubkey(), Some(&fixture.mint_authority))
        },
        {
            let fixture = Fixture::new();
            build("missing signature", FREEZE, &fixture, fixture.freeze_authority.pubkey(), None)
        },
        by_authority("two accounts", FREEZE, |_| {}).edit(|s| {
            s.metas.pop();
            s.signers.clear();
        }),
        by_authority("trailing data", THAW, |f| f.source.state = 2).edit(|s| s.data.push(1)),
        by_authority("extra trailing account", FREEZE, |_| {})
            .edit(|s| s.metas.push(AccountMeta::new_readonly(Address::new_unique(), false))),
        {
            let multisig = MultisigSetup::new(2, &[&a, &b, &c], &[(&b, true), (&c, true)]);
            let fixture = Fixture::new().with(|f| f.mint.freeze_authority = Some(multisig.address));
            build("multisig 2 of 3", FREEZE, &fixture, multisig.address, None).with_multisig(multisig)
        },
    ]
}
