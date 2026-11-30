use {
    super::{AccountSpec, Expect, Owner, Scenario, RENT_SYSVAR_ID},
    crate::state::{rent_exempt, Multisig},
    solana_address::Address,
    solana_instruction::account_meta::AccountMeta,
};

const MINIMUM: u64 = rent_exempt(Multisig::LEN);

/// `InitializeMultisig2`: an empty, rent-exempt multisig account given `signers`
/// fresh signers, `required` of which must sign.
fn build(name: &'static str, required: u8, signers: usize) -> Scenario {
    let multisig = Address::new_unique();
    let mut metas = vec![AccountMeta::new(multisig, false)];
    metas.extend((0..signers).map(|_| AccountMeta::new_readonly(Address::new_unique(), false)));
    Scenario {
        name,
        accounts: vec![(
            multisig,
            AccountSpec { lamports: MINIMUM, data: vec![0; Multisig::LEN], owner: Owner::Program },
        )],
        metas,
        data: vec![19, required],
        signers: vec![],
        expect: Expect::Agree,
    }
}

/// `InitializeMultisig`: the same, with the rent sysvar passed as an account.
fn with_sysvar(name: &'static str, required: u8, signers: usize) -> Scenario {
    build(name, required, signers).edit(|s| {
        s.data[0] = 2;
        s.metas.insert(1, AccountMeta::new_readonly(RENT_SYSVAR_ID, false));
    })
}

pub fn all() -> Vec<Scenario> {
    vec![
        build("2 of 3", 2, 3),
        build("1 of 1", 1, 1),
        build("11 of 11", 11, 11),
        build("more required than signers", 3, 2),
        build("no signers", 1, 0),
        build("twelve signers", 2, 12),
        build("none required", 0, 3),
        build("twelve required", 12, 3),
        build("no signers and none required", 0, 0),
        build("already initialized", 2, 3).edit(|s| s.accounts[0].1.data[2] = 1),
        build("invalid initialized flag", 2, 3).edit(|s| s.accounts[0].1.data[2] = 2),
        build("one lamport short of rent exempt", 2, 3)
            .edit(|s| s.accounts[0].1.lamports = MINIMUM - 1),
        build("rent threshold of 2.0", 2, 3).with_threshold_two(),
        build("account too short", 2, 3).edit(|s| s.accounts[0].1.data.truncate(354)),
        build("stale bytes are left alone", 2, 3).edit(|s| s.accounts[0].1.data[3..355].fill(0xAA)),
        build("the same signer twice", 2, 3).edit(|s| s.metas[3] = s.metas[1].clone()),
        build("the multisig as its own signer", 2, 3)
            .edit(|s| s.metas[2] = AccountMeta::new_readonly(s.metas[0].pubkey, false)),
        build("no data", 2, 3).edit(|s| s.data.truncate(1)),
        build("trailing data", 2, 3).edit(|s| s.data.push(7)),
        build("no accounts", 2, 3).edit(|s| s.metas.clear()),
        with_sysvar("first form, 2 of 3", 2, 3),
        with_sysvar("first form, 11 of 11", 11, 11),
        with_sysvar("first form, no signers", 1, 0),
        with_sysvar("first form, another account in place of the sysvar", 2, 3)
            .edit(|s| s.metas[1] = AccountMeta::new_readonly(Address::new_unique(), false)),
        with_sysvar("first form, one account", 2, 3).edit(|s| s.metas.truncate(1)),
        with_sysvar("first form, one lamport short", 2, 3)
            .edit(|s| s.accounts[0].1.lamports = MINIMUM - 1),
    ]
}
