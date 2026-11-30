use {
    super::{mint_account, AccountSpec, Expect, Owner, Scenario, RENT_SYSVAR_ID, SYSTEM_PROGRAM_ID},
    crate::state::{Mint, TokenAccount, RENT_EXEMPT_LAMPORTS},
    solana_address::{address, Address},
    solana_instruction::account_meta::AccountMeta,
};

const NATIVE_MINT: Address = address!("So11111111111111111111111111111111111111112");

/// An empty, rent-exempt token account initialized for an existing mint at `mint`.
fn build(name: &'static str, mint: Address) -> Scenario {
    let account = Address::new_unique();
    let mut data = vec![18];
    data.extend_from_slice(Address::new_unique().as_ref());
    Scenario {
        name,
        accounts: vec![
            (
                account,
                AccountSpec {
                    lamports: RENT_EXEMPT_LAMPORTS,
                    data: vec![0; TokenAccount::LEN],
                    owner: Owner::Program,
                },
            ),
            mint_account(
                mint,
                &Mint { authority: None, supply: 0, decimals: 6, initialized: 1, freeze_authority: None },
            ),
        ],
        metas: vec![AccountMeta::new(account, false), AccountMeta::new_readonly(mint, false)],
        data,
        signers: vec![],
        expect: Expect::Agree,
    }
}

fn plain(name: &'static str) -> Scenario {
    build(name, Address::new_unique())
}

/// The wrapped-SOL mint is recognized by address alone.
fn native(name: &'static str) -> Scenario {
    build(name, NATIVE_MINT).edit(|s| s.accounts[1].1.owner = Owner::Other(SYSTEM_PROGRAM_ID))
}

pub fn all() -> Vec<Scenario> {
    let extra = || AccountMeta::new_readonly(Address::new_unique(), false);
    vec![
        plain("initialize"),
        plain("already initialized").edit(|s| s.accounts[0].1.data[108] = 1),
        plain("already frozen").edit(|s| s.accounts[0].1.data[108] = 2),
        plain("invalid state").edit(|s| s.accounts[0].1.data[108] = 3),
        plain("one lamport short of rent exempt")
            .edit(|s| s.accounts[0].1.lamports = RENT_EXEMPT_LAMPORTS - 1),
        plain("half the rent-exempt minimum")
            .edit(|s| s.accounts[0].1.lamports = RENT_EXEMPT_LAMPORTS / 2),
        plain("rent threshold of 2.0").with_threshold_two(),
        plain("rent threshold of 2.0, one lamport short")
            .with_threshold_two()
            .edit(|s| s.accounts[0].1.lamports = RENT_EXEMPT_LAMPORTS - 1),
        plain("account too short").edit(|s| s.accounts[0].1.data.truncate(164)),
        plain("stale bytes are left alone").edit(|s| {
            let data = &mut s.accounts[0].1.data;
            data[64..108].fill(0xAA);
            data[109..165].fill(0xBB);
        }),
        plain("uninitialized mint").edit(|s| s.accounts[1].1.data[45] = 0),
        plain("mint too long").edit(|s| s.accounts[1].1.data.push(0)),
        plain("mint of another program")
            .edit(|s| s.accounts[1].1.owner = Owner::Other(SYSTEM_PROGRAM_ID)),
        native("wrapped SOL"),
        native("wrapped SOL with a balance").edit(|s| s.accounts[0].1.lamports += 500),
        native("wrapped SOL, short of rent exempt").edit(|s| s.accounts[0].1.lamports -= 1),
        plain("truncated owner").edit(|s| s.data.truncate(32)),
        plain("trailing data").edit(|s| s.data.push(9)),
        plain("one account").edit(|s| {
            s.metas.pop();
        }),
        plain("account is its own mint").edit(|s| s.metas[1] = s.metas[0].clone()),
        plain("one extra account").edit(|s| s.metas.push(extra())),
        plain("two extra accounts").edit(|s| s.metas.extend([extra(), extra()])),
    ]
}

fn sysvar() -> AccountMeta {
    AccountMeta::new_readonly(RENT_SYSVAR_ID, false)
}

/// `InitializeAccount2`: the owner in the data, the rent sysvar as an account.
fn second_form(name: &'static str) -> Scenario {
    plain(name).edit(|s| {
        s.data[0] = 16;
        s.metas.push(sysvar());
    })
}

/// `InitializeAccount`: the owner and the rent sysvar as accounts, no data.
fn first_form(name: &'static str) -> Scenario {
    plain(name).edit(|s| {
        s.data = vec![1];
        s.metas.push(AccountMeta::new_readonly(Address::new_unique(), false));
        s.metas.push(sysvar());
    })
}

pub fn legacy() -> Vec<Scenario> {
    let stranger = || AccountMeta::new_readonly(Address::new_unique(), false);
    vec![
        first_form("initialize"),
        first_form("one lamport short of rent exempt")
            .edit(|s| s.accounts[0].1.lamports = RENT_EXEMPT_LAMPORTS - 1),
        first_form("already initialized").edit(|s| s.accounts[0].1.data[108] = 1),
        first_form("uninitialized mint").edit(|s| s.accounts[1].1.data[45] = 0),
        first_form("another account in place of the sysvar").edit(|s| s.metas[3] = stranger()),
        first_form("no sysvar account").edit(|s| {
            s.metas.pop();
        }),
        first_form("two accounts").edit(|s| s.metas.truncate(2)),
        first_form("owner is the account itself").edit(|s| s.metas[2] = AccountMeta::new_readonly(s.metas[0].pubkey, false)),
        first_form("one extra account").edit(|s| s.metas.push(stranger())),
        first_form("rent threshold of 2.0").with_threshold_two(),
        second_form("second form"),
        second_form("second form, one lamport short")
            .edit(|s| s.accounts[0].1.lamports = RENT_EXEMPT_LAMPORTS - 1),
        second_form("second form, another account in place of the sysvar")
            .edit(|s| s.metas[2] = stranger()),
        second_form("second form, no sysvar account").edit(|s| {
            s.metas.pop();
        }),
        second_form("second form, truncated owner").edit(|s| s.data.truncate(32)),
        second_form("second form, one extra account").edit(|s| s.metas.push(stranger())),
    ]
}

pub fn immutable_owner() -> Vec<Scenario> {
    let case = |name| {
        plain(name).edit(|s| {
            s.data = vec![22];
            s.metas.truncate(1);
        })
    };
    vec![
        case("uninitialized account"),
        case("already initialized").edit(|s| s.accounts[0].1.data[108] = 1),
        case("invalid state").edit(|s| s.accounts[0].1.data[108] = 3),
        case("account too short").edit(|s| s.accounts[0].1.data.truncate(100)),
        case("no accounts").edit(|s| s.metas.clear()),
        case("trailing data").edit(|s| s.data.push(1)),
        case("two extra accounts").edit(|s| {
            s.metas.push(AccountMeta::new_readonly(Address::new_unique(), false));
            s.metas.push(AccountMeta::new_readonly(Address::new_unique(), false));
        }),
    ]
}
