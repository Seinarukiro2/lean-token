mod approve;
mod batch;
mod burn;
mod close_account;
mod initialize_account;
mod initialize_mint;
mod initialize_multisig;
mod native;
mod query;
mod mint_to;
mod set_authority;
mod toggle_state;
mod transfer;
mod transfer_checked;

use {
    crate::state::{Mint, Multisig, TokenAccount, RENT_EXEMPT_LAMPORTS},
    solana_address::{address, Address},
    solana_instruction::account_meta::AccountMeta,
    solana_keypair::Keypair,
    solana_signer::Signer,
};

pub const TOKEN_2022_ID: Address = address!("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb");
pub const SYSTEM_PROGRAM_ID: Address = address!("11111111111111111111111111111111");
pub const RENT_SYSVAR_ID: Address = address!("SysvarRent111111111111111111111111111111111");
const SYSVAR_OWNER_ID: Address = address!("Sysvar1111111111111111111111111111111111111");
pub const INCINERATOR_ID: Address = address!("1nc1nerator11111111111111111111111111111111");

#[derive(Clone, Copy)]
pub enum Owner {
    Program,
    Other(Address),
}

pub struct AccountSpec {
    pub lamports: u64,
    pub data: Vec<u8>,
    pub owner: Owner,
}

#[derive(Clone, Copy, PartialEq)]
pub enum Expect {
    Agree,
    /// `lean-token` rejects where `p-token` succeeds: only for states the supply
    /// invariant makes unreachable on chain.
    Stricter,
}

pub struct Scenario {
    pub name: &'static str,
    pub accounts: Vec<(Address, AccountSpec)>,
    pub metas: Vec<AccountMeta>,
    pub data: Vec<u8>,
    pub signers: Vec<Keypair>,
    pub expect: Expect,
}

impl Scenario {
    pub fn stricter(mut self) -> Self {
        self.expect = Expect::Stricter;
        self
    }

    /// Replaces the rent sysvar with the older encoding: half the rate per byte and
    /// an exemption threshold of 2.0, for the same minimum balances.
    pub fn with_threshold_two(mut self) -> Self {
        let mut data = 2_540u64.to_le_bytes().to_vec();
        data.extend_from_slice(&2.0f64.to_le_bytes());
        data.push(50);
        self.accounts.push((
            RENT_SYSVAR_ID,
            AccountSpec { lamports: 1_009_200, data, owner: Owner::Other(SYSVAR_OWNER_ID) },
        ));
        self
    }

    pub fn edit(mut self, edit: impl FnOnce(&mut Self)) -> Self {
        edit(&mut self);
        self
    }

    /// Adds the multisig account and passes its `present` members as extra accounts.
    pub fn with_multisig(mut self, multisig: MultisigSetup) -> Self {
        self.accounts.push((multisig.address, multisig.spec));
        for (keypair, signs) in multisig.present {
            self.metas.push(AccountMeta::new_readonly(keypair.pubkey(), signs));
            let already_signing = self.signers.iter().any(|s| s.pubkey() == keypair.pubkey());
            if signs && !already_signing {
                self.signers.push(keypair);
            }
        }
        self
    }
}

pub struct MultisigSetup {
    pub address: Address,
    spec: AccountSpec,
    record: Multisig,
    present: Vec<(Keypair, bool)>,
}

impl MultisigSetup {
    /// `present` lists the member accounts passed and whether each signs.
    pub fn new(required: u8, members: &[&Keypair], present: &[(&Keypair, bool)]) -> Self {
        let record = Multisig {
            required,
            signers: members.iter().map(|member| member.pubkey()).collect(),
            initialized: 1,
        };
        Self {
            address: Address::new_unique(),
            spec: AccountSpec {
                lamports: RENT_EXEMPT_LAMPORTS,
                data: record.pack(),
                owner: Owner::Program,
            },
            record,
            present: present.iter().map(|(k, signs)| (k.insecure_clone(), *signs)).collect(),
        }
    }

    /// A copy of the multisig account as it will be created.
    pub fn account(&self) -> (Address, AccountSpec) {
        (
            self.address,
            AccountSpec {
                lamports: self.spec.lamports,
                data: self.spec.data.clone(),
                owner: self.spec.owner,
            },
        )
    }

    pub fn owned_by(mut self, owner: Owner) -> Self {
        self.spec.owner = owner;
        self
    }

    pub fn initialized(mut self, initialized: u8) -> Self {
        self.record.initialized = initialized;
        self.spec.data = self.record.pack();
        self
    }
}

pub fn token_account(address: Address, account: &TokenAccount, lamports: u64) -> (Address, AccountSpec) {
    (address, AccountSpec { lamports, data: account.pack(), owner: Owner::Program })
}

pub fn mint_account(address: Address, mint: &Mint) -> (Address, AccountSpec) {
    (address, AccountSpec { lamports: RENT_EXEMPT_LAMPORTS, data: mint.pack(), owner: Owner::Program })
}

pub fn wallet(address: Address) -> (Address, AccountSpec) {
    (address, AccountSpec { lamports: 1_000_000, data: vec![], owner: Owner::Other(SYSTEM_PROGRAM_ID) })
}

/// Instruction data: a discriminator, a `u64` and a `u8`.
pub fn checked_data(discriminator: u8, amount: u64, decimals: u8) -> Vec<u8> {
    let mut data = amount_data(discriminator, amount);
    data.push(decimals);
    data
}

/// Instruction data: a discriminator followed by a `u64`.
pub fn amount_data(discriminator: u8, amount: u64) -> Vec<u8> {
    let mut data = vec![discriminator];
    data.extend_from_slice(&amount.to_le_bytes());
    data
}

/// A mint with two token accounts of the same owner, the common starting point.
pub struct Fixture {
    pub owner: Keypair,
    pub mint_authority: Keypair,
    pub freeze_authority: Keypair,
    pub mint_address: Address,
    pub mint: Mint,
    pub source_address: Address,
    pub source: TokenAccount,
    pub destination_address: Address,
    pub destination: TokenAccount,
}

impl Fixture {
    pub fn new() -> Self {
        let owner = Keypair::new();
        let mint_authority = Keypair::new();
        let freeze_authority = Keypair::new();
        let mint_address = Address::new_unique();
        let account = |amount| TokenAccount {
            mint: mint_address,
            owner: owner.pubkey(),
            amount,
            delegate: None,
            state: 1,
            native: None,
            delegated_amount: 0,
            close_authority: None,
        };
        Self {
            mint: Mint {
                authority: Some(mint_authority.pubkey()),
                supply: 1_005,
                decimals: 6,
                initialized: 1,
                freeze_authority: Some(freeze_authority.pubkey()),
            },
            source: account(1_000),
            destination: account(5),
            source_address: Address::new_unique(),
            destination_address: Address::new_unique(),
            mint_address,
            owner,
            mint_authority,
            freeze_authority,
        }
    }

    pub fn with(mut self, edit: impl FnOnce(&mut Self)) -> Self {
        edit(&mut self);
        self
    }

    /// Makes a fresh delegate with the given allowance on the source; returns its key.
    pub fn delegate(&mut self, allowance: u64) -> Keypair {
        let delegate = Keypair::new();
        self.source.delegate = Some(delegate.pubkey());
        self.source.delegated_amount = allowance;
        delegate
    }

    pub fn source_account(&self) -> (Address, AccountSpec) {
        token_account(self.source_address, &self.source, RENT_EXEMPT_LAMPORTS)
    }

    pub fn destination_account(&self) -> (Address, AccountSpec) {
        token_account(self.destination_address, &self.destination, RENT_EXEMPT_LAMPORTS)
    }

    pub fn mint_account(&self) -> (Address, AccountSpec) {
        mint_account(self.mint_address, &self.mint)
    }
}

/// Every instruction but `Batch`.
fn single() -> Vec<(&'static str, Vec<Scenario>)> {
    vec![
        ("Transfer", transfer::all()),
        ("TransferChecked", transfer_checked::all()),
        ("MintTo", mint_to::all()),
        ("Burn", burn::all()),
        ("CloseAccount", close_account::all()),
        ("Approve", approve::approve()),
        ("ApproveChecked", approve::approve_checked()),
        ("Revoke", approve::revoke()),
        ("FreezeAccount, ThawAccount", toggle_state::all()),
        ("SetAuthority", set_authority::all()),
        ("InitializeMint2", initialize_mint::all()),
        ("InitializeAccount3", initialize_account::all()),
        ("InitializeMint", initialize_mint::legacy()),
        ("InitializeAccount, InitializeAccount2", initialize_account::legacy()),
        ("InitializeImmutableOwner", initialize_account::immutable_owner()),
        ("InitializeMultisig, InitializeMultisig2", initialize_multisig::all()),
        ("SyncNative", native::sync_native()),
        ("UnwrapLamports", native::unwrap_lamports()),
        ("WithdrawExcessLamports", native::withdraw_excess_lamports()),
        ("GetAccountDataSize", query::get_account_data_size()),
        ("AmountToUiAmount", query::amount_to_ui_amount()),
        ("UiAmountToAmount", query::ui_amount_to_amount()),
    ]
}

pub fn all() -> Vec<(&'static str, Vec<Scenario>)> {
    let mut groups = single();
    groups.push(("Batch", batch::all()));
    groups.push(("Batch of one", batch::wrapped(single())));
    groups
}
