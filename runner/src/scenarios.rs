use {
    crate::state::{Multisig, TokenAccount, RENT_EXEMPT_LAMPORTS},
    solana_address::{address, Address},
    solana_instruction::account_meta::AccountMeta,
    solana_keypair::Keypair,
    solana_signer::Signer,
};

const TOKEN_2022_ID: Address = address!("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb");
const SYSTEM_PROGRAM_ID: Address = address!("11111111111111111111111111111111");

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

/// A transfer in terms of token state; `build` lowers it to a `Scenario`.
struct Transfer {
    source_address: Address,
    destination_address: Address,
    source: TokenAccount,
    destination: TokenAccount,
    source_lamports: u64,
    amount: u64,
    authority: Address,
    authority_signer: Option<Keypair>,
}

fn token_account(address: Address, account: &TokenAccount, lamports: u64) -> (Address, AccountSpec) {
    (address, AccountSpec { lamports, data: account.pack(), owner: Owner::Program })
}

fn transfer_data(amount: u64) -> Vec<u8> {
    let mut data = vec![3u8];
    data.extend_from_slice(&amount.to_le_bytes());
    data
}

impl Transfer {
    /// 100 of 1,000 tokens, signed by the owner of the source.
    fn new() -> Self {
        let owner = Keypair::new();
        let mint = Address::new_unique();
        let account = |amount| TokenAccount {
            mint,
            owner: owner.pubkey(),
            amount,
            delegate: None,
            state: 1,
            native: None,
            delegated_amount: 0,
        };
        Self {
            source_address: Address::new_unique(),
            destination_address: Address::new_unique(),
            source: account(1_000),
            destination: account(5),
            source_lamports: RENT_EXEMPT_LAMPORTS,
            amount: 100,
            authority: owner.pubkey(),
            authority_signer: Some(owner),
        }
    }

    fn self_transfer(mut self) -> Self {
        self.destination_address = self.source_address;
        self.destination = self.source;
        self
    }

    fn by_delegate(mut self, delegated_amount: u64) -> Self {
        let delegate = Keypair::new();
        self.source.delegate = Some(delegate.pubkey());
        self.source.delegated_amount = delegated_amount;
        self.authority = delegate.pubkey();
        self.authority_signer = Some(delegate);
        self
    }

    fn unsigned(mut self) -> Self {
        self.authority_signer = None;
        self
    }

    fn build(self, name: &'static str) -> Scenario {
        let mut accounts = vec![token_account(self.source_address, &self.source, self.source_lamports)];
        if self.destination_address != self.source_address {
            accounts.push(token_account(
                self.destination_address,
                &self.destination,
                RENT_EXEMPT_LAMPORTS,
            ));
        }
        Scenario {
            name,
            accounts,
            metas: vec![
                AccountMeta::new(self.source_address, false),
                AccountMeta::new(self.destination_address, false),
                AccountMeta::new_readonly(self.authority, self.authority_signer.is_some()),
            ],
            data: transfer_data(self.amount),
            signers: self.authority_signer.into_iter().collect(),
            expect: Expect::Agree,
        }
    }

    /// `present` lists the extra accounts passed and whether each signs.
    fn build_multisig(
        mut self,
        name: &'static str,
        required: u8,
        members: &[&Keypair],
        present: &[(&Keypair, bool)],
        multisig_owner: Owner,
        initialized: u8,
    ) -> Scenario {
        let multisig_address = Address::new_unique();
        self.source.owner = multisig_address;
        self.authority = multisig_address;
        self.authority_signer = None;
        let mut scenario = self.build(name);
        scenario.accounts.push((
            multisig_address,
            AccountSpec {
                lamports: RENT_EXEMPT_LAMPORTS,
                data: Multisig {
                    required,
                    signers: members.iter().map(|member| member.pubkey()).collect(),
                    initialized,
                }
                .pack(),
                owner: multisig_owner,
            },
        ));
        for (keypair, signs) in present {
            scenario.metas.push(AccountMeta::new_readonly(keypair.pubkey(), *signs));
            let already_signing = scenario.signers.iter().any(|s| s.pubkey() == keypair.pubkey());
            if *signs && !already_signing {
                scenario.signers.push(keypair.insecure_clone());
            }
        }
        scenario
    }
}

fn basic() -> Vec<Scenario> {
    let with = |edit: fn(&mut Transfer)| {
        let mut transfer = Transfer::new();
        edit(&mut transfer);
        transfer
    };
    vec![
        Transfer::new().build("transfer"),
        with(|t| t.amount = 1_000).build("transfer entire balance"),
        with(|t| t.amount = 0).build("zero amount"),
        Transfer::new().self_transfer().build("self-transfer"),
        with(|t| t.amount = 1_001).build("insufficient funds"),
        Transfer::new().unsigned().build("missing signature"),
        with(|t| t.source.owner = Address::new_unique()).build("wrong owner"),
        with(|t| t.destination.mint = Address::new_unique()).build("mint mismatch"),
        with(|t| t.source.state = 2).build("frozen source"),
        with(|t| t.destination.state = 2).build("frozen destination"),
        with(|t| t.source.state = 0).build("uninitialized source"),
        with(|t| t.destination.state = 0).build("uninitialized destination"),
        with(|t| t.source.state = 3).build("invalid source state"),
        with(|t| t.source.state = 2).self_transfer().build("self-transfer, frozen"),
        with(|t| t.amount = 1_001).self_transfer().build("self-transfer, insufficient funds"),
        Scenario {
            expect: Expect::Stricter,
            ..with(|t| t.destination.amount = u64::MAX).build("destination balance overflow")
        },
    ]
}

fn malformed() -> Vec<Scenario> {
    let edited = |name, edit: fn(&mut Scenario)| {
        let mut scenario = Transfer::new().build(name);
        edit(&mut scenario);
        scenario
    };
    vec![
        edited("no instruction data", |s| s.data.clear()),
        edited("truncated amount", |s| s.data.truncate(5)),
        edited("trailing instruction data", |s| s.data.push(7)),
        edited("unknown instruction", |s| s.data[0] = 200),
        edited("two accounts", |s| {
            s.metas.pop();
            s.signers.clear();
        }),
        edited("source too short", |s| s.accounts[0].1.data.truncate(164)),
        edited("destination too long", |s| s.accounts[1].1.data.push(0)),
        edited("extra trailing account", |s| {
            s.metas.push(AccountMeta::new_readonly(Address::new_unique(), false))
        }),
        edited("zero amount, source not owned by program", |s| {
            s.data = transfer_data(0);
            s.accounts[0].1.owner = Owner::Other(SYSTEM_PROGRAM_ID);
        }),
        edited("zero amount, destination not owned by program", |s| {
            s.data = transfer_data(0);
            s.accounts[1].1.owner = Owner::Other(SYSTEM_PROGRAM_ID);
        }),
    ]
}

fn delegated() -> Vec<Scenario> {
    vec![
        Transfer::new().by_delegate(500).build("delegate, partial allowance"),
        Transfer::new().by_delegate(100).build("delegate, exact allowance"),
        Transfer::new().by_delegate(99).build("delegate, allowance exceeded"),
        Transfer::new().by_delegate(500).unsigned().build("delegate, missing signature"),
        Transfer::new().by_delegate(500).self_transfer().build("delegate, self-transfer"),
        {
            let mut transfer = Transfer::new();
            transfer.source.delegate = Some(Address::new_unique());
            transfer.source.delegated_amount = 500;
            transfer.build("owner transfers while delegated")
        },
    ]
}

fn wrapped_sol() -> Vec<Scenario> {
    let native = |amount: u64| {
        let mut transfer = Transfer::new();
        transfer.source.native = Some(RENT_EXEMPT_LAMPORTS);
        transfer.destination.native = Some(RENT_EXEMPT_LAMPORTS);
        transfer.source_lamports = RENT_EXEMPT_LAMPORTS + 1_000;
        transfer.amount = amount;
        transfer
    };
    vec![
        native(100).build("wrapped SOL"),
        native(1_000).build("wrapped SOL, entire balance"),
        native(100).self_transfer().build("wrapped SOL, self-transfer"),
    ]
}

fn multisig() -> Vec<Scenario> {
    let [a, b, c, outsider] = [(); 4].map(|_| Keypair::new());
    let members = [&a, &b, &c];
    let two_of_three = |name, present: &[(&Keypair, bool)]| {
        Transfer::new().build_multisig(name, 2, &members, present, Owner::Program, 1)
    };
    vec![
        two_of_three("multisig 2 of 3", &[(&a, true), (&c, true)]),
        two_of_three("multisig, all three sign", &[(&a, true), (&b, true), (&c, true)]),
        two_of_three("multisig, one signature short", &[(&b, true)]),
        two_of_three("multisig, no signer accounts", &[]),
        two_of_three("multisig, member present but unsigned", &[(&a, true), (&b, false)]),
        two_of_three("multisig, outsider does not count", &[(&a, true), (&outsider, true)]),
        two_of_three("multisig, outsider ignored", &[(&outsider, false), (&a, true), (&b, true)]),
        two_of_three("multisig, same signer passed twice", &[(&a, true), (&a, true)]),
        Transfer::new().build_multisig(
            "multisig, key registered twice",
            2,
            &[&a, &a, &b],
            &[(&a, true)],
            Owner::Program,
            1,
        ),
        Transfer::new().build_multisig(
            "multisig, uninitialized",
            2,
            &members,
            &[(&a, true), (&b, true)],
            Owner::Program,
            0,
        ),
        Transfer::new().build_multisig(
            "multisig owned by Token-2022",
            2,
            &members,
            &[(&a, true), (&b, true)],
            Owner::Other(TOKEN_2022_ID),
            1,
        ),
        Transfer::new().build_multisig(
            "multisig-sized account of another program",
            2,
            &members,
            &[(&a, true), (&b, true)],
            Owner::Other(SYSTEM_PROGRAM_ID),
            1,
        ),
        {
            let mut transfer = Transfer::new();
            transfer.amount = 0;
            transfer.build_multisig("multisig, zero amount", 1, &members, &[(&b, true)], Owner::Program, 1)
        },
    ]
}

/// One account in two roles: the runtime serializes the second as a duplicate marker.
fn aliased() -> Vec<Scenario> {
    let source_is_authority = {
        let key = Keypair::new();
        let mut transfer = Transfer::new();
        transfer.source_address = key.pubkey();
        transfer.source.owner = key.pubkey();
        transfer.authority = key.pubkey();
        transfer.authority_signer = Some(key);
        let mut scenario = transfer.build("authority is the source account");
        scenario.metas[0].is_signer = true;
        scenario
    };
    let destination_is_authority = {
        let key = Keypair::new();
        let mut transfer = Transfer::new();
        transfer.destination_address = key.pubkey();
        transfer.source.owner = key.pubkey();
        transfer.authority = key.pubkey();
        transfer.authority_signer = Some(key);
        let mut scenario = transfer.build("authority is the destination account");
        scenario.metas[1].is_signer = true;
        scenario
    };
    vec![source_is_authority, destination_is_authority]
}

pub fn all() -> Vec<Scenario> {
    [basic(), malformed(), delegated(), wrapped_sol(), multisig(), aliased()]
        .into_iter()
        .flatten()
        .collect()
}
