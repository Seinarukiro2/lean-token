use solana_address::Address;

/// Rent-exempt minimum under LiteSVM's default rent: 5,080 lamports per byte.
pub const fn rent_exempt(data_len: usize) -> u64 {
    (128 + data_len as u64) * 5_080
}

pub const RENT_EXEMPT_LAMPORTS: u64 = rent_exempt(TokenAccount::LEN);

#[derive(Clone, Copy)]
pub struct TokenAccount {
    pub mint: Address,
    pub owner: Address,
    pub amount: u64,
    pub delegate: Option<Address>,
    pub state: u8,
    /// `Some(reserve)` marks a wrapped-SOL account.
    pub native: Option<u64>,
    pub delegated_amount: u64,
    pub close_authority: Option<Address>,
}

impl TokenAccount {
    pub const LEN: usize = 165;

    pub fn pack(&self) -> Vec<u8> {
        let mut data = vec![0u8; Self::LEN];
        data[0..32].copy_from_slice(self.mint.as_ref());
        data[32..64].copy_from_slice(self.owner.as_ref());
        data[64..72].copy_from_slice(&self.amount.to_le_bytes());
        if let Some(delegate) = self.delegate {
            data[72] = 1;
            data[76..108].copy_from_slice(delegate.as_ref());
        }
        data[108] = self.state;
        if let Some(reserve) = self.native {
            data[109] = 1;
            data[113..121].copy_from_slice(&reserve.to_le_bytes());
        }
        data[121..129].copy_from_slice(&self.delegated_amount.to_le_bytes());
        if let Some(close_authority) = self.close_authority {
            data[129] = 1;
            data[133..165].copy_from_slice(close_authority.as_ref());
        }
        data
    }
}

pub struct Multisig {
    pub required: u8,
    pub signers: Vec<Address>,
    pub initialized: u8,
}

impl Multisig {
    pub const LEN: usize = 355;

    pub fn pack(&self) -> Vec<u8> {
        let mut data = vec![0u8; Self::LEN];
        data[0] = self.required;
        data[1] = self.signers.len() as u8;
        data[2] = self.initialized;
        for (index, signer) in self.signers.iter().enumerate() {
            data[3 + 32 * index..35 + 32 * index].copy_from_slice(signer.as_ref());
        }
        data
    }
}

#[derive(Clone, Copy)]
pub struct Mint {
    pub authority: Option<Address>,
    pub supply: u64,
    pub decimals: u8,
    pub initialized: u8,
    pub freeze_authority: Option<Address>,
}

impl Mint {
    pub const LEN: usize = 82;

    pub fn pack(&self) -> Vec<u8> {
        let mut data = vec![0u8; Self::LEN];
        if let Some(authority) = self.authority {
            data[0] = 1;
            data[4..36].copy_from_slice(authority.as_ref());
        }
        data[36..44].copy_from_slice(&self.supply.to_le_bytes());
        data[44] = self.decimals;
        data[45] = self.initialized;
        if let Some(freeze_authority) = self.freeze_authority {
            data[46] = 1;
            data[50..82].copy_from_slice(freeze_authority.as_ref());
        }
        data
    }
}
