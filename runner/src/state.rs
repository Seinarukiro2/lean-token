use solana_address::Address;

pub const RENT_EXEMPT_LAMPORTS: u64 = 2_039_280;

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
