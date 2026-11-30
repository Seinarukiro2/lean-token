use {
    super::{amount_data, Expect, Fixture, Owner, Scenario, SYSTEM_PROGRAM_ID},
    solana_address::Address,
    solana_instruction::account_meta::AccountMeta,
};

/// An instruction with `data` on an initialized mint with `decimals`.
fn build(name: impl Into<String>, decimals: u8, data: Vec<u8>) -> Scenario {
    let fixture = Fixture::new().with(|f| f.mint.decimals = decimals);
    Scenario {
        name: Box::leak(name.into().into_boxed_str()),
        accounts: vec![fixture.mint_account()],
        metas: vec![AccountMeta::new_readonly(fixture.mint_address, false)],
        data,
        signers: vec![],
        expect: Expect::Agree,
    }
}

/// What every instruction that only reads a mint rejects.
fn rejections(plain: impl Fn(&'static str) -> Scenario) -> Vec<Scenario> {
    let extra = || AccountMeta::new_readonly(Address::new_unique(), false);
    vec![
        plain("uninitialized mint").edit(|s| s.accounts[0].1.data[45] = 0),
        plain("invalid initialized flag").edit(|s| s.accounts[0].1.data[45] = 2),
        plain("mint too long").edit(|s| s.accounts[0].1.data.push(0)),
        plain("a token account for the mint").edit(|s| {
            let fixture = Fixture::new();
            s.accounts[0].1 = fixture.source_account().1;
        }),
        plain("an empty account for the mint").edit(|s| s.accounts[0].1.data.clear()),
        plain("mint of another program")
            .edit(|s| s.accounts[0].1.owner = Owner::Other(SYSTEM_PROGRAM_ID)),
        plain("no accounts").edit(|s| s.metas.clear()),
        plain("one extra account").edit(|s| s.metas.push(extra())),
        plain("three extra accounts").edit(|s| s.metas.extend([extra(), extra(), extra()])),
    ]
}

pub fn get_account_data_size() -> Vec<Scenario> {
    let plain = |name: &'static str| build(name, 6, vec![21]);
    let mut scenarios = vec![
        plain("get the size"),
        plain("trailing data").edit(|s| s.data.extend([1, 2, 3])),
        plain("writable mint").edit(|s| s.metas[0].is_writable = true),
    ];
    scenarios.extend(rejections(plain));
    scenarios
}

pub fn amount_to_ui_amount() -> Vec<Scenario> {
    let convert = |amount: u64, decimals: u8| {
        build(format!("{amount} with {decimals} decimals"), decimals, amount_data(23, amount))
    };
    let amounts = [0, 1, 7, 10, 100, 1_000_000, 1_234_500, 12_345_678_901, u64::MAX, 10_000_000_000_000_000_000];
    let mut scenarios = Vec::new();
    for decimals in [0, 1, 2, 6, 9, 19, 20, 21, 255] {
        for amount in amounts {
            scenarios.push(convert(amount, decimals));
        }
    }
    let plain = |name: &'static str| build(name, 6, amount_data(23, 1_234_500));
    scenarios.extend([
        plain("trailing data").edit(|s| s.data.push(9)),
        plain("truncated amount").edit(|s| s.data.truncate(8)),
        plain("no amount").edit(|s| s.data.truncate(1)),
        plain("truncated amount and no accounts").edit(|s| {
            s.data.truncate(8);
            s.metas.clear();
        }),
    ]);
    scenarios.extend(rejections(plain));
    scenarios
}

pub fn ui_amount_to_amount() -> Vec<Scenario> {
    let convert = |text: &[u8], decimals: u8| {
        let mut data = vec![24];
        data.extend_from_slice(text);
        build(
            format!("{:?} with {decimals} decimals", String::from_utf8_lossy(text)),
            decimals,
            data,
        )
    };
    let mut scenarios = Vec::new();
    for text in [
        "0", "1", "1.5", "1.50", "1.55", "12.345678", "12.3456789", "0.000001", "0.0000001",
        ".5", "5.", ".", "", "..", "1.2.3", "1..", "+", "+5", "+5.5", "+.5", ".+5", "+.", "-5",
        "-", "5-", " 5", "5 ", "1e3", "0x10", "00012", "000.000", ".000", "0.000", "+0.0",
        "1.000000", "1.0000001", "18446744073709551615", "18446744073709551616",
        "18446744073709.551615", "18446744073709.551616", "1844674407370955161.5",
        "99999999999999999999", "٥", "1٥", "5€", "😀", "1,5",
    ] {
        for decimals in [0, 1, 6] {
            scenarios.push(convert(text.as_bytes(), decimals));
        }
    }
    for (text, decimals) in [
        ("2", 19), ("2", 20), ("0", 255), ("1", 255), ("+", 2), ("+", 1), (".+", 1), (".+", 2),
        (".+0", 3), ("0.5", 255), ("18.446744073709551615", 18), ("18.446744073709551616", 18),
        ("184", 17), ("185", 17), ("abc", 254), ("abc", 255), ("ab", 255),
    ] {
        scenarios.push(convert(text.as_bytes(), decimals));
    }
    let zeros = |count: usize, tail: &str| format!("{}{tail}", "0".repeat(count));
    scenarios.extend([
        convert(zeros(256, "7").as_bytes(), 0).edit(|s| s.name = "257 digits with 0 decimals"),
        convert(zeros(257, "7").as_bytes(), 0).edit(|s| s.name = "258 digits with 0 decimals"),
        convert(zeros(250, "7.5").as_bytes(), 6).edit(|s| s.name = "251 digits with 6 decimals"),
        convert(zeros(251, "7.5").as_bytes(), 6).edit(|s| s.name = "252 digits with 6 decimals"),
        convert(format!("1.5{}", "0".repeat(200)).as_bytes(), 1)
            .edit(|s| s.name = "200 trailing zeros with 1 decimal"),
    ]);
    let invalid: [(&'static str, &[u8]); 14] = [
        ("a continuation byte alone", &[0x80]),
        ("an overlong two-byte form", &[0xC0, 0x80]),
        ("an overlong three-byte form", &[0xE0, 0x80, 0x80]),
        ("a surrogate", &[0xED, 0xA0, 0x80]),
        ("the last code point before the surrogates", &[0xED, 0x9F, 0xBF]),
        ("an overlong four-byte form", &[0xF0, 0x80, 0x80, 0x80]),
        ("the last code point", &[0xF4, 0x8F, 0xBF, 0xBF]),
        ("past the last code point", &[0xF4, 0x90, 0x80, 0x80]),
        ("a lead byte that never occurs", &[0xF5, 0x80, 0x80, 0x80]),
        ("a character cut short", &[b'1', 0xE2, 0x82]),
        ("a lead byte where a continuation belongs", &[0xE2, 0x82, 0xE2]),
        ("0xFF", &[0xFF]),
        ("a digit, then an invalid byte", &[b'5', 0xFF]),
        ("a NUL", &[0]),
    ];
    for (name, bytes) in invalid {
        scenarios.push(convert(bytes, 6).edit(|s| s.name = name));
    }
    scenarios.push(convert(&[0xFF], 6).edit(|s| {
        s.name = "invalid text and no accounts";
        s.metas.clear();
    }));
    let plain = |name: &'static str| convert(b"1.5", 6).edit(|s| s.name = name);
    scenarios.extend(rejections(plain));
    scenarios
}
