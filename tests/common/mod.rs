#[allow(dead_code)]
pub fn decode_vec(hex: &str) -> Vec<u8> {
    let raw: Vec<u8> = hex.bytes().filter(|b| !b.is_ascii_whitespace()).collect();
    assert_eq!(raw.len() % 2, 0);
    let mut bytes = Vec::with_capacity(raw.len() / 2);
    let mut i = 0;
    while i < raw.len() {
        let hi = (raw[i] as char).to_digit(16).unwrap() as u8;
        let lo = (raw[i + 1] as char).to_digit(16).unwrap() as u8;
        bytes.push((hi << 4) | lo);
        i += 2;
    }
    bytes
}

pub fn decode<const N: usize>(hex: &str) -> [u8; N] {
    decode_vec(hex).try_into().unwrap()
}
