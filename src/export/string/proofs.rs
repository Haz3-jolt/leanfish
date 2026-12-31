use super::*;

fn prelude() -> CheckedPrelude {
    let string = NameId(kani::any());
    let byte_array = NameId(kani::any());
    kani::assume(string != byte_array);
    CheckedPrelude { string, byte_array }
}

#[kani::proof]
#[kani::unwind(6)]
fn scalar_and_typing() {
    let scalar: char = kani::any();
    let code = u32::from(scalar);
    let checked = prelude();
    let available: bool = kani::any();
    let literal = Literal::Text(String::from(scalar));
    let result = literal.infer(available.then_some(&checked));
    assert_eq!(result.is_ok(), available);
    let Ok(typed) = result else {
        kani::cover!(code > 0xffff);
        return;
    };
    assert_eq!(typed.ty, checked.string);
    let (length, prefix) = match code {
        0..=0x7f => (1, 0),
        0x80..=0x7ff => (2, 0xc0),
        0x800..=0xffff => (3, 0xe0),
        _ => (4, 0xf0),
    };
    assert_eq!(typed.bytes.len(), length);
    let mut rest = code;
    for index in (1..length).rev() {
        assert_eq!(u32::from(typed.bytes[index]), 0x80 | (rest & 63));
        rest >>= 6;
    }
    assert_eq!(u32::from(typed.bytes[0]), prefix | rest);
    kani::cover!(code == 0);
    kani::cover!(code == 0xe9);
    kani::cover!(code == 0x10ffff);
}

#[kani::proof]
#[kani::unwind(6)]
fn hex_and_typing() {
    let input: [u8; 4] = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= input.len());
    let mut valid = len % 2 == 0;
    let mut expected = [0u8; 2];
    for index in 0..len {
        let byte = input[index];
        valid &= byte.is_ascii_hexdigit() && !byte.is_ascii_uppercase();
        let digit = char::from(byte).to_digit(16).unwrap_or(0);
        expected[index / 2] = expected[index / 2] * 16 + digit as u8;
    }
    let result = Literal::from_hex(&input[..len]);
    assert_eq!(result.is_some(), valid);
    let Some(literal) = result else {
        kani::cover!(len == 4);
        return;
    };
    let checked = prelude();
    let available: bool = kani::any();
    let result = literal.infer(available.then_some(&checked));
    assert_eq!(result.is_ok(), available);
    let Ok(typed) = result else {
        kani::cover!(len == 0);
        return;
    };
    assert_eq!(typed.ty, checked.byte_array);
    assert_eq!(typed.bytes.len(), len / 2);
    for index in 0..len / 2 {
        assert_eq!(typed.bytes[index], expected[index]);
    }
    kani::cover!(len == 4 && expected == [0, 255]);
}
