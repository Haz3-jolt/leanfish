#[path = "../src/kernel/product/native/ble.rs"]
mod ble;

#[test]
fn mixed_cancellation() {
    for literal in 0..=110_usize {
        let digits = literal.to_string();
        let left = ble::cancellation_limit(digits.as_bytes(), true).unwrap();
        let right = ble::cancellation_limit(digits.as_bytes(), false).unwrap();
        for successors in 1..=111_usize {
            assert_eq!(successors >= left, successors > literal);
            assert_eq!(successors >= right, literal <= successors);
        }
    }
    let max = usize::MAX.to_string();
    assert_eq!(ble::cancellation_limit(max.as_bytes(), true), None);
    assert_eq!(
        ble::cancellation_limit(max.as_bytes(), false),
        Some(usize::MAX)
    );
    assert_eq!(ble::cancellation_limit(&[b'9'; 1024], false), None);
}

#[test]
fn closed_nat_ble() {
    for left in 0..=110_u32 {
        let mut digits = left.to_string().into_bytes();
        if ble::increment_with_carry(&mut digits) {
            digits.insert(0, b'1');
        }
        assert_eq!(digits, (left + 1).to_string().as_bytes());
        for right in 0..=110_u32 {
            assert_eq!(
                ble::compare(left.to_string().as_bytes(), right.to_string().as_bytes()),
                Some(left <= right)
            );
        }
    }
    assert_eq!(ble::compare(b"55297", b"4294967296"), Some(true));
    assert_eq!(ble::compare(b"1114113", b"4294967296"), Some(true));
    assert_eq!(ble::compare(b"4294967296", b"1114113"), Some(false));
    let wide = [b'9'; 1024];
    assert_eq!(ble::compare(&wide, &wide), Some(true));
    assert_eq!(ble::compare(&wide, &wide[1..]), Some(false));
    for malformed in [b"".as_slice(), b"00", b"01", b"1x", b"-1"] {
        assert_eq!(ble::compare(malformed, b"0"), None);
        assert_eq!(ble::compare(b"0", malformed), None);
    }
}
