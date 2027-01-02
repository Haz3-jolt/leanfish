pub(crate) fn cancellation_limit(literal: &[u8], successor_left: bool) -> Option<usize> {
    let value = std::str::from_utf8(literal).ok()?.parse::<usize>().ok()?;
    value.checked_add(usize::from(successor_left))
}

pub(crate) fn increment_with_carry(digits: &mut [u8]) -> bool {
    for digit in digits.iter_mut().rev() {
        if *digit != b'9' {
            *digit += 1;
            return false;
        }
        *digit = b'0';
    }
    true
}

pub(crate) fn compare(left: &[u8], right: &[u8]) -> Option<bool> {
    for digits in [left, right] {
        if digits.is_empty()
            || (digits.len() > 1 && digits[0] == b'0')
            || !digits.iter().all(u8::is_ascii_digit)
        {
            return None;
        }
    }
    if left.len() != right.len() {
        return Some(left.len() < right.len());
    }
    for (first, second) in left.iter().zip(right) {
        if first != second {
            return Some(first < second);
        }
    }
    Some(true)
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(5)]
fn decimal_comparison() {
    fn canonical() -> ([u8; 2], usize, u8) {
        let digits: [u8; 2] = kani::any();
        kani::assume(digits[0].is_ascii_digit() && digits[1].is_ascii_digit());
        let tens = digits[0] - b'0';
        let ones = digits[1] - b'0';
        (digits, usize::from(tens == 0), tens * 10 + ones)
    }
    let (mut first, start, left) = canonical();
    let (second, offset, right) = canonical();
    assert_eq!(
        compare(&first[start..], &second[offset..]),
        Some(left <= right)
    );
    let digits = &mut first[start..];
    assert_eq!(cancellation_limit(digits, false), Some(usize::from(left)));
    assert_eq!(
        cancellation_limit(digits, true),
        Some(usize::from(left) + 1)
    );
    let carry = increment_with_carry(digits);
    let mut value = u16::from(carry);
    for digit in digits.iter() {
        assert!(digit.is_ascii_digit());
        value = value * 10 + u16::from(*digit - b'0');
    }
    assert!(carry || digits[0] != b'0');
    assert_eq!(value, u16::from(left) + 1);
    kani::cover!(left == 99 && right == 0);
    kani::cover!(left == right && left > 9);
}
