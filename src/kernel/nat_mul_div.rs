use crate::CheckError::{self, Unsupported};

mod fixtures;
use fixtures::{Head, NatOp, ValidatedNatOp};
#[cfg(kani)]
mod proof;
#[cfg(test)]
mod tests;

const LIMIT: CheckError = Unsupported("natural arithmetic size");

#[derive(Clone, Debug, Eq, PartialEq)]
struct Natural<const DIGITS: usize> {
    digits: [u8; DIGITS],
}

impl<const DIGITS: usize> Natural<DIGITS> {
    const ZERO: Self = Self {
        digits: [0; DIGITS],
    };

    fn decimal(bytes: &[u8]) -> Result<Self, CheckError> {
        if bytes.len() > DIGITS {
            return Err(LIMIT);
        }
        if bytes == b"0" {
            return Ok(Self::ZERO);
        }
        if bytes.is_empty() || bytes[0] == b'0' || !bytes.iter().all(u8::is_ascii_digit) {
            return Err(Unsupported("noncanonical natural"));
        }
        let mut value = Self::ZERO;
        for (place, digit) in bytes.iter().rev().enumerate() {
            value.digits[place] = digit - b'0';
        }
        Ok(value)
    }

    fn len(&self) -> usize {
        for place in (0..DIGITS).rev() {
            if self.digits[place] != 0 {
                return place + 1;
            }
        }
        0
    }

    fn product(&self, other: &Self) -> Result<Self, CheckError> {
        let rows = self.len();
        let columns = other.len();
        if rows == 0 || columns == 0 {
            return Ok(Self::ZERO);
        }
        if rows + columns - 1 > DIGITS {
            return Err(LIMIT);
        }
        let mut result = Self::ZERO;
        for row in 0..rows {
            let mut carry = 0;
            for column in 0..columns {
                let slot = &mut result.digits[row + column];
                let next = *slot + self.digits[row] * other.digits[column] + carry;
                *slot = next % 10;
                carry = next / 10;
            }
            if carry != 0 {
                let place = row + columns;
                *result.digits.get_mut(place).ok_or(LIMIT)? = carry;
            }
        }
        Ok(result)
    }

    fn at_least(&self, other: &Self, width: usize) -> bool {
        for place in (0..width).rev() {
            if self.digits[place] != other.digits[place] {
                return self.digits[place] > other.digits[place];
            }
        }
        true
    }

    fn subtract(&mut self, other: &Self, width: usize) {
        let mut borrow = 0;
        for place in 0..width {
            let diff = 10 + self.digits[place] - other.digits[place] - borrow;
            self.digits[place] = diff % 10;
            borrow = u8::from(diff < 10);
        }
    }

    fn div_rem(&self, divisor: &Self) -> (Self, Self) {
        let size = divisor.len();
        if size == 0 {
            return (Self::ZERO, self.clone());
        }
        let width = (size + 1).min(DIGITS);
        let mut quotient = Self::ZERO;
        let mut remainder = Self::ZERO;
        for place in (0..self.len()).rev() {
            for index in (1..width).rev() {
                remainder.digits[index] = remainder.digits[index - 1];
            }
            remainder.digits[0] = self.digits[place];
            while remainder.at_least(divisor, width) {
                remainder.subtract(divisor, width);
                quotient.digits[place] += 1;
            }
        }
        (quotient, remainder)
    }

    fn gcd(&self, other: &Self) -> Self {
        let mut left = self.clone();
        let mut right = other.clone();
        while right.len() != 0 {
            let remainder = left.div_rem(&right).1;
            left = right;
            right = remainder;
        }
        left
    }
}

fn dispatch<const DIGITS: usize>(
    head: Head,
    evidence: Option<&ValidatedNatOp>,
    operands: &[Option<&Natural<DIGITS>>],
) -> Result<Option<Natural<DIGITS>>, CheckError> {
    let op = evidence
        .filter(|op| op.matches(head.export, head.name))
        .ok_or(Unsupported("unverified natural operation"))?;
    let [Some(lhs), Some(rhs)] = operands else {
        return Ok(None);
    };
    reduce(op, lhs, rhs)
}

fn reduce<const DIGITS: usize>(
    op: &ValidatedNatOp,
    lhs: &Natural<DIGITS>,
    rhs: &Natural<DIGITS>,
) -> Result<Option<Natural<DIGITS>>, CheckError> {
    Ok(Some(match op.op() {
        NatOp::Mul => lhs.product(rhs)?,
        NatOp::Div => lhs.div_rem(rhs).0,
        NatOp::Mod => lhs.div_rem(rhs).1,
        NatOp::Gcd => lhs.gcd(rhs),
        NatOp::Add => return Ok(None),
    }))
}
