import Init

example : Nat.pow 0 0 = 1 := rfl
example : Nat.pow 2 32 = 4294967296 := rfl
example : Nat.pow 2 63 = 9223372036854775808 := rfl
example : Nat.pow 2 64 = 18446744073709551616 := rfl
example : Nat.pow 3 41 = 36472996377170786403 := rfl

example (base exponent : Nat) :
    Nat.pow base (Nat.succ exponent) = Nat.mul (Nat.pow base exponent) base := rfl
example (number : Nat) (bound : number < UInt32.size) : BitVec 32 :=
  BitVec.ofNatLT number bound

namespace Forged
def pow (base exponent : Nat) : Nat := base * exponent
example : pow 2 32 ≠ 4294967296 := by decide
example : pow 0 0 ≠ 1 := by decide
def step (base previous : Nat) : Nat := previous + base
example : step 2 1 = 3 := rfl
example : step 2 1 ≠ Nat.pow 2 1 := by decide
end Forged
