def scopedAlias : Nat → Nat → Nat := Nat.pow

theorem scopedZero : Nat.pow 0 0 = 1 := rfl
theorem scopedZeroBase : Nat.pow 0 5 = 0 := rfl
theorem scopedSmall : Nat.pow 3 2 = 9 := rfl
theorem scopedAliasResult : scopedAlias 5 7 = 78125 := rfl
theorem scopedBoundary : Nat.pow 4294967295 1 = 4294967295 := rfl
theorem scopedWide : Nat.pow 2 32 = 4294967296 := rfl
theorem scopedLocal : Nat.pow 2 40 = Nat.pow 4 20 := rfl
theorem scopedOpen (base : Nat) : Nat.pow base 0 = 1 := rfl
theorem scopedOverflow : Nat.pow 2 64 = 18446744073709551616 := rfl

theorem scopedProductFits (product base : Nat)
    (hp : product < 2 ^ 64) (hb : base < 2 ^ 64) : product * base < 2 ^ 128 := by
  have bound := Nat.mul_le_mul (Nat.le_pred_of_lt hp) (Nat.le_pred_of_lt hb)
  exact Nat.lt_of_le_of_lt bound (by decide)

theorem determinesPower (add mul pow : Nat → Nat → Nat)
    (az : ∀ base, add base 0 = base)
    (asuc : ∀ base index, add base (Nat.succ index) = Nat.succ (add base index))
    (mz : ∀ base, mul base 0 = 0)
    (msuc : ∀ base index, mul base (Nat.succ index) = add (mul base index) base)
    (pz : ∀ base, pow base 0 = 1)
    (psuc : ∀ base index, pow base (Nat.succ index) = mul (pow base index) base)
    (base index : Nat) : pow base index = base ^ index := by
  have sum (left right : Nat) : add left right = left + right := by
    induction right with
    | zero => exact az left
    | succ right ih => rw [asuc, ih, Nat.add_succ]
  have product (left right : Nat) : mul left right = left * right := by
    induction right with
    | zero => exact mz left
    | succ right ih => rw [msuc, sum, ih, Nat.mul_succ]
  induction index with
  | zero => exact pz base
  | succ index ih => rw [psuc, product, ih, Nat.pow_succ]
