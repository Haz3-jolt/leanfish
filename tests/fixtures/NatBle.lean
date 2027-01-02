theorem bleFirst : Nat.ble 55297 4294967296 = true := rfl
theorem bleSecond : Nat.ble 1114113 4294967296 = true := rfl
theorem bleReverse : Nat.ble 4294967296 1114113 = false := rfl
theorem bleEqual : Nat.ble 4294967296 4294967296 = true := rfl
theorem bleWide : Nat.ble 18446744073709551616 18446744073709551615 = false := rfl
theorem bleBase (right : Nat) : Nat.ble Nat.zero right = true := rfl
theorem bleOther (left : Nat) : Nat.ble (Nat.succ left) Nat.zero = false := rfl
theorem bleOpen (left right : Nat) :
    Nat.ble (Nat.succ left) (Nat.succ right) = Nat.ble left right := rfl
theorem bleCarry : Nat.ble (Nat.succ 99999999999999999999) 99999999999999999999 = false := rfl
theorem bleClosedZero : Nat.ble Nat.zero (Nat.succ Nat.zero) = true := rfl
theorem bleLazyRight : Nat.ble Nat.zero
    (Nat.rec (motive := fun _ => Nat) Nat.zero (fun _ acc => acc) (nat_lit 1)) = true := rfl
theorem bleLazyLeft : Nat.ble
    (Nat.succ (Nat.rec (motive := fun _ => Nat) Nat.zero (fun _ acc => acc) (nat_lit 1)))
    Nat.zero = false := rfl
theorem bleLazyStep : Nat.ble (Nat.succ Nat.zero) (Nat.succ (nat_lit 37)) = true := rfl
theorem bleMixedRight : Nat.ble (nat_lit 1)
    (Nat.succ (Nat.rec (motive := fun _ => Nat) Nat.zero (fun _ acc => acc) (nat_lit 1))) = true := rfl
theorem bleMixedSteps : Nat.ble (nat_lit 2) (Nat.succ (Nat.succ (nat_lit 37))) = true := rfl
theorem bleMixedLeft : Nat.ble (Nat.succ (Nat.succ (nat_lit 37))) (nat_lit 1) = false := rfl
theorem bleMixedEqual : Nat.ble (Nat.succ Nat.zero) (nat_lit 1) = true := rfl
theorem bleMixedShort : Nat.ble (nat_lit 2) (Nat.succ Nat.zero) = false := rfl
theorem blePredecessor : Nat.ble
    (Nat.rec (motive := fun _ => Nat) Nat.zero (fun n _ => n) (nat_lit 100000000000000000001))
    (nat_lit 99999999999999999999) = false := rfl

theorem determinesComparison (op : Nat → Nat → Bool)
    (base : ∀ right, op 0 right = true)
    (other : ∀ left, op (Nat.succ left) 0 = false)
    (step : ∀ left right, op (Nat.succ left) (Nat.succ right) = op left right)
    (left right : Nat) : op left right = true ↔ left ≤ right := by
  induction left generalizing right with
  | zero => simp [base]
  | succ left ih =>
    cases right with
    | zero => simp [other]
    | succ right => rw [step, ih, Nat.succ_le_succ_iff]
