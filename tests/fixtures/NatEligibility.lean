namespace Control

noncomputable def add (left right : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) left (fun _ acc => Nat.succ acc) right

def forged (_ _ : Nat) : Nat := Nat.zero

example (left : Nat) : add left Nat.zero = left := rfl
example (left right : Nat) : add left right.succ = (add left right).succ := rfl
theorem add_eq (left right : Nat) : add left right = left + right := by
  induction right with
  | zero => rfl
  | succ _ ih => exact congrArg Nat.succ ih
example : add 2 2 = 4 := rfl
example : forged 2 2 = 0 := rfl
example : forged 2 2 ≠ add 2 2 := by intro impossible; cases impossible

noncomputable def mul (left right : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) Nat.zero (fun _ acc => add acc left) right

example (left right : Nat) : mul left right = left * right := by
  induction right with
  | zero => rfl
  | succ right ih =>
    change add (mul left right) left = left * right + left
    rw [add_eq, ih]

noncomputable def beq (left right : Nat) : Bool :=
  Nat.rec (motive := fun _ => Nat → Bool)
    (fun other => Nat.rec (motive := fun _ => Bool) true (fun _ _ => false) other)
    (fun _ ih other => Nat.rec (motive := fun _ => Bool) false (fun pred _ => ih pred) other)
    left right

example (right : Nat) : beq 0 right.succ = false := rfl
example : beq 0 0 = true := rfl
example (left : Nat) : beq left.succ 0 = false := rfl
example (left right : Nat) : beq left.succ right.succ = beq left right := rfl

noncomputable def sampled (left right : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) right
    (fun _ _ => Nat.rec (motive := fun _ => Nat) Nat.zero
      (fun _ _ => Nat.zero.succ.succ.succ.succ.succ.succ.succ) left) left

example : sampled 0 3 = Nat.lor 0 3 := rfl
example : sampled 3 4 = Nat.lor 3 4 := rfl
example : sampled 1 0 ≠ Nat.lor 1 0 := by intro impossible; cases impossible

end Control
