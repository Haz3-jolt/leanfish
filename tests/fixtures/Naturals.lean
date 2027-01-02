def rawZero : Nat := nat_lit 0
def rawOne : Nat := nat_lit 1
def rawTwo : Nat := nat_lit 2
def rawBig : Nat := nat_lit 340282366920938463463374607431768211456
def rawNext : Nat := nat_lit 340282366920938463463374607431768211457

def ctorZero : Nat := Nat.zero
def ctorOne : Nat := Nat.succ Nat.zero
def ctorTwo : Nat := Nat.succ (Nat.succ Nat.zero)

def beforeNat (value : Prop) := value

theorem transportZero (family : Nat → Prop) (point : family (nat_lit 0)) :
    family Nat.zero := point

inductive Pretender where
  | zero
  | succ (left right : Pretender)

theorem recZero (p : Nat → Prop) (h : p (nat_lit 8)) :
    p (Nat.rec (motive := fun _ => Nat) (nat_lit 8) (fun n _ => n) (nat_lit 0)) := h

theorem recPositive (p : Nat → Prop) (h : p (nat_lit 5)) :
    p (Nat.rec (motive := fun _ => Nat) (nat_lit 2) (fun _ ih => Nat.succ ih) (nat_lit 3)) := h

theorem recDependent (p : Nat → Type) (z : p Nat.zero)
    (s : (n : Nat) → p n → p (Nat.succ n)) (q : p (nat_lit 2) → Prop)
    (h : q (s (nat_lit 1) (s Nat.zero z))) : q (Nat.rec (motive := p) z s (nat_lit 2)) := h

theorem recLarge (p : Nat → Prop) (h : p (nat_lit 9999999999999999999999999999999999999999)) :
    p (Nat.rec (motive := fun _ => Nat → Nat) (fun n => n) (fun n _ _ => n)
      (nat_lit 10000000000000000000000000000000000000000) (nat_lit 3)) := h

theorem recBoundary (p : Nat → Prop) (h : p (nat_lit 4294967295)) :
    p (Nat.rec (motive := fun _ => Nat) Nat.zero (fun n _ => n) (nat_lit 4294967296)) := h

inductive OptionalField where
  | mk (value : Nat := Nat.zero)
