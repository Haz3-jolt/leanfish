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
