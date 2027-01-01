def rawZero : Nat := nat_lit 0
def rawOne : Nat := nat_lit 1
def rawTwo : Nat := nat_lit 2
def rawBig : Nat := nat_lit 340282366920938463463374607431768211456
def rawNext : Nat := nat_lit 340282366920938463463374607431768211457

def ctorZero : Nat := Nat.zero
def ctorOne : Nat := Nat.succ Nat.zero
def ctorTwo : Nat := Nat.succ (Nat.succ Nat.zero)

example : rawZero = ctorZero := rfl
example : rawOne = ctorOne := rfl
example : rawTwo = ctorTwo := rfl
example : rawNext = Nat.succ rawBig := rfl

def beforeNat (value : Prop) := value

theorem transportZero (family : Nat → Prop) (point : family (nat_lit 0)) :
    family Nat.zero := point

theorem transportTwo (family : Nat → Prop) (point : family (nat_lit 2)) :
    family (Nat.succ (Nat.succ Nat.zero)) := point

theorem transportBig (family : Nat → Prop)
    (point : family (Nat.succ (nat_lit 340282366920938463463374607431768211456))) :
    family (nat_lit 340282366920938463463374607431768211457) := point

theorem applyTwo (family : Nat → Nat → Prop) (point : family (nat_lit 2) Nat.zero)
    (consume : family (Nat.succ (Nat.succ Nat.zero)) Nat.zero → family Nat.zero Nat.zero) :
    family Nat.zero Nat.zero := consume point

inductive Pretender where
  | zero
  | succ (left right : Pretender)
