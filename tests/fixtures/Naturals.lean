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
