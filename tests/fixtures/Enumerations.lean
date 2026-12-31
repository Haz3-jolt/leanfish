universe u

inductive VoidToken : Type

inductive Switch : Type where
  | off
  | on

inductive Signal : Type where
  | stop
  | waitHere
  | go

inductive ChoiceProof : Prop where
  | left
  | right

example (motive : VoidToken → Sort u) (token : VoidToken) : motive token :=
  VoidToken.rec (motive := motive) token

example : Switch.rec (motive := fun _ => Switch) Switch.on Switch.off Switch.on = Switch.off := rfl
example : Signal.rec (motive := fun _ => Signal) Signal.go Signal.stop Signal.waitHere Signal.waitHere = Signal.stop := rfl
