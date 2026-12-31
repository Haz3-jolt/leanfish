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

def EmptySignature := (motive : VoidToken → Sort u) → (t : VoidToken) → motive t

def SwitchSignature := (motive : Switch → Sort u) →
  motive Switch.off → motive Switch.on → (t : Switch) → motive t

def MissingBranch := (motive : Switch → Sort u) →
  motive Switch.off → (t : Switch) → motive t

def SwappedTags := (motive : Switch → Sort u) →
  motive Switch.on → motive Switch.off → (t : Switch) → motive t

def WrongMotive := (motive : Switch → Sort (u + 1)) →
  motive Switch.off → motive Switch.on → (t : Switch) → motive t

def LargeChoice := (motive : ChoiceProof → Type) →
  motive ChoiceProof.left → motive ChoiceProof.right → (t : ChoiceProof) → motive t

noncomputable section

def forwardVoid := @VoidToken.rec.{u}

def forwardSwitch (motive : Switch → Sort u) (off : motive Switch.off)
    (on : motive Switch.on) (t : Switch) : motive t :=
  Switch.rec (motive := motive) off on t

theorem pickOn (P Q : Prop) (h : Q) : Q :=
  (fun (R : Prop) (r : R) => r) (Switch.rec (motive := fun _ => Prop) P Q Switch.on) h

theorem pickOff (P Q : Prop) (h : P) : P :=
  (fun (R : Prop) (r : R) => r) (Switch.rec (motive := fun _ => Prop) P Q Switch.off) h

theorem pickMiddle (P Q R : Prop) (h : Q) : Q :=
  (fun (S : Prop) (s : S) => s) (Signal.rec (motive := fun _ => Prop) P Q R Signal.waitHere) h

def pickValue (A : Sort u) (left right : A) : A :=
  Switch.rec (motive := fun _ => A) left right Switch.on

example : EmptySignature.{u} := @VoidToken.rec.{u}
example : SwitchSignature.{u} := @Switch.rec.{u}

example (motive : VoidToken → Sort u) (token : VoidToken) : motive token :=
  VoidToken.rec (motive := motive) token

theorem selectedOn : Switch.rec (motive := fun _ => Switch) Switch.off Switch.on Switch.on = Switch.on := rfl
example : Signal.rec (motive := fun _ => Signal) Signal.go Signal.stop Signal.waitHere Signal.waitHere = Signal.stop := rfl
