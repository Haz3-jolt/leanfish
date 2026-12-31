opaque Hidden : Type := Prop
def same (x : Hidden) : Hidden := x

opaque keepLeft (P _Q : Prop) : Prop := P
opaque useLeft (P : Prop) : Prop := keepLeft P P

def identityAt.{u} (A : Sort u) (x : A) : A := x
opaque hiddenId.{v} : ∀ (A : Sort v), A → A := identityAt.{v}
theorem atProp : ∀ (P : Prop), P → P := hiddenId.{0}
