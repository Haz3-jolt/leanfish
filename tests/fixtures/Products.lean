theorem useProduct (f : ∀ X : Prop, X → X) (P : Prop) (h : P) : P := f P h

theorem underProduct (F : (Prop → Prop) → Prop) (g : ∀ a, F a) :
    F (fun P => P → P) := g (fun P => P → P)

theorem productLevel.{u,v} (A : Sort u) (B : Sort v)
    (T : Sort (imax u v) → Prop) (h : ∀ X, T X) : T (A → B) := h (A → B)

theorem proofConversion (P : Prop) (a b : P) (F : P → Prop) (h : F a) : F b := h

def keepPredicate (f : Prop → Prop) : Prop → Prop := f

def appliedDomain : Type := ∀ _ : @id Type Prop, Prop

def appliedBody : Prop := ∀ P : Prop, @id Prop P
