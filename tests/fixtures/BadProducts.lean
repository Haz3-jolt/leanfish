theorem wrongArgument (f : ∀ X : Prop, X → X) (P Q : Prop) (h : Q) : P := f P h

theorem wrongDomain (P : Prop) (h : P) (_f : h → P) : P := h

theorem wrongBody (P : Prop) (h : P) (_f : ∀ x : P, x) : P := h

theorem wrongLevel.{u,v} (A : Sort u) (B : Sort v)
    (T : Sort (max u v) → Prop) (h : ∀ X, T X) : T (A → B) := h (A → B)
