theorem transportData (A : Type) (a b : A) (F : A → Prop) (h : F a) : F b := h

theorem transportPropositions (P Q : Prop) (F : Prop → Prop) (h : F P) : F Q := h

theorem unrelatedProofs (P Q : Prop) (a : P) (b : Q) (F : (R : Prop) → R → Prop)
    (h : F P a) : F Q b := h
