theorem transportProof (P : Prop) (a b : P) (F : P → Prop) (h : F a) : F b := h

theorem reducedProof (P : Prop) (a : P) (b : id P)
    (F : P → Prop) (h : F a) : F b := h

theorem proofUnderBinder (A : Type) (a b : A) (P : Prop) (F : P → Prop)
    (h : A → P) : F (h a) → F (h b) := fun x => x

theorem proofWithReducedSort (P : id Prop) (a b : P) (F : P → Prop) (h : F a) : F b := h
