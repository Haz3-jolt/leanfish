import UnitLike

theorem badFlag (P : Flag → Prop) (x y : Flag) (h : P x) : P y := h

theorem badResult (P : (U → Bool) → Prop) (x y : U → Bool) (h : P x) : P y := h

theorem badIndex (P : Indexed true → Prop) (x y : Indexed true) (h : P x) : P y := h

theorem badNoEta (P : NoEta → Prop) (x y : NoEta) (h : P x) : P y := h
