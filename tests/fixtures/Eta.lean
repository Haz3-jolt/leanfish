theorem etaPlain (f : Prop → Prop) (P : (Prop → Prop) → Prop)
    (h : P f) : P (fun x => f x) := h

theorem etaDependent (A : Type) (B : A → Type) (f : (x : A) → B x)
    (P : ((x : A) → B x) → Prop) (h : P (fun x => f x)) : P f := h

theorem etaOuter (g : Prop → Prop → Prop) (P : (Prop → Prop) → Prop)
    (y : Prop) (h : P (g y)) : P (fun x => g y x) := h
