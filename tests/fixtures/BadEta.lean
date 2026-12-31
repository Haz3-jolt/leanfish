theorem etaCaptured (g : Prop → Prop → Prop) (P : (Prop → Prop) → Prop)
    (y : Prop) (h : P (g y)) : P (fun x => g x x) := h
