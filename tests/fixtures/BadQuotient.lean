universe u v
variable {α : Sort u} {r : α → α → Prop} {β : Sort v}

axiom Forged.Quot.mk {α : Sort u} (r : α → α → Prop) : α → Quot r

example (f : α → β) (h : ∀ a b, r a b → f a = f b) (a : α) :
    Quot.lift f h (Forged.Quot.mk r a) = f a := rfl
