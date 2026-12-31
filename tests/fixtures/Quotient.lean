universe u v
variable {α : Sort u} {r : α → α → Prop} {β : Sort v}

def makeClass : α → Quot r := Quot.mk r

theorem liftClass (f : α → β) (h : ∀ a b, r a b → f a = f b) (a : α) :
    Quot.lift f h (Quot.mk r a) = f a := rfl

theorem indClass (p : Quot r → Prop) (h : ∀ a, p (Quot.mk r a)) (a : α) :
    @Quot.ind α r p h (Quot.mk r a) = h a := rfl
