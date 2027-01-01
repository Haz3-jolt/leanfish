structure Duo (α : Type u) (β : Type v) where
  first : α
  second : β

def choose (α : Type u) (β : Type v) (a : α) (b : β) : β := (Duo.mk a b).second

theorem selection (α : Type u) (β : Type v) (a : α) (b : β) :
    choose α β a b = b := rfl

inductive Route (α : Type u) : α → α → Type u where
  | stop (a : α) : Route α a a
  | join (a b c : α) (left : Route α a b) (right : Route α b c) : Route α a c
  | many (a b : α) (branches : (c : α) → Route α b c) : Route α a b

mutual
  inductive Stem (α : Type u) where
    | sprout (a : α)
    | grow (twigs : Twigs α)
  inductive Twigs (α : Type u) where
    | empty
    | add (head : Stem α) (tail : Twigs α)
end

inductive Evidence (p q : Prop) : Prop where
  | both (h : p) (k : q)

inductive Choice (α : Type u) (β : Type v) where
  | left (a : α)
  | right (b : β)

structure Bundle (α : Type u) (β : α → Type v) where
  key : α
  value : β key
  history : List α

mutual
  inductive Walk (α : Type u) : α → Type u where
    | endAt (a : α) : Walk α a
    | hop (a b : α) (step : Passage α a b) : Walk α a
  inductive Passage (α : Type u) : α → α → Type u where
    | wrap (a b : α) (walk : Walk α b) : Passage α a b
end
