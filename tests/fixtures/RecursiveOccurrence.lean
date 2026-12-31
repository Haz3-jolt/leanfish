inductive Branch (A : Type u) : Type u where
  | leaf
  | node (children : A → Branch A)

inductive Sprout (A : Type u) (B : A → Type u) : A → Type u where
  | leaf (a : A) : Sprout A B a
  | node (a : A) (first : Sprout A B a)
      (children : (x : A) → B x → Sprout A B x) : Sprout A B a

inductive Grove (A : Type u) : Type u where
  | leaf
  | next (previous : Grove A)
  | join (first : Grove A) (label : A) (children : A → A → Grove A)
