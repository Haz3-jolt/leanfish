inductive Branch (A : Type u) : Type u where
  | leaf
  | node (children : Branch A → A)
