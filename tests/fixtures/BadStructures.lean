inductive Hidden (α : Type u) : Type u where
  | mk (field : Hidden α → α)

inductive Small (α : Type (u + 1)) : Type u where
  | mk (field : α)
