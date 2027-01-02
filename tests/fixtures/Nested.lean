inductive Chain (α : Type u) where
  | nil
  | cons : α → Chain α → Chain α

inductive Tree (α β : Type) where
  | node : α → Chain (Tree α β) → Tree α β

inductive Pairs (α β : Type u) where
  | nil
  | cons : α → β → Pairs α β → Pairs α β

inductive Grove (α : Type v) where
  | node : Pairs α (Grove α) → Grove α
