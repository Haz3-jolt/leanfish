inductive Hollow : Type

inductive Sprout (α : Type u) : Type u where
  | seed (value : α)
  | grow (child : Sprout α)

inductive Truce : Prop where
  | left
  | right
