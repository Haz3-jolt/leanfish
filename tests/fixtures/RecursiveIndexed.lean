inductive Shift (a : Prop) : Prop → Prop where
  | step (q p : Prop) (prev : Shift a p) : Shift a q

inductive Carry (α : Type) : (β : Type) → β → Prop where
  | start (x : α) : Carry α α x
  | step (β : Type) (x : α) (y : β) (prev : Carry α α x) : Carry α β y

inductive Stride (α : Type) (a : α) : α → Type where
  | start : Stride α a a
  | step (q p : α) (prev : Stride α a p) : Stride α a q
