inductive Tally : Type where
  | start
  | tick (previous : Tally)

noncomputable def tallyFold {β : Type v} (base : β) (step : β → β) (value : Tally) : β :=
  Tally.rec (motive := fun _ => β) base (fun _ result => step result) value

inductive Strand (α : Type u) : Type u where
  | empty
  | link (head : α) (tail : Strand α)

noncomputable def strandFold {α : Type u} {β : Type v} (base : β) (step : α → β → β)
    (value : Strand α) : β :=
  Strand.rec (motive := fun _ => β) base (fun head _ result => step head result) value

inductive Canopy (α β : Type u) : Type u where
  | leaf (label : α)
  | fork (left : Canopy α β) (label : β) (right : Canopy α β)

example (base : β) (step : β → β) : tallyFold base step .start = base := rfl

example (base : β) (step : β → β) (n : Tally) :
    tallyFold base step (.tick n) = step (tallyFold base step n) := rfl

example (base : β) (step : α → β → β) : strandFold base step .empty = base := rfl

example (base : β) (step : α → β → β) (head : α) (tail : Strand α) :
    strandFold base step (.link head tail) = step head (strandFold base step tail) := rfl
