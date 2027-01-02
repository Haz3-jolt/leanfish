inductive Token where
  | issue

inductive Flag where
  | pack (bit : Bool)

inductive Fork (α : Type u) where
  | tip
  | pair (left : Fork α) (label : α) (right : Fork α)

mutual
  inductive West where
    | link (next : East)
  inductive East where
    | stop
    | back (next : West)
end

example (value : Option Token) :
    Token.rec (motive := fun _ => Option Token) value .issue = value := rfl

example (bit : Bool) : Flag.rec (motive := fun _ => Bool) id (.pack bit) = bit := rfl

noncomputable def visit {α : Type u} (base : β)
    (step : Fork α → α → Fork α → β → β → β) (tree : Fork α) : β :=
  Fork.rec (motive := fun _ => β) base step tree

example (base : β) (step : Fork α → α → Fork α → β → β → β) (left right : Fork α) (label : α) :
    visit base step (.pair left label right) =
    step left label right (visit base step left) (visit base step right) := rfl
