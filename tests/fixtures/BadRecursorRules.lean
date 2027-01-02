import RecursorRules

example (value : Option Token) :
    Token.rec (motive := fun _ => Option Token) value .issue = some .issue := rfl

example (bit : Bool) : Flag.rec (motive := fun _ => Bool) id (.pack bit) = true := rfl

example (base : β) (step : Fork α → α → Fork α → β → β → β) (left right : Fork α) (label : α) :
    visit base step (.pair left label right) =
    step left label right (visit base step right) (visit base step left) := rfl

def repeatIssue : Token → Bool
  | .issue => repeatIssue .issue
