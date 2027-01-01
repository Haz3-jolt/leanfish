structure CargoPair (α : Type u) (β : Type v) where
  first : α
  second : β

structure RenamedPair (α : Type u) (β : Type v) where
  left : α
  right : β

structure BinaryOp (α : Type u) (β : Type v) (γ : Type w) where
  run : α → β → γ

structure Packed where
  carrier : Type
  value : carrier

def readSecond (pair : CargoPair α β) : β := pair.second
def readRight (pair : RenamedPair α β) : β := pair.right
def readPacked (box : Packed) : box.carrier := box.value

theorem reduceSecond {α : Type u} {β : Type v} (first : α) (second : β) :
    (CargoPair.mk first second).second = second := rfl

theorem reduceRight {α : Type u} {β : Type v} (left : α) (right : β) :
    (RenamedPair.mk left right).right = right := rfl

def chooseRight (α : Type u) (β : Type v) (left : α) (right : β) : β :=
  (RenamedPair.mk left right).right

theorem chooseRightEq (α : Type u) (β : Type v) (left : α) (right : β) :
    chooseRight α β left right = right := rfl
