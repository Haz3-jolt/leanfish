structure Parcel (α : Type u) where
  value : α

theorem rebuild (α : Type) (x : Parcel α) : Parcel.mk x.value = x := Eq.refl x

inductive IndexedParcel (α : Type u) : Bool → Type u where
  | mk : α → IndexedParcel α true

def unpack {α : Type} {index : Bool} (x : IndexedParcel α index) : α :=
  match x with
  | .mk value => value

def ParcelFn (α : Type) := α → Parcel α
