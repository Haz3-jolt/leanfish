import StructureEta

example (α : Type) (x : Parcel α) (other : α) : Parcel.mk other = x := Eq.refl x

example (α : Type) (x : IndexedParcel α true) :
    IndexedParcel.mk (unpack x) = x := Eq.refl x

example (α : Type) (f : ParcelFn α) : @Parcel.mk α = f := Eq.refl f
