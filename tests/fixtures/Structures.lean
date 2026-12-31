structure Parcel (α : Type u) where
  contents : α

structure Combine (α : Type u) where
  operation : α → α → α

def unpack.{u} (α : Type u) (value : α) : α :=
  @Parcel.rec.{u+1, u} α (fun _ => α) (fun item => item) (Parcel.mk value)

example (α : Type u) (value : α) : unpack α value = value := rfl
