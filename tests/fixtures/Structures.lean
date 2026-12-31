structure Parcel (α : Type u) where
  contents : α

structure Combine (α : Type u) where
  operation : α → α → α

noncomputable def unpack.{u} (α : Type u) (value : α) : α :=
  @Parcel.rec.{u+1, u} α (fun _ => α) (fun item => item) (Parcel.mk value)

example (α : Type u) (value : α) : unpack α value = value := rfl

noncomputable def prefer.{u,v} (α : Type v) (β : Sort u) (item : α) (fallback : β) : β :=
  @Parcel.rec.{u, v} α (fun _ => β) (fun _ => fallback) (Parcel.mk item)

example (α : Type v) (β : Sort u) (item : α) (fallback : β) :
    prefer α β item fallback = fallback := rfl
