inductive Parcel (α : Type) where
  | pack (value : α)

inductive Rose (α : Type) where
  | leaf (value : α)
  | node (child : Parcel (Rose α))

#print Rose.rec_1

example {α : Type} (value : Rose α) : Parcel (Rose α) := Parcel.pack value

inductive Probe (α : Type) (predicate : α → Prop) : Prop where
  | hit (index : α)

inductive Chain (α : Type) : α → Prop where
  | stop (index : α) : Chain α index
  | step (index : α) (witness : Probe α (fun localIndex => Chain α localIndex)) : Chain α index

#print Chain.rec_1
