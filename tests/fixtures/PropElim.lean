inductive SealedProof (P : Prop) : Prop where
  | intro (h : P)

noncomputable def fromProof {P : Prop} {α : Sort u} (a : α) (s : SealedProof P) : α :=
  SealedProof.rec (motive := fun _ => α) (fun _ => a) s

inductive Secret (α : Type) : Prop where
  | intro (value : α)

theorem fromSecret {α : Type} (s : Secret α) (P : Prop) (k : α → P) : P :=
  Secret.rec (motive := fun _ => P) k s

inductive NoProof : Prop

inductive Alternatives : Prop where
  | first
  | second

inductive AtParam (α : Type) (a : α) : α → Prop where
  | intro : AtParam α a a

inductive PromotedIndex (α : Type) : α → Prop where
  | intro (a : α) : PromotedIndex α a

set_option inductive.autoPromoteIndices false in
inductive DirectIndex (α : Type) : α → Prop where
  | intro (a : α) : DirectIndex α a

inductive SwappedIndex (α : Type) : α → α → Prop where
  | intro (a b : α) : SwappedIndex α b a

def forgetIndex {α : Type} (a _ : α) := a

inductive LostIndex (α : Type) (a : α) : α → Prop where
  | intro (b : α) : LostIndex α a (forgetIndex a b)

inductive ProofIndex (α : Type) (a : α) (P : Prop) : α → Prop where
  | intro (h : P) : ProofIndex α a P a

inductive MaybeProp : Sort u where
  | first
  | second

inductive WrappedSort (α : Sort u) : Sort u where
  | intro (a : α)

inductive SelfProof : Prop where
  | intro (h : SelfProof)
