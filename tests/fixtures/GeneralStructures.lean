def markType (α : Sort u) : Sort u := α

structure Mixer (α : Type u) (β : Type v) (γ : markType (Type w)) where
  mix : α → β → γ

structure Couplet (α : Type u) (β : Type v) where
  left : α
  right : β

structure Collision (α : Type u) (β : Type u_1) where
  left : α
  right : β

structure Crate (α : Type u) where
  items : List α

def relay (α : Sort u) : Sort u := markType α

structure Delayed (α : relay (Type u)) where
  value : α

def SortAlias := Prop

structure Certificate (p : SortAlias) : Type where
  proof : p
