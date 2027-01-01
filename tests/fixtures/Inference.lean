structure Vault (α : Type u) where
  item : α

def route (α : Sort u) (value : α) : α := value

def recover (α : Type u) (box : Vault α) : α :=
  let value : α := box.item
  route α value

theorem transportProof (box : Vault Prop) (proof : route Prop box.item) :
    route Prop box.item := route (route Prop box.item) proof

def universeAlias (α : Sort u) : Sort u := α

def recoverAlias (α : Type u) (box : Vault (universeAlias α)) : universeAlias α :=
  recover (universeAlias α) box

abbrev VaultAlias := Vault Prop

def recoverAbbrev (box : VaultAlias) : Prop := box.item

structure Sealed (box : Vault Prop) : Type where
  evidence : route Prop box.item
