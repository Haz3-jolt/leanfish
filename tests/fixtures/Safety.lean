def keep (P : Prop) (h : P) : P := h
def aliasKeep : ∀ P : Prop, P → P := keep
theorem useKeep : ∀ P : Prop, P → P := aliasKeep
theorem direct : ∀ P : Prop, P → P := keep
def cleanType : Prop := ∀ P : Prop, P → P
theorem typed (h : cleanType) : cleanType := h
unsafe def risky (P : Prop) (h : P) : P := h
unsafe def riskyType : Prop := ∀ P : Prop, P → P
partial def spin : Nat → Nat
  | 0 => 0
  | n+1 => spin (n+1)
theorem useSpin : spin 0 = spin 0 := rfl
