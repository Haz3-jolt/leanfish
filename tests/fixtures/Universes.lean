theorem polyId.{u,v,w} :
    ∀ (α : Sort (imax u (max v w))), α → ∀ (_β : Type u) (_γ : Sort v) (P : Prop), P → P :=
  fun (α : Sort (max (imax u v) (imax u w))) (_a : α) (_β : Type u) (_γ : Sort v) (P : Prop) (h : P) => h

theorem usePolyId (β : Type) (P : Prop) (h : P) : P := polyId.{0,0,0} P h β P P h
