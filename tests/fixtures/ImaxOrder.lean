theorem imaxOrder.{u,v} :
    ∀ (_α : Sort (max (imax u v) (max u v))) (P : Prop), P → P :=
  fun (_α : Sort (max u v)) (P : Prop) (h : P) => h
