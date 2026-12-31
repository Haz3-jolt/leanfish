theorem polyProduct.{u,v} (_A : Sort u) (B : Sort (max u v))
    (T : Sort (max u v) → Prop) (h : ∀ X, T X) : T (B → B) := h (B → B)
