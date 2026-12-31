mutual
  inductive Twig : Type where
    | grow (next : Bud)
  inductive Bud : Type where
    | seed
    | sprout (prev : Twig)
end

mutual
  inductive PathA (α : Type u) (β : Type v) (p : α) : α → Type u where
    | step (x y : α) (tail : PathB α β p y) : PathA α β p x
  inductive PathB (α : Type u) (β : Type v) (p : α) : α → Type u where
    | stop (x : α) : PathB α β p x
    | step (x : α) (tail : PathA α β p x) : PathB α β p x
end
