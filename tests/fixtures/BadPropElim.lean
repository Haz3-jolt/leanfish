import PropElim

noncomputable def extractSecret {α : Type} (s : Secret α) : α :=
  Secret.rec (motive := fun _ => α) (fun value => value) s
