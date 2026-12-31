import Lean

open Lean

run_cmd Elab.Command.liftCoreM <| addDecl (.inductDecl [`u, `u] 0
  [⟨`Hollow, mkSort Level.one, [], false, false, false, false, true⟩] false)

run_cmd Elab.Command.liftCoreM <| addDecl (.inductDecl [] 2
  [⟨`Short, .forallE `x (mkSort .zero) (mkSort .zero) .default, [], false, false, false, false, true⟩] false)

inductive Sprout (α : Type u) : Type u where
  | seed (value : α)
  | grow (child : Sprout α → Sprout α)
