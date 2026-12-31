import Lean

open Lean

run_cmd Elab.Command.liftCoreM <| addDecl (.inductDecl [] 0
  [⟨`Twig, mkSort Level.one,
    [⟨`Twig.grow, .forallE `next (mkConst `Bud) (mkConst `Twig) .default⟩],
    false, false, false, false, true⟩,
   ⟨`Bud, mkSort Level.one,
    [⟨`Bud.seed, mkConst `Bud⟩,
     ⟨`Bud.sprout, .forallE `prev (mkConst `Twig) (mkConst `Twig) .default⟩],
    false, false, false, false, true⟩] false)
