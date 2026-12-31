import Lean

open Lean

def candidate (name : Name) (index : Expr) (level : Level) (hidden : Bool)
    (impredicative := hidden) (large := true) (isK := !impredicative && large) : Declaration :=
  let params := fun body => mkForall `A .implicit (mkSort (.param `u))
    (mkForall `a .default (mkBVar 0) body)
  let family := params (mkForall `b .default (mkBVar 1) (mkSort .zero))
  let result := mkApp3 (mkConst name [level]) (mkBVar 1) (mkBVar 0) index
  let body := if hidden then mkForall `secret .default (mkBVar 1) (result.liftLooseBVars 0 1)
              else result
  .inductDecl [`u] 2 [⟨name, family, [⟨name ++ `intro, params body⟩],
    impredicative, isK, false, false, large⟩] false

run_cmd Elab.Command.liftCoreM <| addDecl (candidate `SmallAt (mkBVar 0) (.param `u) false false false)
