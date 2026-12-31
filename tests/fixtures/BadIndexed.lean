import Lean
import Indexed

open Lean

def candidate (name : Name) (index : Expr) (level : Level) (hidden : Bool)
    (impredicative := hidden) : Declaration :=
  let params := fun body => mkForall `A .implicit (mkSort (.param `u))
    (mkForall `a .default (mkBVar 0) body)
  let family := params (mkForall `b .default (mkBVar 1) (mkSort .zero))
  let result := mkApp3 (mkConst name [level]) (mkBVar 1) (mkBVar 0) index
  let body := if hidden then mkForall `secret .default (mkBVar 1) (result.liftLooseBVars 0 1)
              else result
  .inductDecl [`u] 2 [⟨name, family, [⟨name ++ `intro, params body⟩],
    impredicative, !impredicative, false, false, true⟩] false

run_cmd Elab.Command.liftCoreM <| addDecl (candidate `Control (mkBVar 0) (.param `u) false)
run_cmd Elab.Command.liftCoreM <| addDecl (candidate `WrongIndex (mkBVar 1) (.param `u) false)
run_cmd Elab.Command.liftCoreM <| addDecl (candidate `WrongLevel (mkBVar 0) .zero false)
run_cmd Elab.Command.liftCoreM <| addDecl (candidate `Forbidden (mkBVar 0) (.param `u) true)
run_cmd Elab.Command.liftCoreM <| addDecl (candidate `Disguised (mkBVar 0) (.param `u) true false)

example {α : Sort u} (a b : α) : TraceAt a b := @TraceAt.here α a

example {α : Sort u} (a : α) (M : (b : α) → TraceAt a b → Sort v)
    (seed : M a .here) (b : α) (h : TraceAt a b) : M a .here :=
  @TraceAt.rec α a M seed b h

example {α : Sort u} (a : α) (M : (b : α) → TraceAt a b → Sort v)
    (seed other : M a .here) : @TraceAt.rec α a M seed a .here = other := rfl

example {α : Type} (a : α) (h : HiddenAt a a) : α :=
  @HiddenAt.rec α a (fun _ _ => α) (fun secret => secret) a h
