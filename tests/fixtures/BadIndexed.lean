import Indexed
import WeakIndexed

open Lean

run_cmd Elab.Command.liftCoreM <| addDecl (candidate `Control (mkBVar 0) (.param `u) false)
run_cmd Elab.Command.liftCoreM <| addDecl (candidate `WrongIndex (mkBVar 1) (.param `u) false)
run_cmd Elab.Command.liftCoreM <| addDecl (candidate `WrongLevel (mkBVar 0) .zero false)
run_cmd Elab.Command.liftCoreM <| addDecl (candidate `Forbidden (mkBVar 0) (.param `u) true)
run_cmd Elab.Command.liftCoreM <| addDecl (candidate `Disguised (mkBVar 0) (.param `u) true false)
run_cmd Elab.Command.liftCoreM <| addDecl (candidate `Overreach (mkBVar 0) (.param `u) false (isK := false))

example {α : Sort u} (a b : α) : TraceAt a b := @TraceAt.here α a

example {α : Sort u} (a : α) (M : (b : α) → TraceAt a b → Sort v)
    (seed : M a .here) : M a .here := @TraceAt.rec α a M seed M .here

example {α : Sort u} (a : α) (M : (b : α) → TraceAt a b → Sort v)
    (seed : M a .here) (b : α) (h : TraceAt a b) : M a .here :=
  @TraceAt.rec α a M seed b h

example {α : Sort u} (a : α) (M : (b : α) → TraceAt a b → Sort v)
    (seed other : M a .here) : @TraceAt.rec α a M seed a .here = other := rfl

example {α : Type} (a : α) (h : HiddenAt a a) : α :=
  @HiddenAt.rec α a (fun _ _ => α) (fun secret => secret) a h
