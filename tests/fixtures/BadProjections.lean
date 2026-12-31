import Lean

open Lean

structure CellOne where
  value : Nat

structure CellTwo where
  value : Nat

def badProjection (decl receiver owner : Name) (index : Nat) : Declaration :=
  .defnDecl {
    name := decl
    levelParams := []
    type := .forallE `cell (mkConst receiver) (mkConst ``Nat) .default
    value := .lam `cell (mkConst receiver) (.proj owner index (.bvar 0)) .default
    hints := .abbrev
    safety := .safe
  }

run_cmd Elab.Command.liftCoreM <| addDecl (badProjection `badIndex ``CellOne ``CellOne 1)
run_cmd Elab.Command.liftCoreM <| addDecl (badProjection `badReceiver ``Nat ``CellOne 0)
run_cmd Elab.Command.liftCoreM <| addDecl (badProjection `forgedName ``CellOne ``CellTwo 0)
