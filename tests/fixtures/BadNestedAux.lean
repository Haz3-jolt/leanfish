import Lean
import NestedAux

open Lean

inductive _nested.Parcel_1 (α : Type) where
  | pack (value : α)

inductive Lookalike.Parcel_1 (α : Type) where
  | pack (value : α)

run_cmd Elab.Command.liftCoreM do
  let rose := mkApp (mkConst ``Rose) (mkConst ``Unit)
  let child := mkApp2 (mkConst ``Rose.leaf) (mkConst ``Unit) (mkConst ``Unit.unit)
  addDecl (.defnDecl {
    name := `captured
    levelParams := []
    type := mkApp (mkConst ``Parcel) rose
    value := mkApp2 (mkConst ``Lookalike.Parcel_1.pack) rose child
    hints := .abbrev
    safety := .safe
  })
