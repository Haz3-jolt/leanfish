import Lean

inductive U where
  | star

theorem emptyFields (P : U → Prop) (x y : U) (h : P x) : P y := h

structure Flag where
  bit : Bool

theorem flagControl (P : Flag → Prop) (x _y : Flag) (h : P x) : P x := h

structure Cell (α : Type) where
  value : α

structure Certified where
  cell : Cell U
  valid : cell = cell

structure Tag (bit : Bool) where

theorem dependentControl (P : ((bit : Bool) → Tag bit) → Prop)
    (x _y : (bit : Bool) → Tag bit) (h : P x) : P x := h

theorem nestedControl (P : Certified → Prop) (x _y : Certified) (h : P x) : P x := h

theorem resultControl (P : (U → Bool) → Prop) (x _y : U → Bool) (h : P x) : P x := h

inductive Indexed : Bool → Type where
  | star : Indexed true

theorem indexControl (P : Indexed true → Prop) (x _y : Indexed true) (h : P x) : P x := h

open Lean Meta

run_meta do
  addDecl (.inductDecl [] 0 [{
    name := `NoEta, type := mkSort 1
    ctors := [{ name := `NoEta.mk, type := ← mkArrow (mkConst `U) (mkConst `NoEta) }]
    isImpredicative := false, isK := false, hasProjections := true
    hasEta := false, hasLargeElim := true }] false)

theorem noEtaControl (P : NoEta → Prop) (x _y : NoEta) (h : P x) : P x := h

run_meta do
  for decl in [``emptyFields, ``flagControl, ``dependentControl, ``nestedControl, ``resultControl,
               ``indexControl, ``noEtaControl] do
    let .forallE _ (.forallE _ ty ..) .. := (← getConstInfo decl).type
      | throwError "expected a predicate argument for {decl}"
    withLocalDeclD `x ty fun left => withLocalDeclD `y ty fun right => do
      let .ok result := Kernel.isDefEq (← getEnv) (← getLCtx) left right
        | throwError "kernel comparison failed for {decl}"
      IO.println s!"{decl} {result}"
  for (control, name) in [(``dependentControl, `dependent), (``nestedControl, `nested)] do
    let info ← getConstInfo control
    forallTelescope info.type fun args _ => do
      let type ← mkForallFVars args (mkApp args[0]! args[2]!)
      addDecl (.thmDecl { name, type, levelParams := [], value := ← mkLambdaFVars args args[3]! })
