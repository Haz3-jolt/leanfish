import Lean
import Quotient

open Lean Meta

run_meta do
  for (decl, eliminator) in [(``liftClass, ``Quot.lift), (``indClass, ``Quot.ind)] do
    forallTelescope (← getConstInfo decl).type fun _ body => do
      let some (_, lhs, rhs) := body.eq? | throwError "{decl}: expected equality"
      unless lhs.isAppOf eliminator do
        throwError "{decl}: expected {eliminator} on the left"
      let .ok reduced := Kernel.whnf (← getEnv) (← getLCtx) lhs
        | throwError "{decl}: kernel reduction failed"
      unless reduced == rhs do
        throwError "{decl}: kernel reduced to {reduced}, expected {rhs}"
      logInfo m!"{decl}: Kernel.whnf of {eliminator} returned {reduced}"
