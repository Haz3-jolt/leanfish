import Lean

open Lean

run_cmd Elab.Command.liftCoreM <| addDecl (.inductDecl [] 0
  [⟨`SmallToken, mkSort Level.one, [], false, false, false, false, false⟩] false)

run_cmd Elab.Command.liftCoreM <| addDecl (.inductDecl [] 0
  [⟨`SmallSwitch, mkSort Level.one,
    [⟨`SmallSwitch.down, mkConst `SmallSwitch⟩, ⟨`SmallSwitch.up, mkConst `SmallSwitch⟩],
    false, false, false, false, false⟩] false)

example : (motive : SmallToken → Prop) → (t : SmallToken) → motive t := @SmallToken.rec
example : (motive : SmallSwitch → Prop) → motive SmallSwitch.down →
    motive SmallSwitch.up → (t : SmallSwitch) → motive t := @SmallSwitch.rec
