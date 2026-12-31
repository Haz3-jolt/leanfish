import Lean

open Lean

run_cmd Elab.Command.liftCoreM <| addDecl (.defnDecl {
  name := `badType, levelParams := [], type := mkConst ``Bool,
  value := mkRawNatLit 0, hints := .abbrev, safety := .safe })

example : nat_lit 2 = Nat.succ Nat.zero := rfl
example : nat_lit 340282366920938463463374607431768211456 =
    nat_lit 340282366920938463463374607431768211457 := rfl
