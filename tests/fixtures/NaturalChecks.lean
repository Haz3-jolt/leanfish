import Lean
import LeanExport.Scan.Scanner

open Lean LeanExport.Scan

def scanLiteral (payload : String) : Option Nat :=
  match scanLineFwd ("{\"ie\":0,\"natVal\":" ++ payload ++ "}").toUTF8 0 with
  | .ok (.expr 0 (.natVal n)) _ => some n
  | _ => none

#guard scanLiteral "\"0\"" == some 0
#guard scanLiteral "\"00\\u0032\"" == some 2
#guard scanLiteral "\"340282366920938463463374607431768211457\"" ==
  some 340282366920938463463374607431768211457
#guard ["0", "null", "[]", "\"\"", "\"-0\"", "\"+1\"", "\"１\"", "\" 1\"", "\"1e3\""]
  |>.all fun payload => (scanLiteral payload).isNone

def withLiteral (env : Environment) :=
  env.addDeclCore 100000 1000 (.defnDecl {
    name := `raw, levelParams := [], type := mkConst ``Nat,
    value := mkRawNatLit 0, hints := .abbrev, safety := .safe }) none

#eval show IO Unit from do
  let empty ← mkEmptyEnvironment
  let .error (.unknownConstant _ ``Nat) := withLiteral empty
    | throw <| IO.userError "expected unknown Nat in an empty environment"
  let .ok forged := empty.addDeclCore 100000 1000 (.axiomDecl {
    name := ``Nat, levelParams := [], type := mkSort .zero, isUnsafe := false }) none
    | throw <| IO.userError "could not create forged Nat"
  let .ok _ := withLiteral forged
    | throw <| IO.userError "pinned kernel behavior changed for forged Nat"
