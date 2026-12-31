import LeanExport.Scan.Scanner

open LeanExport.Scan

def scanText (payload : String) : Option String :=
  match scanLineFwd ("{\"ie\":0,\"strVal\":" ++ payload ++ "}").toUTF8 0 with
  | .ok (.expr 0 (.strVal text)) _ => some text
  | _ => none

def scanBytes (payload : String) : Option ByteArray :=
  match scanLineFwd ("{\"ie\":0,\"byteArrayVal\":" ++ payload ++ "}").toUTF8 0 with
  | .ok (.expr 0 (.byteArrayVal bytes)) _ => some bytes
  | _ => none

#guard scanText "\"\"" == some ""
#guard scanText "\"a\\u00e9\"" == some "aé"
#guard scanText "\"\\u0000\\n\\\"\\\\€\\ud83d\\ude00\"" == some "\x00\n\"\\€😀"
#guard ["null", "0", "[97]", "\"\\ud800\"", "\"\\udfff\"", "\"\\ud800\\u0061\"", "\"\\x61\""]
  |>.all fun payload => (scanText payload).isNone
#guard [b"\xc0\x80", b"\xed\xa0\x80", b"\xf4\x90\x80\x80", b"\xff"].all fun bytes =>
  match scanLineFwd (b"{\"ie\":0,\"strVal\":\"" ++ bytes ++ b"\"}") 0 with
  | .err ⟨_, .badUtf8⟩ => true
  | _ => false
#guard scanBytes "\"\"" == some b""
#guard scanBytes "\"61c3\\u00619\"" == some "aé".toByteArray
#guard scanBytes "\"61e9\"" == some b"a\xe9"
#guard ["[]", "[171]", "\"abc\"", "\"aB\"", "\"\\u0041b\"", "\"0x61\"", "\"é\""]
  |>.all fun payload => (scanBytes payload).isNone
