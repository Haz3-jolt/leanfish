prelude

inductive False : Prop
unsafe def String : Prop := False
theorem impossible : False := "x"

unsafe def ByteArray : Prop := False
theorem impossibleBytes : False := b"\xff"
