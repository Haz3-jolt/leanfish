import Enumerations

universe u

example : MissingBranch.{u} := @Switch.rec.{u}
example : SwappedTags.{u} := @Switch.rec.{u}
example : WrongMotive.{u} := @Switch.rec.{u}
example : LargeChoice := @ChoiceProof.rec
example : Switch.rec (motive := fun _ => Switch) Switch.off Switch.on Switch.on = Switch.off := selectedOn
