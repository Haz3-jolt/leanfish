import Enumerations

example : Switch.rec (motive := fun _ => Switch) Switch.on Switch.off Switch.on = Switch.on := rfl

example : Switch → Switch := Switch.rec (motive := fun _ => Switch) Switch.off

example : Switch := Switch.rec (motive := fun _ : VoidToken => Switch) Switch.on Switch.off Switch.on

example : Switch := Switch.rec (motive := fun _ => Switch) Switch.on Signal.stop Switch.off

example (proof : ChoiceProof) : Switch := ChoiceProof.rec (motive := fun _ => Switch) Switch.off Switch.on proof
