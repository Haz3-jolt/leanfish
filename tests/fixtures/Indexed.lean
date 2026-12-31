inductive TraceAt.{u} {α : Sort u} (a : α) : α → Prop where
  | here : TraceAt a a

noncomputable example {α : Sort u} (a : α) (M : (b : α) → TraceAt a b → Sort v)
    (seed : M a .here) (b : α) (h : TraceAt a b) : M b h :=
  @TraceAt.rec α a M seed b h

noncomputable def compute.{u,v} {α : Sort u} (a : α)
    (M : (b : α) → TraceAt a b → Sort v) (seed : M a .here) : M a .here :=
  @TraceAt.rec α a M seed a .here

example {α : Sort u} (a : α) (M : (b : α) → TraceAt a b → Sort v)
    (seed : M a .here) : compute a M seed = seed := rfl

namespace Compass

inductive Bearing.{w} {Space : Sort w} (origin : Space) : Space → Prop where
  | still : Bearing origin origin

noncomputable def follow.{w,z} {Space : Sort w} (origin : Space)
    (path : (dest : Space) → Bearing origin dest → Sort z)
    (start : path origin .still) : path origin .still :=
  @Bearing.rec Space origin path start origin .still

example {Space : Sort w} (origin : Space)
    (path : (dest : Space) → Bearing origin dest → Sort z)
    (start : path origin .still) : follow origin path start = start := rfl

end Compass

inductive HiddenAt.{u} {α : Sort u} (a : α) : α → Prop where
  | hide (secret : α) : HiddenAt a a
