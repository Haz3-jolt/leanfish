inductive Token.{v} : Sort v where
  | mint

inductive Witness : Prop where
  | showIt

inductive Marker : Type where
  | mark

inductive Joined.{v,w} : Sort (max v w) where
  | join
