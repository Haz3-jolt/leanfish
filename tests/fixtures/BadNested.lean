import Nested

inductive Twisted (α : Type) where
  | mk : Twisted (Twisted α) → Twisted α

inductive Swapped (α β : Type) where
  | node : Chain (Swapped β α) → Swapped α β

inductive Contra (α β : Type) where
  | mk : (α → β) → Contra α β

inductive Negative (α : Type) where
  | node : Contra (Negative α) α → Negative α

inductive Holds (α : Type) : Prop where
  | mk : α → Holds α

inductive DataTree where
  | node : Holds DataTree → DataTree

inductive Raise (α : Prop) : Type where
  | mk : α → Raise α

inductive ProofTree : Prop where
  | node : Raise ProofTree → ProofTree
