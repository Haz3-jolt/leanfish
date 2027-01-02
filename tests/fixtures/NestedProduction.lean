inductive Cells (α : Type u) where
  | endOfCells
  | append : Cells α → α → Cells α

structure Packet (α : Type u) where
  values : Cells α

inductive Diagram (α : Type u) where
  | atom : α → Diagram α
  | link : α → Packet (Diagram α) → Packet (Diagram α) → Diagram α

inductive Forks (α β : Type u) where
  | left : α → Forks α β
  | right : β → Forks α β

inductive Canopy (α : Type u) where
  | leaf : Canopy α
  | branch : Forks (Canopy α) α → Canopy α

inductive Outline where
  | blank
  | title
  | section : Array Outline → Outline
  | pair : Outline → Outline → Outline
