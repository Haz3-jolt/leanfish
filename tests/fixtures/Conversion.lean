structure Capsule (α : Type u) where
  item : α

def carry.{u} (α : Sort u) (x : α) : α := x

theorem composed (P _Q : Prop) (h : P) :
    (let c := Capsule.mk (carry Prop P)
     @Capsule.rec.{1, 0} Prop (fun _ => Prop) (fun x => (Capsule.mk x).item) c) := h

theorem repack (α : Type u) (x : Capsule α) (F : Capsule α → Prop) (h : F x) :
    F (Capsule.mk x.item) := h

theorem proofs (P : Prop) (x y : P) (F : P → Prop) (h : F x) : F y := h

theorem dataControl (α : Type) (x _y : α) (F : α → Prop) (h : F x) : F x := h

theorem recursiveReduction (P : Prop) (h : P) :
    Nat.rec (motive := fun _ => Prop) P (fun _ result => result) (Nat.succ Nat.zero) := h

theorem neutralK (α : Type) (x _y : α) (w : x = x) (P : Prop) (h : P) :
    @Eq.rec α x (fun _ _ => Prop) P x w := h

inductive Seal : Type where
  | stamp

theorem neutralEta (s : Seal) (P _Q : Prop) (h : P) :
    Seal.rec (motive := fun _ => Prop) P s := h

structure Envelope (α : Type u) where
  first : α
  second : α

theorem neutralFields (α : Type u) (x : Envelope α) :
    Envelope.rec (motive := fun _ => α) (fun _ b => b) x = x.second := rfl

theorem partialRec (α : Type u) (f : Envelope α → α) :
    Envelope.rec (motive := fun _ => α) (fun a b => f (Envelope.mk a b)) = f := rfl

structure Tagged (α : Type u) where
  value : α
  tag : True

theorem partialCtor (α : Type u) (f : True → Tagged α) :
    Tagged.mk (f True.intro).value = f := rfl
