def propAtType : Type := Prop
def sortAtSucc.{height} : Type height := Sort height
def keepElement.{height} (Elem : Sort height) (item : Elem) : Elem := item
def arrowAtType : Type := Prop → Prop
def impredicative (goalProp : Prop) : Prop := ∀ (_ : Type), goalProp
