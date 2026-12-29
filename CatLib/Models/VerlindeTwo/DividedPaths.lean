/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:04:06 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SL2.DividedAssociativity
public import CatLib.Models.VerlindeTwo.DividedChannels
public import CatLib.Models.VerlindeTwo.Paths

/-! # Recoupling paths preserve divided powers and weights -/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo
open CatLib.QuantumSL2
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] [CharZero k] {q : k} (hq : IsPrimitiveRoot q 8)

/-- The complete fusion-tree overlap is an intertwiner of the divided-power action. -/
theorem path_divided (a b c d e u v : Weight) :
    DividedIntertwines (dividedAction hq e) (dividedAction hq d)
      (pathMatrix q a b c d e u v) := by
  have left := ((inc_divided hq a b u).product (DividedIntertwines.id (dividedAction hq c))
    (parameter hq)).comp (inc_divided hq u c d)
  have right := (proj_divided hq a v e).comp
    ((DividedIntertwines.id (dividedAction hq a)).product (proj_divided hq b c v)
      (parameter hq))
  exact right.comp left.associate

end CatLib.VerlindeTwo
