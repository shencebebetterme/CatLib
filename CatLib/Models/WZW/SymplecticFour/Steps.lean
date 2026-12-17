/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:20:57 +08:00
-/
module

public import CatLib.Models.WZW.SymplecticFour.Graph
public import CatLib.Modular.WZW.TypeCSummand

/-! # Signed vector steps in the level-four C₃ alcove -/

@[expose] public section
namespace CatLib.WZW.SymplecticFour

set_option maxHeartbeats 5000000 in
theorem step_iff : ∀ a b : Label,
    (∃ j : Bool × Fin 3, b.degree = a.degree + TypeC.step j) ↔ Adj a b := by
  decide +kernel

end CatLib.WZW.SymplecticFour
