/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:01:50 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.DividedIntertwining

/-! # Divided intertwiners for the Clebsch–Gordan maps -/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo
open CatLib.QuantumSL2
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {q : k} (hq : IsPrimitiveRoot q 8) (a b c : Weight)

local notation "act" => dividedAction hq
local notation "pair" => DividedOperators.tensor (parameter hq) (act a) (act b)

variable [CharZero k]

theorem inc_divided : DividedIntertwines pair (act c) (inc q a b c) where
  basic := by
    change Intertwines (tensor (action q a) (action q b)) (action q c) _
    rw [tensor_action]
    exact inc_intertwines hq a b c
  powers d n := by
    rw [tensor_dividedAction]
    exact inc_dividedPower hq a b c d n
  weights _ _ h := inc_weight hq h

theorem proj_divided : DividedIntertwines (act c) pair (proj q a b c) where
  basic := by
    change Intertwines (action q c) (tensor (action q a) (action q b)) _
    rw [tensor_action]
    exact fun g => (proj_intertwines hq a b c g).symm
  powers d n := by
    rw [tensor_dividedAction]
    exact (proj_dividedPower hq a b c d n).symm
  weights _ _ h := (proj_weight hq h).symm

end CatLib.VerlindeTwo
