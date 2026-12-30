/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:26:24 +08:00
-/
module

public import CatLib.Classification.RankFive.Izumi.Action.Contractions

/-! # Extracting the intertwining relation on the two-dimensional copy space -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Action
open Matrix FusionMultiplicity FusionMultiplicity.Rules
open scoped Classical Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Coeff
variable {u : Gauge} {U : Matrix (Fin 2) (Fin 2) ℂ}
    (s : SingleBlock u (block U))
include s

theorem SingleBlock.core_equation (i j k l : Fin 3) (a b c d : Fin 2) :
    Equation u 3 3 3 3 3 3 (slot i a) (slot j b) (slot k c) (slot l d) ↔
    coreFactor i j k l * (∑ r : Fin 2, ∑ t : Fin 2, U a r * U b t *
        value .six (matrixEntry (k.val + 2*j.val) r t c d)) =
    coreFactor i j k l * (∑ r : Fin 2, ∑ t : Fin 2, value .six (matrixEntry (k.val + 2*j.val) a b r t) *
        (U r c * U t d)) := by
  rw [s.core,block_pair_row_slot,block_pair_col_slot]
  simp only [core_slot,mul_assoc,Finset.mul_sum]
  have e (r t : Fin 2) :
      U a r * (U b t * (coreFactor i j k l * value .six
        (matrixEntry (k.val + 2*j.val) r t c d))) =
      coreFactor i j k l * (U a r * (U b t * value .six
        (matrixEntry (k.val + 2*j.val) r t c d))) := by ring
  simp only [e]

theorem SingleBlock.core_one (h : Fixes u) (a b c d : Fin 2) :
    (∑ r : Fin 2, ∑ t : Fin 2, U a r * U b t * value .six (matrixEntry 1 r t c d)) =
      ∑ r : Fin 2, ∑ t : Fin 2, value .six (matrixEntry 1 a b r t) * (U r c * U t d) := by
  have f := (s.core_equation 0 0 1 0 a b c d).mp (h.equation ..)
  rw [coreFactor_one] at f
  exact mul_left_cancel₀ (by norm_num : (1:ℂ) / 72 ≠ 0) f

end CatLib.IzumiXu.Action
