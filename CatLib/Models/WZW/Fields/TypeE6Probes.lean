/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 15:19:26 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeE6Form
public import CatLib.Models.WZW.Fields.QuantumInteger

/-! # Three evaluations of the 27-dimensional E₆ character -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE6
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {k : ℕ} (hk : 1 ≤ k)
local notation "κ" => E₆.shiftedLevel k
local notation "X" => vector hk true
local notation "Q" => zeta (E₆.shiftedLevel k)

def probe (b : Fin 6 → ℕ) : ℂ := E₆.probeValue k (X).integrableModule b

theorem cube : v k ^ 3 = (Q) := zeta_multiple 3 _ (by decide)

theorem probe_table (b : Fin 6 → ℕ) (d : ℕ) (f : Fin 27 → ℕ)
    (e : ∀ j, position b j + d = 3 * (f j : ℤ)) :
    probe hk b * v k ^ d = ∑ i, (Q) ^ f i := by
  rw [probe,vector_probe,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [ite_eq_left rfl,letter_eq,← zpow_natCast,← zpow_add₀ (v_ne_zero k),e,
    zpow_mul,zpow_ofNat,cube,zpow_natCast]

def vacuumPoly (q : ℂ) : ℂ :=
  q^16+q^15+q^14+q^13+2*q^12+2*q^11+2*q^10+2*q^9+3*q^8+2*q^7+2*q^6+2*q^5+2*q^4+q^3+q^2+q+1

theorem vacuum_probe :
    probe hk 0 * v k ^ 24 = vacuumPoly (Q) := by
  rw [probe_table hk _ 24 ![16,15,14,13,12,11,12,11,10,10,9,9,8,8,8,7,7,6,6,5,4,5,4,3,2,1,0] (by decide +kernel)]
  simp [Fin.sum_univ_succ,vacuumPoly]
  ring

def firstPoly (q : ℂ) : ℂ :=
  q^18+q^16+q^15+q^14+2*q^13+2*q^12+2*q^11+2*q^10+2*q^9+2*q^8+2*q^7+2*q^6+q^5+2*q^4+q^3+q^2+q+1

theorem first_probe :
    probe hk ![1,0,0,0,0,0] * v k ^ 26 = firstPoly (Q) := by
  rw [probe_table hk _ 26 ![18,16,15,14,13,12,13,12,11,11,10,10,9,9,8,8,7,7,6,5,4,6,4,3,2,1,0] (by decide +kernel)]
  simp [Fin.sum_univ_succ,firstPoly]
  ring

def thirdPoly (q : ℂ) : ℂ :=
  q^19+q^18+q^16+q^15+2*q^14+2*q^13+2*q^12+q^11+2*q^10+2*q^9+2*q^8+2*q^7+2*q^6+q^5+q^4+q^3+q^2+q+1

theorem third_probe :
    probe hk ![0,0,1,0,0,0] * v k ^ 28 = thirdPoly (Q) := by
  rw [probe_table hk _ 28 ![19,18,16,15,14,13,14,13,12,12,11,10,10,9,9,8,8,7,7,6,4,6,5,3,2,1,0] (by decide +kernel)]
  simp [Fin.sum_univ_succ,thirdPoly]
  ring

end CatLib.WZW.TypeE6
