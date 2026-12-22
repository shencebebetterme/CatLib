/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 15:26:27 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeE6Dimension
public import CatLib.Models.WZW.Fields.QuantumReduction

/-! # The four small heights in the E₆ dimension calculation -/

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
open SlTwo (realField)
open Real

theorem vector_one : (vector (k := 1) le_rfl true).qdim = 1 := by
  have h : 1 < 13 := by decide
  rw [vector_qdim,show E₆.shiftedLevel 1 = 13 from rfl,
    qint_reflect h (a := 9) (b := 4) rfl,qint_shift h (a := 17) (b := 4) rfl]
  ring

theorem vector_two : (vector (k := 2) (by decide) true).qdim = qint 7 3 := by
  have h : 1 < 14 := by decide
  rw [vector_qdim,show E₆.shiftedLevel 2 = 14 from rfl,
    qint_reflect h (a := 9) (b := 5) rfl,qint_shift h (a := 17) (b := 3) rfl,
    ← add_assoc,← sub_eq_add_neg,qint_difference h 3,qint_three (by decide)]
  norm_num
  rw [show 4*π/14 = 2*π/7 by ring,add_comm]

theorem vector_three : (vector (k := 3) (by decide) true).qdim = qint 10 3 + 1 := by
  have h : 1 < 15 := by decide
  rw [vector_qdim,show E₆.shiftedLevel 3 = 15 from rfl,
    qint_reflect h (a := 9) (b := 6) rfl,qint_shift h (a := 17) (b := 2) rfl,
    ← add_assoc,← sub_eq_add_neg,← sub_add_sub_cancel (qint 15 6) (qint 15 4) (qint 15 2),
    qint_difference h 4,qint_difference h 2,qint_three (by decide)]
  norm_num
  rw [show 5*π/15 = π/3 by ring,cos_pi_div_three,show 3*π/15 = 2*π/10 by ring]
  ring

theorem vector_four : (vector (k := 4) (by decide) true).qdim = qint 16 7 := by
  have h : 1 < 16 := by decide
  rw [vector_qdim,show E₆.shiftedLevel 4 = 16 from rfl,
    qint_reflect h (a := 9) (b := 7) rfl,qint_shift h (a := 17) (b := 1) rfl,
    qint_one h,neg_add_cancel,add_zero]

theorem ten : realField 10 = ℚ⟮(√5 : ℂ)⟯ := by
  rw [realField,show 2*π/(10 : ℕ) = π/5 by norm_num; ring,cos_pi_div_five]
  push_cast
  apply le_antisymm <;> apply adjoin_simple_le_iff.mpr
  · exact IntermediateField.div_mem _ (add_mem (one_mem _) (mem_adjoin_simple_self ℚ _))
      (by norm_num)
  let z := (√5 : ℂ)
  have e : z = 4*((1+z)/4) - 1 := by ring
  convert (show 4*((1+z)/4)-1 ∈ ℚ⟮(1+z)/4⟯ from
    sub_mem (mul_mem (by norm_num) (mem_adjoin_simple_self ℚ _)) (one_mem _)) using 1

end CatLib.WZW.TypeE6
