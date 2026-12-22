/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 16:24:27 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeE7Matches

/-! # The two distinct dimension fields at level two of E₇ -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE7
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
variable {k : ℕ} (hk : 1 ≤ k)
local notation "κ" => E₇.shiftedLevel k
local notation "N" => 2*E₇.shiftedLevel k
local notation "X" => vector hk
open Real
open SlTwo (realField)

theorem eight : realField 8 = ℚ⟮(√2 : ℂ)⟯ := by
  rw [realField,show 2*π/(8 : ℕ) = π/4 by norm_num; ring,cos_pi_div_four]
  push_cast
  apply le_antisymm <;> apply adjoin_simple_le_iff.mpr
  · exact IntermediateField.div_mem _ (mem_adjoin_simple_self ℚ _) (by norm_num)
  have h := mem_adjoin_simple_self ℚ ((√2 : ℂ)/2)
  simpa using mul_mem h (show (2:ℂ) ∈ ℚ⟮(√2 : ℂ)/2⟯ by norm_num)

theorem two_upper : eigenvalueField E₇ 2 ≤ realField 8 ⊔ realField 10 := by
  have u : eigenvalueField E₇ 2 ≤ realField 40 := real_upper
  refine galois_inclusion (u.trans (real_algebraic (by decide)))
    (sup_le (real_algebraic (by decide)) (real_algebraic (by decide))) ?_
  intro σ fix
  obtain ⟨a,c,g⟩ := power_exists (by decide : 0 < 40) σ
  rw [fixes_sup,fixes_real_iff (by decide : 1 < 8) (by decide : 0 < 40) (by decide) σ g,
    fixes_real_iff (by decide : 1 < 10) (by decide : 0 < 40) (by decide) σ g] at fix
  refine fixes_signed (by decide) u (e := 9) (fun τ r =>
    form.fixed (k := 2) τ (e := 9) r two_matches) σ g ?_
  omega

theorem level_two [Fintype (SimpleClass (W .E₇ 2))] :
    (fusionBasedRingData (C := W .E₇ 2) ℂ).globalFPField = ℚ⟮(√5 : ℂ)⟯ ∧
    (fusionBasedRingData (C := W .E₇ 2) ℂ).simpleFPField = ℚ⟮(√2 : ℂ)⟯ ⊔ ℚ⟮(√5 : ℂ)⟯ ∧
    eigenvalueField E₇ 2 = ℚ⟮(√2 : ℂ)⟯ ⊔ ℚ⟮(√5 : ℂ)⟯ := by
  let B := fusionBasedRingData (C := W .E₇ 2) ℂ
  let x : ℂ := (vector (k := 2) (by decide)).qdim
  have d : x = (√2 : ℂ)*(1+√5)/2 := by unfold x; rw [vector_two]; push_cast; rfl
  have a : (√2 : ℂ)^2 = 2 := by exact_mod_cast sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have b : (√5 : ℂ)^2 = 5 := by exact_mod_cast sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have p : x^2 = 3 + (√5 : ℂ) := by
    rw [d,div_pow,mul_pow,a]
    linear_combination b/2
  have g : B.globalFPField = ℚ⟮(√5 : ℂ)⟯ := by
    rw [(generates (k := 2) (by decide)).1,p]
    apply le_antisymm <;> apply adjoin_simple_le_iff.mpr
    · exact add_mem (by norm_num) (mem_adjoin_simple_self ℚ _)
    have m := mem_adjoin_simple_self ℚ (3+(√5 : ℂ))
    simpa using sub_mem m (show (3:ℂ) ∈ ℚ⟮3+(√5 : ℂ)⟯ by norm_num)
  have hi := two_upper
  rw [eight,TypeE6.ten] at hi
  have lo : ℚ⟮(√2 : ℂ)⟯ ⊔ ℚ⟮(√5 : ℂ)⟯ ≤ B.simpleFPField := by
    have m := g.symm.le.trans B.globalFPField_le
    apply sup_le _ m
    apply adjoin_simple_le_iff.mpr
    have q : x * ((√5 : ℂ)-1)/2 = (√2 : ℂ) := by
      rw [d]
      linear_combination (√2 : ℂ)/4*b
    have xm : x ∈ B.simpleFPField := (simple_le_iff _).mp le_rfl _
    rw [← q]
    exact IntermediateField.div_mem _ (mul_mem xm (sub_mem (adjoin_simple_le_iff.mp m)
      (one_mem _))) (by norm_num)
  have le := (field_bounds (t := E₇) (k := 2)).2.2
  exact ⟨g,le_antisymm (le.trans hi) lo,le_antisymm hi (lo.trans le)⟩

end CatLib.WZW.TypeE7
