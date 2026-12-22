/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 15:27:37 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeE6Low
public import CatLib.Models.WZW.Fields.TypeE6Asymmetry

/-! # The E₆ dimension and Verlinde fields above level three -/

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
variable [Fintype (SimpleClass (W .E₆ k))]
local notation "F" => fusionBasedRingData (C := W E₆ k) ℂ

theorem global_field (hk' : 4 ≤ k) : (F).globalFPField = realField κ := by
  have h : 1 ≤ k := by omega
  have e : κ = k+12 := rfl
  refine le_antisymm ((F).globalFPField_le.trans (simple_upper h)) ?_
  have mem := (global_le_iff _).mp le_rfl (vector h true)
  by_cases ht : k=4
  · subst k
    rw [vector_four] at mem
    rw [show E₆.shiftedLevel 4 = 16 from rfl,
      ← SlTwo.sine_ratio_sq_field (by decide : 1 < 7) (by decide : 7+1 < 16)]
    exact adjoin_simple_le_iff.mpr mem
  rw [vector_qdim] at mem
  exact Realized.lower (a := 9) (by decide) (by omega)
    ((Realized.integer (by decide : 0 < 17) (by omega : 17 ≤ κ)).add Realized.one) _ mem

theorem simple_field (hk' : 4 ≤ k) : (F).simpleFPField = realField κ :=
  le_antisymm (simple_upper (by omega)) ((global_field hk').symm.le.trans (F).globalFPField_le)

omit [Fintype (SimpleClass (W .E₆ k))] in
theorem verlinde (hk' : 4 ≤ k) : eigenvalueField E₆ k = cyclotomic (3*κ) := by
  let := SimpleClass.fintype ℂ (W E₆ k)
  apply cyclotomic_eq_of_fixed (Nat.mul_pos (by decide) (E₆.shiftedLevel_pos k)) _ upper
  intro σ fix
  have le := (simple_field hk').symm.le.trans (field_bounds (t := E₆) (k := k)).2.2
  exact probe_fix (by omega : 3 ≤ k) σ fix (zeta_alternatives σ (fun x hx => fix x (le hx)))

theorem level_one [Fintype (SimpleClass (W .E₆ 1))] :
    (fusionBasedRingData (C := W E₆ 1) ℂ).globalFPField = ⊥ ∧
    (fusionBasedRingData (C := W E₆ 1) ℂ).simpleFPField = ⊥ := by
  let R := (fusionBasedRingData (C := W E₆ 1) ℂ)
  have h : 1 ≤ 1 := by decide
  have s : R.simpleFPField = ⊥ := by
    rw [show R = (fusionBasedRingData (C := W E₆ 1) ℂ) from rfl,simple_generator h,vector_one]
    exact bot_unique (adjoin_simple_le_iff.mpr (by simp))
  exact ⟨bot_unique (R.globalFPField_le.trans s.le),s⟩

theorem level_two [Fintype (SimpleClass (W .E₆ 2))] :
    (fusionBasedRingData (C := W E₆ 2) ℂ).globalFPField = realField 14 ∧
    (fusionBasedRingData (C := W E₆ 2) ℂ).simpleFPField = realField 14 := by
  let R := (fusionBasedRingData (C := W E₆ 2) ℂ)
  have h : 1 ≤ 2 := by decide
  have up : R.simpleFPField ≤ realField 14 := simple_upper h
  have mem := (global_le_iff _).mp le_rfl (vector h true)
  rw [vector_two] at mem
  have lo : realField 14 ≤ R.globalFPField := by
    rw [show realField 14 = realField 7 from SlTwo.SU2.odd_level 5 (by decide),
      ← SlTwo.sine_ratio_sq_field (by decide : 1 < 3) (by decide : 3+1 < 7)]
    exact adjoin_simple_le_iff.mpr mem
  exact ⟨le_antisymm (R.globalFPField_le.trans up) lo,
    le_antisymm up (lo.trans R.globalFPField_le)⟩

theorem level_three [Fintype (SimpleClass (W .E₆ 3))] :
    (fusionBasedRingData (C := W E₆ 3) ℂ).globalFPField = ℚ⟮(√5 : ℂ)⟯ ∧
    (fusionBasedRingData (C := W E₆ 3) ℂ).simpleFPField = ℚ⟮(√5 : ℂ)⟯ := by
  let R := (fusionBasedRingData (C := W E₆ 3) ℂ)
  have h : 1 ≤ 3 := by decide
  rw [← ten]
  have up : R.simpleFPField ≤ realField 10 := by
    rw [show R = (fusionBasedRingData (C := W E₆ 3) ℂ) from rfl,simple_generator h,vector_three]
    apply adjoin_simple_le_iff.mpr
    rw [Complex.ofReal_add]
    apply add_mem _ (by simp)
    apply adjoin_simple_le_iff.mp
    rw [qint,SlTwo.sine_ratio_field (by decide : 0 < 3) (by decide : 3 < 10),
      ite_eq_right (by decide),ite_eq_right (by decide)]
  have mem := (global_le_iff _).mp le_rfl (vector h true)
  rw [vector_three] at mem
  have lo : realField 10 ≤ R.globalFPField :=
    Realized.lower (a := 3) (by decide) (by decide) Realized.one _ mem
  exact ⟨le_antisymm (R.globalFPField_le.trans up) lo,
    le_antisymm up (lo.trans R.globalFPField_le)⟩

end CatLib.WZW.TypeE6
