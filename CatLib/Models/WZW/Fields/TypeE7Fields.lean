/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 16:20:54 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeE7Reduction

/-! # Determining the sign of the square root in type E₇ -/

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
open SlTwo (realField)

theorem flip (σ : ℂ ≃+* ℂ) (e : σ (v k) = -(v k) ∨ σ (v k) = -(v k)⁻¹) :
    σ ((X).qdim : ℂ) ≠ ((X).qdim : ℂ) := by
  have nz := Complex.ofReal_ne_zero.mpr (X).qdim_pos.ne'
  rw [vector_dimension] at nz
  rw [vector_dimension,map_sum]
  have neg (i : Fin 28) :
      σ (v k ^ heights i + (v k ^ heights i)⁻¹) =
        -(v k ^ heights i + (v k ^ heights i)⁻¹) := by
    have d : Odd (heights i) := Nat.odd_iff.mpr
      ((show ∀ j, heights j % 2 = 1 by decide +kernel) i)
    rw [map_add,map_inv₀,map_pow]
    rcases e with g|g
    · rw [g,d.neg_pow,inv_neg,neg_add]
    rw [g,d.neg_pow,inv_pow,inv_neg,inv_inv,neg_add,add_comm]
  simp only [neg,sum_neg_distrib]
  exact fun h => nz (neg_eq_self.mp h)

variable [Fintype (SimpleClass (W .E₇ k))]
local notation "F" => fusionBasedRingData (C := W E₇ k) ℂ

theorem fields (h : 4 ≤ k) :
    (F).globalFPField = realField κ ∧ (F).simpleFPField = realField (N) ∧
    eigenvalueField E₇ k = realField (N) := by
  have lo := (field_bounds (t := E₇) (k := k)).2.2
  have up := lo.trans real_upper
  have eq : (F).simpleFPField = realField (N) := by
    refine le_antisymm up (real_le_of_fixed (Nat.mul_pos (by decide) (E₇.shiftedLevel_pos k)) _ up ?_)
    intro σ fix
    have le := (global_field h).symm.le.trans (F).globalFPField_le
    have g := zeta_alternatives σ (fun x hx => fix x (le hx))
    rw [← show v k ^ 2 = zeta κ from zeta_multiple 2 _ (by decide),
      map_pow,← inv_pow,sq_eq_sq_iff_eq_or_eq_neg,sq_eq_sq_iff_eq_or_eq_neg] at g
    change σ (v k) = v k ∨ σ (v k) = (v k)⁻¹
    by_contra bad
    exact flip (by omega : 1 ≤ k) σ (by tauto) (fix _ ((simple_le_iff _).mp le_rfl _))
  exact ⟨global_field h,eq,le_antisymm real_upper (eq.symm.le.trans lo)⟩

end CatLib.WZW.TypeE7
