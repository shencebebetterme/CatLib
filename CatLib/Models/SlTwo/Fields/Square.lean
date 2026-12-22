/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 13:51:00 +08:00
-/
module

public import CatLib.Models.SlTwo.Fields.Verlinde

/-! # The squared sine ratio recovers the whole real field at interior labels -/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo
open CategoryTheory MonoidalCategory IntermediateField Real
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
variable {k : ℕ}

theorem qdim_sq_mem (a : Weight k) :
    (qdim k a : ℂ)^2 ∈ realField (k+2) := by
  let := SimpleClass.fintype ℂ (SU2 k)
  have t := (fusionBasedRingData (C := SU2 k) ℂ).fpDim_sq_mem_globalFPField
    (fusionBasedRingData_isFusion ℂ).2 (SU2.labels k a)
  have e := (SU2.data k).fpDim a
  rw [fusionFPDim_eq_basedRing,fusionObjectClass_rep] at e
  rw [← SU2.global_field]
  have v : (fusionBasedRingData (C := SU2 k) ℂ).fpDim
      ((fusionBasedRingData (C := SU2 k) ℂ).basis (SU2.labels k a)) = qdim k a := e
  rw [← v]
  exact t

theorem qdim_sq_field (a : Weight k) (lo : 0 < a.val) (hi : a.val < k) :
    ℚ⟮(qdim k a : ℂ)^2⟯ = realField (k+2) := by
  refine le_antisymm (adjoin_simple_le_iff.mpr (qdim_sq_mem a)) ?_
  let := SimpleClass.fintype ℂ (SU2 k)
  let K := ℚ⟮(qdim k a : ℂ)^2⟯
  let D := dimensionSubcategory (C := SU2 k) ℂ K
  let b : Weight k := ⟨2,by omega⟩
  have p : fusion k a a b = 1 := by
    simp only [b,fusion,fusionCoeff,Nat.even_iff]
    rw [ite_eq_left (by omega)]
  have m : D.property (SU2.line k a ⊗ SU2.line k a) := by
    rw [show D = dimensionSubcategory (C := SU2 k) ℂ K from rfl,
      dimensionSubcategory_iff,fusionFPDim_tensor,SU2.line_fpDim,Complex.ofReal_mul,← sq]
    exact mem_adjoin_simple_self ℚ _
  obtain ⟨f,n⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (Nat.zero_lt_one.trans_eq ((SU2.multiplicity k a a b).trans p).symm)
  let := mono_of_nonzero_from_simple n
  have e := (dimensionSubcategory_iff ℂ K _).mp (D.property.prop_of_mono f m)
  rw [SU2.line_fpDim] at e
  exact (Field.second_iff _ (by omega)).mp e

theorem sine_ratio_label {n m : ℕ} (lo : 0 < n) (hi : n < m) :
    sin (n*π/m) / sin (π/m) = qdim (m-2) ⟨n-1,by omega⟩ := by
  rw [qdim_eq_div_sin]
  dsimp
  rw [Nat.cast_sub (by omega : 2 ≤ m),Nat.cast_sub lo]
  push_cast
  ring_nf

theorem sine_ratio_sq_field {n m : ℕ} (lo : 1 < n) (hi : n+1 < m) :
    ℚ⟮((sin (n*π/m) / sin (π/m) : ℝ) : ℂ)^2⟯ = realField m := by
  rw [sine_ratio_label (by omega : 0 < n) (by omega : n < m),
    qdim_sq_field _ (by simp; omega) (by simp; omega),Nat.sub_add_cancel (by omega)]

end CatLib.SlTwo
