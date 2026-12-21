/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 04:44:28 +08:00
-/
module

public import CatLib.Modular.Transitive.Nonsplit
public import CatLib.FusionCategory.Fermionic.UnitarySixteen

/-! # The even sector of SU(2) at level 4m+2 -/
@[expose] public section
noncomputable section
namespace CatLib.SlTwo.SU2
open CategoryTheory MonoidalCategory FusionCenter Transitive
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {k m : ℕ}

theorem even_half (pos : 0 < k) :
    2 * fusionGlobalFPDim (C := EvenPart k) ℂ = fusionGlobalFPDim (C := SU2 k) ℂ := by
  have ne : (0 : Weight k).rev ≠ 0 := fun h => by
    have := congrArg Fin.val h
    simp only [Fin.val_rev,Fin.val_zero] at this
    omega
  have t := sMatrix_orthog_real k (0 : Weight k).rev 0
  rw [ite_eq_right ne] at t
  simp only [sMatrix_reflect,sMatrix_zero_left] at t
  rw [← categoryTable_globalFPDim ℂ (evenLabels k),even_categoryTable,
    FusionTable.globalFPDim,SU2.globalFPDim,← sum_qdim_sq]
  simp only [evenTable_fpDim]
  rw [← Finset.sum_map (f := fun x => qdim k x ^ 2)]
  have e : Finset.univ.map (evenWeight k) = Finset.univ.filter (fun a : Weight k => Even a.val) := by
    ext a
    rw [mem_evenWeight_image,Finset.mem_filter, and_iff_right (Finset.mem_univ a)]
  conv_rhs =>
    rw [← add_zero (∑ a : Weight k, qdim k a ^ 2),← t,← Finset.sum_add_distrib]
  rw [e,Finset.sum_filter,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rcases Nat.even_or_odd i.val with h | h
  · rw [ite_eq_left h,h.neg_one_pow]
    ring
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr h),h.neg_one_pow]
    ring

theorem slight_even (level : k = 4*m+2) : IsSlightlyDegenerate ℂ (EvenPart k) := by
  let := BraidedFusionCategory.ofExisting ℂ (EvenPart k)
  let := Fintype.ofEquiv _ (evenLabels k)
  let P : Profile (evenRibbon k) k (phase k ^ 2) :=
    ⟨evenLabels k,evenLabels_zero k,even_categoryTable k,AlgEquiv.refl,rfl,even_dim k,even_twist k⟩
  exact P.slight level

end CatLib.SlTwo.SU2
