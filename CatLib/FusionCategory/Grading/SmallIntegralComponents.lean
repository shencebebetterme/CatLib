/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:25:06 +08:00
-/
module

public import CatLib.FusionCategory.Grading.RankOneComponents
public import CatLib.CategoryTheory.Monoidal.InvertibleEquivalence
public import CatLib.FusionRing.Grading.GradedFPDimension

/-! # Integral graded categories of component dimension less than four

A noninvertible simple in an integral fusion category contributes at
least four to the dimension of its component. This rules out all
noninvertible simples in the index-two argument of DGNO 4.8.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory
open scoped Classical

variable {k G C : Type*} [Field k] [IsAlgClosed k] [Group G] [Fintype G]
    [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]

/-- If the common component dimension is strictly less than four in
an integral fusion category, every simple is invertible. -/
theorem pointed_of_integral_small_components (γ : FusionGrading k C G)
    (hf : γ.IsFaithful) (h : IsIntegralFusion (C := C) k)
    (small : fusionGlobalFPDim (C := C) k < 4 * Nat.card G) :
    IsPointedTensorCategory (C := C) := by
  let B := fusionBasedRingData (C := C) k
  have bound : B.componentFPDim γ 1 < 4 := by
    rw [fusionGlobalFPDim_eq_basedRing, B.globalFPDim_eq_card_mul_neutral γ
      (fusionBasedRingData_isFusion k).2 hf, Nat.card_eq_fintype_card, mul_comm (4 : ℝ)] at small
    exact lt_of_mul_lt_mul_left small (Nat.cast_nonneg _)
  intro X s
  let i := SimpleClass.of X
  apply IsTensorInvertible.of_iso _ (SimpleClass.repOfIso X)
  apply tensorInvertible_of_fusionFPDim_sq k i
  have upper : fusionFPDim k i.rep ^ 2 < 4 := by
    have eq := B.componentFPDim_eq_neutral γ (fusionBasedRingData_isFusion k).2 hf (γ.degree i)
    rw [← eq] at bound
    change (∑ j, if γ.degree j = γ.degree i then B.fpDim (B.basis j) ^ 2 else 0) < 4 at bound
    apply lt_of_le_of_lt _ bound
    rw [fusionFPDim_eq_basedRing, fusionObjectClass_rep]
    simpa only [ite_true,eq_self] using! Finset.single_le_sum
      (f := fun j => if γ.degree j = γ.degree i then B.fpDim (B.basis j) ^ 2 else 0)
      (fun j _ => by split <;> positivity) (Finset.mem_univ i)
  obtain ⟨n,eq⟩ := h i.rep
  have pos := fusionFPDim_rep_pos k i
  rw [eq] at upper pos ⊢
  have one : 0 < n := by exact_mod_cast pos
  have two : n ^ 2 < 4 := by exact_mod_cast upper
  have : n = 1 := by nlinarith
  simp [this]

end CatLib.FusionGrading
