/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 04:59:09 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.GroupTheoreticalBraids
public import CatLib.FusionCategory.Frobenius.StationarySplitting
public import CatLib.FusionCategory.Frobenius.TensorDescent
public import CatLib.FusionCategory.Frobenius.NilpotentSubcategory
public import CatLib.FusionCategory.Frobenius.ExteriorBlock
public import CatLib.FusionCategory.Grading.WeakIntegrality

/-! # Braid splitting in nilpotent braided fusion categories

Pair each simple with itself in the Deligne square. These new labels
have integral dimension, so all their words lie in a group-theoretical
subcategory. On invariant tensors this gives precisely the tensor
square of the original action. Descent and bending finish the proof.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk.Slots
open CategoryTheory MonoidalCategory Limits ArtinBraid ColoredBraid Sphere Boundary DualBlock
open DeligneTensorProduct DiskMap
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory productBraiding
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C] {n : ℕ}

def IntegralPartSplits (M : Type 1) [Category.{0} M] [FusionCategory ℂ M] [BraidedCategory M]
    [Fintype (SimpleClass M)] : Prop :=
  let S := integralClasses ℂ M
  letI := S.fusionCategory
  BraidSplitting S.Category

theorem integral_part_integral [Fintype (SimpleClass C)] :
    let S := integralClasses ℂ C
    letI := S.fusionCategory
    IsIntegralFusion (C := S.Category) ℂ := by
  let S := integralClasses ℂ C
  let := S.fusionCategory
  change IsIntegralFusion (C := S.Category) ℂ
  intro X
  rw [S.fpDim_obj X]
  exact (integralClasses_iff ℂ X.obj).mp X.property

theorem integral_part_nilpotent [Fintype (SimpleClass C)] (nil : IsNilpotentFusion C) :
    IntegralPartSplits C := by
  let S := integralClasses ℂ C
  let := S.fusionCategory
  let : BraidedFusionCategory ℂ S.Category := BraidedFusionCategory.ofExisting ℂ _
  exact group_theoretical_braid_splitting (groupTheoretical_of_integral_nilpotent_braided
    (integral_part_integral (C := C)) (S.nilpotent_of_ambient nil))

theorem integral_colored_step_of [Fintype (SimpleClass C)] (ss : IntegralPartSplits C)
    {I : Type 1} [Fintype I] (F : I → C) (int : ∃ z : ℤ, fusionFPDim ℂ (⨁ F) = z)
    (w : Fin (n+1) → I) :
    Representation.IsSemisimpleRepresentation ((firstAction F w).comp (pureStep w)) := by
  let S := integralClasses ℂ C
  let := S.fusionCategory
  let : BraidedFusionCategory ℂ S.Category := BraidedFusionCategory.ofExisting ℂ _
  have mem : S.property (⨁ F) := (integralClasses_iff ℂ _).mpr int
  exact splitting_colored_step F S.property.ι ss
    ⟨_,mem⟩ ⟨_,S.isTensor.tensor S.isTensor.unit (S.isTensor.dual mem).1⟩ rfl rfl w

local notation "F" => SimpleClass.rep (C := C)
local notation "P" => FusionProduct ℂ C C

theorem diagonal_colored_step [Fintype (SimpleClass C)] (weak : IsWeaklyIntegralFusion (C := C) ℂ)
    (split : ∀ [Fintype (SimpleClass P)], IntegralPartSplits P)
    (w : Fin (n+1) → SimpleClass C) :
    Representation.IsSemisimpleRepresentation ((firstAction F w).comp (pureStep w)) := by
  let : BraidedFusionCategory ℂ P := BraidedFusionCategory.ofExisting ℂ _
  let := SimpleClass.fintype ℂ P
  have sq (i : SimpleClass C) : ∃ z : ℤ, fusionFPDim ℂ (exteriorLabels F F i) = z := by
    obtain ⟨a,_,ha⟩ := weak.simple_fpDim_sqrt ℂ i.rep
    refine ⟨a,?_⟩
    rw [exteriorLabels,fusionProduct_objFPDim,ha,← pow_two,Real.sq_sqrt (Nat.cast_nonneg _),
      Int.cast_natCast]
  choose z hz using sq
  have int : ∃ t : ℤ, fusionFPDim ℂ (⨁ (exteriorLabels F F)) = t := by
    refine ⟨∑ i, z i,?_⟩
    rw [fusionFPDim_biproduct,Int.cast_sum]
    exact Finset.sum_congr rfl fun i _ => hz i
  have ss := integral_colored_step_of split (exteriorLabels F F) int w
  apply of_tensor_square
  refine by_embedding _ _ (columns F F w).toLinearMap (columns F F w).injective ?_ ss
  exact fun g => columns_action F F w (pureStep w g)

theorem pure_of_integral_part (weak : IsWeaklyIntegralFusion (C := C) ℂ)
    (split : ∀ [Fintype (SimpleClass P)], IntegralPartSplits P) : PureSplitting C := by
  let := SimpleClass.fintype ℂ C
  exact fun X S _ _ => pure_of_step (diagonal_colored_step weak split) X S

theorem integral_colored_step [Fintype (SimpleClass C)] (nil : IsNilpotentFusion C)
    {I : Type 1} [Fintype I] (A : I → C) (int : ∃ z : ℤ, fusionFPDim ℂ (⨁ A) = z)
    (w : Fin (n+1) → I) :
    Representation.IsSemisimpleRepresentation ((firstAction A w).comp (pureStep w)) :=
  integral_colored_step_of (integral_part_nilpotent nil) A int w

theorem nilpotent_colored_step [Fintype (SimpleClass C)] (nil : IsNilpotentFusion C)
    (w : Fin (n+1) → SimpleClass C) :
    Representation.IsSemisimpleRepresentation ((firstAction F w).comp (pureStep w)) := by
  apply diagonal_colored_step nil.weaklyIntegral _ w
  let : BraidedFusionCategory ℂ P := BraidedFusionCategory.ofExisting ℂ _
  intro
  exact integral_part_nilpotent (nil.deligne ℂ nil)

/-- Pure braid actions split in every degree, including for nonintegral
nilpotent categories. -/
theorem nilpotent_pure_splitting (nil : IsNilpotentFusion C) : PureSplitting C := by
  let := SimpleClass.fintype ℂ C
  exact fun X S _ _ => pure_of_step (nilpotent_colored_step nil) X S

theorem nilpotent_braid_splitting (nil : IsNilpotentFusion C) : BraidSplitting C :=
  braid_iff_pure.mpr (nilpotent_pure_splitting nil)

end CatLib.Frobenius.Disk.Slots
