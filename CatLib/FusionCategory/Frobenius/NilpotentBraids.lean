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

theorem integral_colored_step [Fintype (SimpleClass C)] (nil : IsNilpotentFusion C)
    {I : Type 1} [Fintype I] (F : I → C) (int : ∃ z : ℤ, fusionFPDim ℂ (⨁ F) = z)
    (w : Fin (n+1) → I) :
    Representation.IsSemisimpleRepresentation ((firstAction F w).comp (pureStep w)) := by
  let S := integralClasses ℂ C
  let := S.fusionCategory
  let : BraidedFusionCategory ℂ S.Category := BraidedFusionCategory.ofExisting ℂ _
  have h : IsIntegralFusion (C := S.Category) ℂ := by
    intro X
    rw [S.fpDim_obj X]
    exact (integralClasses_iff ℂ X.obj).mp X.property
  have gt := groupTheoretical_of_integral_nilpotent_braided h (S.nilpotent_of_ambient nil)
  have mem : S.property (⨁ F) := (integralClasses_iff ℂ _).mpr int
  exact splitting_colored_step F S.property.ι (group_theoretical_braid_splitting gt)
    ⟨_,mem⟩ ⟨_,S.isTensor.tensor S.isTensor.unit (S.isTensor.dual mem).1⟩ rfl rfl w

local notation "F" => SimpleClass.rep (C := C)
local notation "P" => FusionProduct ℂ C C

theorem nilpotent_colored_step [Fintype (SimpleClass C)] (nil : IsNilpotentFusion C)
    (w : Fin (n+1) → SimpleClass C) :
    Representation.IsSemisimpleRepresentation ((firstAction F w).comp (pureStep w)) := by
  let : BraidedFusionCategory ℂ P := BraidedFusionCategory.ofExisting ℂ _
  let := SimpleClass.fintype ℂ P
  have weak : IsWeaklyIntegralFusion (C := C) ℂ := nil.weaklyIntegral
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
  have ss := integral_colored_step (nil.deligne ℂ nil) (exteriorLabels F F) int w
  apply of_tensor_square
  refine by_embedding _ _ (columns F F w).toLinearMap (columns F F w).injective ?_ ss
  exact fun g => columns_action F F w (pureStep w g)

/-- Pure braid actions split in every degree, including for nonintegral
nilpotent categories. -/
theorem nilpotent_pure_splitting (nil : IsNilpotentFusion C) : PureSplitting C := by
  let := SimpleClass.fintype ℂ C
  exact fun X S _ _ => pure_of_step (nilpotent_colored_step nil) X S

theorem nilpotent_braid_splitting (nil : IsNilpotentFusion C) : BraidSplitting C :=
  braid_iff_pure.mpr (nilpotent_pure_splitting nil)

end CatLib.Frobenius.Disk.Slots
