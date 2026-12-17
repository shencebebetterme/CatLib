/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:44:09 +08:00
-/
import CatLib.FusionRing.Grading.Subgroups

/-! EGNO 4.14.7 on the basis labels, without finite-rank assumptions. -/

open CatLib

variable {ι A : Type*} [Ring A] (B : BasedRingData ι A) (hu : B.IsUnital)

example (S : B.ClosedOverAdjoint) (i : ι) :
    B.universalGrading.degree i ∈ B.gradingSubgroupOrderIso hu S ↔ i ∈ S.val := by
  rw [← B.mem_gradingSubgroupOrderIso_symm hu, OrderIso.symm_apply_apply]

example (H : Subgroup B.UniversalGradingGroup) (i : ι) :
    i ∈ ((B.gradingSubgroupOrderIso hu).symm H).val ↔ B.universalGrading.degree i ∈ H :=
  B.mem_gradingSubgroupOrderIso_symm hu H i

-- The subgroup of order one recovers precisely the adjoint support.
example : ((B.gradingSubgroupOrderIso hu).symm ⊥).val = B.adjointSupport Set.univ := by
  ext i
  rw [B.mem_gradingSubgroupOrderIso_symm, Subgroup.mem_bot, B.universalDegree_eq_one_iff hu]

example (S T : B.ClosedOverAdjoint) :
    B.gradingSubgroupOrderIso hu S ≤ B.gradingSubgroupOrderIso hu T ↔ S.val ⊆ T.val :=
  (B.gradingSubgroupOrderIso hu).map_rel_iff

include hu in
example [IsMulCommutative A] (H : Subgroup B.UniversalGradingGroup) : H.Normal :=
  B.gradingSubgroup_normal hu H

include hu in
example [IsMulCommutative A] (x y : B.UniversalGradingGroup) : x * y = y * x :=
  (isMulCommutative_iff.mp (B.universalGradingGroup_isMulCommutative hu)) x y

#print axioms CatLib.BasedRingData.generated_subset
#print axioms CatLib.BasedRingData.isClosedSupport_iff_generated_eq
#print axioms CatLib.BasedRingData.universalDegree_dual
#print axioms CatLib.BasedRingData.mem_of_universalDegree_eq
#print axioms CatLib.BasedRingData.degreeSubgroup
#print axioms CatLib.BasedRingData.supportOfSubgroup
#print axioms CatLib.BasedRingData.gradingSubgroupOrderIso
#print axioms CatLib.BasedRingData.mem_gradingSubgroupOrderIso
#print axioms CatLib.BasedRingData.mem_gradingSubgroupOrderIso_symm
#print axioms CatLib.BasedRingData.faithfulGrading_isMulCommutative
#print axioms CatLib.BasedRingData.universalGradingGroup_isMulCommutative
#print axioms CatLib.BasedRingData.gradingSubgroup_normal
