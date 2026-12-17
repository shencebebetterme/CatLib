/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:41:10 +08:00
-/
import papers.P20261213_Lin_Wang_Zheng_PivotalAndSpherical.Main

/-! Standalone clients for both conventions on the Drinfeld center.
No sphericality, ribbon structure or extra center hypotheses are supplied. -/

open CategoryTheory MonoidalCategory CatLib CatLib.FusionCenter
attribute [local instance] centerRigid

section
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  [Fintype (SimpleClass (Center C))] (p : PivotalStructure C)

-- Equal trace choices for the ordinary center, with a freely chosen pivot.
example :
    letI := FusionCategory.center ℂ C
    ∑ X : SimpleClass (Center C), pivotalDimension ℂ (centerPivotal p) X.rep ^ 2 *
      balancedTwistScalar ℂ (centerBraidingTwist p) X =
      ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep * pivotalDimension ℂ p (i.repᘁ : C) := by
  simpa only [PivotalSide.dim, pow_two, zpow_one] using
    pivotal_center_gaussSum p .left .left 1 (Or.inl rfl)

-- Dual dimensions on both factors with the inverse twist.
example :
    letI := FusionCategory.center ℂ C
    ∑ X : SimpleClass (Center C), pivotalDimension ℂ (centerPivotal p) (X.repᘁ : Center C) ^ 2 *
      (balancedTwistScalar ℂ (centerBraidingTwist p) X)⁻¹ =
      ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep * pivotalDimension ℂ p (i.repᘁ : C) := by
  simpa only [PivotalSide.dim, pow_two, zpow_neg_one] using
    pivotal_center_gaussSum p .right .right (-1) (Or.inr rfl)

end

open CatLib.LinWangZheng

-- The source convention, stated directly using the reversed braiding and
-- the two different dimensions. Finiteness follows from the fusion structure.
example (C : Type*) [Category* C] [PivotalFusionCategory ℂ C]
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    letI := FusionCategory.center ℂ C
    letI := SimpleClass.fintype ℂ C
    letI := SimpleClass.fintype ℂ (Center C)
    letI := reverseBraiding (Center C)
    let j := PivotalCategory.pivotal (C := C)
    let q := centerPivotal j
    ∑ X : SimpleClass (Center C),
      pivotalDimension ℂ q (X.repᘁ : Center C) * pivotalDimension ℂ q X.rep *
        balancedTwistScalar ℂ (pivotalBraidingTwist q) X ^ ε =
      ∑ i : SimpleClass C, pivotalDimension ℂ j (i.repᘁ : C) * pivotalDimension ℂ j i.rep :=
  theorem_1_1 C L R ε hε

#print axioms CatLib.pivotalSlopeAut_trace
#print axioms CatLib.Vafa.balancedTwist_isOfFinOrder
#print axioms induction_inverseTwist_side
#print axioms pivotal_center_gaussSum
#print axioms pivotal_center_gaussSum_reverse
#print axioms CatLib.LinWangZheng.theorem_1_1
#print axioms CatLib.LinWangZheng.charge_eq_mixed_sum
#print axioms CatLib.LinWangZheng.corollary_1_2
