/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 01:44:44 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.DoubleFusion
public import CatLib.FusionCategory.Pointed.MoritaCriterion

/-! # Braided equivalences of twisted doubles via pointed duals -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedDouble
open CategoryTheory FusionCenter TwistedGradedVec
attribute [local instance] centerRigid fusionCategory_center
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
universe u
variable {G J k : Type u} [Group G] [Group J] [Fintype G] [Fintype J]
  [Field k] [IsAlgClosed k] [CharZero k] {ω : G → G → G → kˣ} {η : J → J → J → kˣ}
  (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
  (t : IsAssociatorCocycle η) (m : IsNormalizedAssociator η)

def centerComparison : LinearBraidedEquivalence k (Center (TwistedGradedVec ω h)) (Rep h n) where
  equiv := braidedCenterEquivalence h n
  additive := Functor.additive_of_preserves_binary_products _

theorem braided_iff_morita :
    Nonempty (LinearBraidedEquivalence k (Rep h n) (Rep t m)) ↔
    AreCategoricallyMoritaEquivalent.{u+1,u} k (TwistedGradedVec ω h) (TwistedGradedVec η t) := by
  constructor
  · rintro ⟨F⟩
    exact (((centerComparison h n).trans F).trans (centerComparison t m).symm).symm.moritaOfCenters
  · intro p
    obtain ⟨F⟩ := p.equivalentCenters.nonempty_linearBraidedEquivalence
    exact ⟨((centerComparison h n).symm.trans F).trans (centerComparison t m)⟩

/-- Naidu–Nikshych, Corollary 1.5. The group extension and its associator
are computed using invertible subgroup bimodules. -/
theorem braided_iff_dual_group :
    Nonempty (LinearBraidedEquivalence k (Rep h n) (Rep t m)) ↔
      ∃ (P : SubgroupDatum h) (s : P.Admissible) (a : J ≃* s.dualGroup),
        t.cohomologyClass = (s.dualAssociator_cocycle.comap a.toMonoidHom).cohomologyClass :=
  (braided_iff_morita h n t m).trans (morita_iff_dual_group h t)

end CatLib.TwistedDouble
