/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:21:08 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.CosetCriterion
public import CatLib.Models.GradedVec.Twist.DoubleEquivalenceCriterion

/-! # The group and twisted double forms of Naidu’s criterion -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory Naidu
open scoped Classical
set_option maxHeartbeats 950000
universe u
variable {k G J : Type u} [Field k] [Group G] [Group J] {ω : G → G → G → kˣ}
  {ξ : J → J → J → kˣ} {h : IsAssociatorCocycle ω}
variable [Finite G] [Finite J] [IsAlgClosed k] [CharZero k]
attribute [local instance] FusionCenter.centerRigid fusionCategory_center
set_option backward.isDefEq.respectTransparency false

theorem centers_iff_coset (h : IsAssociatorCocycle ω) (z : IsAssociatorCocycle ξ)
    (n : IsNormalizedAssociator ω) :
    HaveEquivalentCenters k (TwistedGradedVec ω h) (TwistedGradedVec ξ z) ↔ Criterion ω ξ :=
  (categoricallyMoritaEquivalent_iff_equivalentCenters).symm.trans (morita_iff_coset h z n)

theorem doubles_iff_coset (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
    (z : IsAssociatorCocycle ξ) (l : IsNormalizedAssociator ξ) [Fintype G] [Fintype J] :
    Nonempty (LinearBraidedEquivalence k (TwistedDouble.Rep h n) (TwistedDouble.Rep z l)) ↔
      Criterion ω ξ :=
  (TwistedDouble.braided_iff_morita h n z l).trans (morita_iff_coset h z n)

variable (k G J)

omit [Finite G] [IsAlgClosed k] [CharZero k] in
theorem untwisted_law : IsAssociatorCocycle (fun _ _ _ : G => (1 : kˣ)) := by
  intro a b c d
  simp

/-- Naidu 5.9. Here μ is a coset representative of the invariant class.
Its restriction is an ordinary two-cocycle and the equations for η
express invariance. The test asks for (21) and triviality of (24). -/
theorem groups_iff_coset :
    AreCategoricallyMoritaEquivalent.{u+1,u} k
      (TwistedGradedVec _ (untwisted_law k G)) (TwistedGradedVec _ (untwisted_law k J)) ↔
    ∃ (H : Subgroup G) (_ : IsMulCommutative H) (_n : H.Normal)
        (u : Naidu.Section (QuotientGroup.mk' H)) (m : Input u (fun _ _ _ => (1 : kˣ)))
        (f : J ≃ ((QuotientGroup.mk' H).ker →* kˣ) × (G ⧸ H)),
      (∀ a b, f (a*b) = m.multiply (f a) (f b)) ∧
        AssociatorCohomologous (fun _ _ _ => 1)
          (fun a b c => m.varpi (f a) (f b) (f c)) :=
  morita_iff_coset _ _ ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

end CatLib.TwistedGradedVec
