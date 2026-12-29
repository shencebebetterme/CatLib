/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:04:43 +08:00
-/
import CatLib.FusionCategory.Grading.LiftedTwist

/-! # Fixed-lift classification for actual crossed extensions -/

open CategoryTheory CatLib BraidedAutEquivClass.LiftClasses
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
universe u
variable {k G : Type u} [Field k] [CharZero k] [IsAlgClosed k] [Group G] [Finite G]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    {D : Discrete G ⥤ BraidedAut k C} [D.Monoidal]
    (nd : IsMugerNondegenerate C)

example (E : LiftedExtension D) :
    ∃ M : LiftedExtension.Presentation nd D, M.base.RealizesLift M.twist E ∧
      Function.Bijective (PicardMultiplication.CoherentReassociation.liftClasses
        M.base.positive M.twist) := by
  obtain ⟨M,h⟩ := LiftedExtension.Presentation.exists_of_lift nd E
  exact ⟨M,h,M.classification.bijective⟩

example (M : LiftedExtension.Presentation nd D)
    {X : FusionGrading.ChargedExtension k G C} {x : X.charge.Twist D}
    {E : LiftedExtension D} (h : X.RealizesLift x E)
    {z : G → G → G → kˣ} (hz : IsAssociatorCocycle z) :
    letI := M.torsor
    hz.cohomologyClass +ᵥ E.classOf =
      ((X.fixed.2.associator.twist hz).realizeLift X.positive x).classOf :=
  M.vadd_of_realizes h hz

example {H : Type (u+1)} [Group H] (e : G ≃* H)
    {ρ : G →* BraidedAutEquivClass k C}
    (d : ∀ g, BraidedAut.cls (D.obj (Discrete.mk g)) = ρ g)
    (h : sectorObstruction₄ nd e.toMonoidHom (BraidedAut.liftClassAlong e d) = 0) :
    ∃ T : AddTorsor (groupCohomology (trivialAssociatorCoefficients G kˣ) 3)
      (LiftedExtension.Classes D),
      ∀ ξ (E F : LiftedExtension D),
        T.vadd ξ E.classOf = F.classOf ↔ LiftedExtension.IsTwist ξ E F :=
  BraidedAut.liftedExtension_torsor e nd d h

variable (E F : LiftedExtension D) {z w : G → G → G → kˣ}
    (hz : IsAssociatorCocycle z) (hw : IsAssociatorCocycle w)

example :
    ∃! ξ : groupCohomology (trivialAssociatorCoefficients G kˣ) 3,
      ∃ (v : G → G → G → kˣ) (hv : IsAssociatorCocycle v),
        IsNormalizedAssociator v ∧ hv.cohomologyClass = ξ ∧
        (E.cocycleTwist nd hv).IsEquivalent F := by
  simp only [← E.isTwist_iff_normalized nd F]
  exact E.existsUnique_twist nd F

example :
    (E.cocycleTwist nd hz).classOf = (E.cocycleTwist nd hw).classOf ↔
      AssociatorCohomologous z w :=
  LiftedExtension.classOf_eq_iff.trans (E.cocycleTwist_equivalent_iff nd hz hw)

example : (E.classification nd).symm (E.cocycleTwist nd hz).classOf = hz.cohomologyClass :=
  (E.classification nd).symm_apply_eq.mpr (E.classification_cocycle nd hz).symm

example :
    let M := E.presentation nd
    ∃ R : (M.base.fixed.2.products.homogeneousGrading M.base.fixed.2.associator.val).FusionRealization z,
      R.HasTarget (E.cocycleTwist nd hz).extension.total :=
  E.cocycleTwist_target nd hz

#print axioms CatLib.LiftedExtension.Presentation.classification
#print axioms CatLib.LiftedExtension.Presentation.vadd_of_realizes
#print axioms CatLib.BraidedAut.liftedExtension_torsor
#print axioms CatLib.LiftedExtension.cocycleTwist_target
#print axioms CatLib.LiftedExtension.isTwist_iff_normalized
#print axioms CatLib.LiftedExtension.cocycleTwist_equivalent_iff
#print axioms CatLib.LiftedExtension.existsUnique_twist
