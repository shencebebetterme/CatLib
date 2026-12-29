/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:53:23 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.SignedRibbon
public import CatLib.GroupTheory.PreMetricGroup
import CatLib.GroupTheory.AbelianTraceSurjective
import CatLib.Modular.PositiveTwist

/-! # Realizing a metric group with prescribed dimension signs

Lift the quadratic form to an abelian cocycle and then choose the ribbon
structure. The same sign character appears in the twists and on both
sides of the polarization matrix.
-/

@[expose] public section
noncomputable section
namespace CatLib.PreMetricForm
open CategoryTheory FusionCenter
open AbelianThreeCocycle AbelianThreeCocycle.RibbonModel
set_option backward.isDefEq.respectTransparency false

variable {G : Type} [CommGroup G] [Fintype G]

/-- A single graded model realizes all the specified scalars. -/
theorem exists_signed_model (Q : PreMetricForm ℂ G) (hQ : Q.IsMetric)
    (χ : G →* ℂˣ) (hχ : ∀ g, χ g ^ 2 = 1) :
    ∃ v : cocycles G ℂˣ, (∀ g, v.val.2 g g = Q.q g) ∧
      (signedRibbon v χ hχ).IsModular ℂ ∧ labels v 1 = fusionUnitClass ℂ ∧
      (∀ i j, (signedRibbon v χ hχ).sMatrix ℂ (labels v i) (labels v j) =
        (χ i : ℂ) * χ j * Q.pointedS i j) ∧
      ∀ i, twistScalar ℂ (signedRibbon v χ hχ) (labels v i) = (χ i : ℂ) * Q.q i := by
  obtain ⟨v,hv⟩ := exists_cocycle Q.toQuadraticForm
  let := BraidedFusionCategory.ofExisting ℂ (RibbonModel v)
  change ∀ g, v.val.2 g g = Q.q g at hv
  have hq : (Laws.preMetricForm v.property).q = Q.q := funext hv
  refine ⟨v,hv,signedRibbon_isModular v χ hχ ?_,?_,?_,?_⟩
  · simpa only [IsMetric, hq] using hQ
  · apply (SimpleClass.eq_fusionUnitClass_iff ℂ).mpr
    exact ⟨SimpleClass.repOfIso (line v 1) ≪≫ TwistedGradedVec.lineUnitIso _ v.property.pentagon⟩
  · intro i j
    rw [signedRibbon_sMatrix, pointedS, hq]
    rfl
  · intro i
    rw [twistScalar_of_iso (signedRibbon v χ hχ) (labels v i)
      (SimpleClass.repOfIso (line v i)) (signedRibbon_twist_line v χ hχ i), hv]

end CatLib.PreMetricForm
