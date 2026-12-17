/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:20:07 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.RecognizeEquivalence
public import CatLib.FusionCategory.Sphericalization.GradingEquivalence
public import CatLib.FusionCategory.Sphericalization.SignQuotientSimple

/-! # Sphericalization recovers the source of a negative sign quotient

This proves the recognition lemma for the actual free module functor.
The equivalence lies over that functor and carries the distinguished
negative involution to the sign object.
-/

@[expose] public section
noncomputable section
namespace CatLib.SignQuotient

open CategoryTheory MonoidalCategory FusionCenter BalancedCover IntrinsicSphericalization
open scoped CatLib.BalancedCover.Cover
set_option backward.isDefEq.respectTransparency false

variable {T : Type 1} [Category.{0} T] [FusionCategory ℂ T]
    (p : PivotalStructure T) (b : Center T) (e : b ⊗ b ≅ 𝟙_ (Center T))
    (self : (β_ b b).hom = 𝟙 _) (neg : pivotalDimension ℂ p b.1 = -1)

local notation "M" => Modules p b e self neg
local notation "F" => free p b e self neg

variable (hs : p.IsSpherical)

instance simples : Fintype (SimpleClass M) := SimpleClass.fintype ℂ M

/-- A spherical tensor lift of the free module functor. -/
abbrev recovery :=
  recognize (F) p hs (fun X _ => simple p b e self neg X)

local notation "L" => recovery p b e self neg hs

/-- The two members of each fiber separate in the sphericalization. -/
instance recovery_isEquivalence : (L).IsEquivalence :=
  recognize_isEquivalence (F) p hs _ b.1 neg (signIso p b e self neg)
    ((Center.forget T).mapIso e)
    (fun Y _ => surjective p b e self neg Y)
    (fun X Y _ _ => (iso_iff p b e self neg X Y).mp)

/-- Compatibility with the specified pivotal structures. -/
theorem recovery_pivotal (X : T) :
    (L).map (p.iso.hom.app X) ≫ (Frobenius.PivotalTransport.doubleComparison (L) X).hom =
      (coverPivotal M).iso.hom.app ((L).obj X) :=
  recognize_pivotal (F) p hs _ X

/-- The negative line goes to the sign. -/
def recovery_sign : (L).obj b.1 ≅ signObject M :=
  recognize_sign (F) p hs _ b.1 neg (signIso p b e self neg)

/-- The graded group of the source is the marked group of the quotient. -/
def recoveryGrading : markedGroup M ≃* semisimpleUniversalGradingGroup ℂ T :=
  (gradingEquiv (L)).symm

theorem recoveryGrading_mark (j : SimpleClass T) (t : j.rep ≅ b.1) :
    recoveryGrading p b e self neg hs (signDegree M) =
      (semisimpleUniversalGrading ℂ T).degree j := by
  apply (gradingEquiv (L)).injective
  rw [recoveryGrading, MulEquiv.apply_symm_apply]
  exact (gradingEquiv_apply (L) j (simpleClasses M (true, fusionUnitClass ℂ))
    ((L).mapIso t ≪≫ recovery_sign p b e self neg hs ≪≫ (signRepIso M).symm)).symm

end CatLib.SignQuotient
