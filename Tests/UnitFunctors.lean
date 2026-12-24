/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 16:05:45 +08:00
-/
import papers.P2006_Kock_UnitsInMonoidalCategories.Main

/-! # Compatibility tests for strong and lax functors -/

open CatLib CategoryTheory CatLib.TensorReassociation

section
variable {C H : Type*} [Category* C] [Category* H] {A : TensorReassociation C}
    {D : TensorReassociation H} [A.Coherent] [D.Coherent] {F : C ⥤ H}
    (p : A.Comparison D F) {I : C} {J : H} (U : A.LR I) (V : D.LR J) (e : J ≅ F.obj I)

-- Only the left equation at the source unit is supplied.
example (h : D.right e.hom (F.obj I) ≫ (p.μ I I).hom ≫ F.map (U.left.hom.app I) =
    V.left.hom.app (F.obj I)) (X : C) :
    D.left (F.obj X) e.hom ≫ (p.μ X I).hom ≫ F.map (U.right.hom.app X) =
    V.right.hom.app (F.obj X) :=
  ((p.lrMap_iff_left U V e).2 h).right X

example (S T : A.LRUnit) :
    (LRUnit.forget D).map ((p.lift U V e).comparison.μ S T).hom =
      (p.μ S.carrier T.carrier).hom := (p.lift U V e).comparison_hom S T

example (L M : p.Lift) : L = M := Subsingleton.elim _ _

end

section
open MonoidalCategory
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} (p : LaxTensorator F) (e : 𝟙_ D ⟶ F.obj (𝟙_ C))

example : Cat.of (SaavedraMonoid D) ≅ Cat.of (Mon D) := SaavedraMonoid.categoryIso D

example (h : GentleUnit p.mul e)
    (hl : ∀ X, Epi (p.μ (𝟙_ C) X)) (hr : ∀ X, Epi (p.μ X (𝟙_ C))) : F.LaxMonoidal :=
  (saavedraLaxEquiv F) ⟨p, e, h, hl, hr⟩

open OneSidedTensor in
example : (∀ X Y, Mono (lax.μ X Y)) ∧ Mono inclusion ∧ ¬ lax.LR inclusion :=
  ⟨comparison_mono, inclusion_mono, fun h => right_fails (h.right witness)⟩

end

open UnitPresentation in
example : (changeTwoFunctor .saavedra .lr).comp (changeTwoFunctor .lr .saavedra) =
    StrictPseudofunctor.id (UnitPresentation .saavedra) := changeTwoFunctor_comp _ _

#print axioms Comparison.lrMap_iff_saavedraMap
#print axioms Comparison.saavedraMap_iff_compatible
#print axioms Comparison.unique_of_image
#print axioms Comparison.exists_lrMap_iff
#print axioms Comparison.change_units
#print axioms Comparison.lrMap_iff_left
#print axioms Comparison.lrMap_iff_right
#print axioms Comparison.unit_of_multiplicative
#print axioms Comparison.Lift.imageMul_eq
#print axioms Comparison.Lift.forget
#print axioms Comparison.Lift.comparison_hom
#print axioms Comparison.lift
#print axioms Comparison.nonempty_lift_iff
#print axioms UnitPresentation.units
#print axioms UnitPresentation.categoryIso
#print axioms UnitPresentation.bicategory
#print axioms UnitPresentation.changeTwoFunctor
#print axioms UnitPresentation.changeTwoFunctor_comp
#print axioms GentleUnit.unit_laws
#print axioms GentleUnit.left_of_epi
#print axioms GentleUnit.right_of_epi
#print axioms LaxTensorator.lr_iff_saavedra
#print axioms LaxTensorator.lr_of_mono
#print axioms LaxTensorator.saavedra_of_unit_isos
#print axioms saavedraLaxEquiv
#print axioms OneSidedTensor.whisker_not_mono
#print axioms OneSidedTensor.one_sided
