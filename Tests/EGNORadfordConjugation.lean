/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:40:05 +08:00
-/
import CatLib.TensorCategory.Distinguished.RadfordConjugation
import CatLib.TensorCategory.Distinguished.RadfordPower

/-! EGNO 7.19.1. Check both the general conjugation formula and the
orientation of the crossing for the two double-dual functors. -/

open CategoryTheory CategoryTheory.MonoidalCategory CatLib CatLib.Radford

variable {C : Type*} [Category* C] [MonoidalCategory C] {D : C}

example [HasRightDual D] {F G : C ⥤ C} {a : Tensorator F} {b : Tensorator G}
    (s : Crossing a b D) (hD : IsTensorInvertible D) :
    ∃ i : G ≅ F ⋙ tensorLeft (Dᘁ : C) ⋙ tensorRight D, ∀ X Y,
      (b X Y).hom ≫ i.hom.app (X ⊗ Y) =
        (i.hom.app X ⊗ₘ i.hom.app Y) ≫ (conjugationTensor a hD X Y).hom :=
  ⟨s.conjugationIso hD, s.conjugationIso_tensor hD⟩

example [RigidCategory C] (s : Crossing (leftTensorator C) (rightTensorator C) D)
    (hD : IsTensorInvertible D) :
    ∃ i : doubleDual C ≅ doubleLeftDual C ⋙ tensorLeft (Dᘁ : C) ⋙ tensorRight D, ∀ X Y,
      (doubleDualTensor X Y).hom ≫ i.hom.app (X ⊗ Y) =
        (i.hom.app X ⊗ₘ i.hom.app Y) ≫
          (insertMiddle hD ((doubleLeftDual C).obj X) ((doubleLeftDual C).obj Y)).inv ≫
          ((Dᘁ : C) ◁ (doubleLeftDualTensor X Y).hom) ▷ D :=
  ⟨s.conjugationIso hD, s.conjugationIso_tensor hD⟩

#print axioms CatLib.Radford.insertMiddle
#print axioms CatLib.Radford.cancelCrossing
#print axioms CatLib.Radford.insertMiddle_cancel
#print axioms CatLib.Radford.conjugationTensor
#print axioms CatLib.Radford.Crossing.cancelIso_tensor
#print axioms CatLib.Radford.Crossing.conjugationIso
#print axioms CatLib.Radford.Crossing.conjugationIso_tensor
