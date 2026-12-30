/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen, shence
Created: 2026-12-30 13:14:26 +08:00
-/
module

public import CatLib.CategoryTheory.FullImageLift
public import Mathlib.CategoryTheory.ObjectProperty.Equivalence

/-! # Restricting equivalences to corresponding full subcategories

The restriction in Mathlib inherits each of additivity, linearity,
monoidality and braidedness independently of the others. Its tensor
comparison commutes with both full inclusions.
-/

@[expose] public section
noncomputable section
namespace CategoryTheory
open MonoidalCategory Functor.LaxMonoidal

variable {C D : Type*} [Category* C] [Category* D]
    {P : ObjectProperty C} {Q : ObjectProperty D}

namespace Equivalence

variable (e : C ≌ D) [Q.IsClosedUnderIsomorphisms] (h : Q.inverseImage e.functor = P)

include h in
omit [Q.IsClosedUnderIsomorphisms] in
theorem congrFullSubcategory_mem (X : P.FullSubcategory) :
    Q ((P.ι ⋙ e.functor).obj X) := by
  change Q.inverseImage e.functor X.obj
  rw [h]
  exact X.property

section
variable [Preadditive C] [Preadditive D]

instance congrFullSubcategory_additive [e.functor.Additive] :
    (e.congrFullSubcategory h).functor.Additive :=
  inferInstanceAs (Q.lift (P.ι ⋙ e.functor) (congrFullSubcategory_mem e h)).Additive

instance congrFullSubcategory_linear {R : Type*} [Semiring R] [Linear R C] [Linear R D]
    [e.functor.Linear R] : (e.congrFullSubcategory h).functor.Linear R :=
  Q.lift_linear _ (congrFullSubcategory_mem e h) R

end

variable [MonoidalCategory C] [MonoidalCategory D] [P.IsMonoidal] [Q.IsMonoidal]

instance congrFullSubcategory_monoidal [e.functor.Monoidal] :
    (e.congrFullSubcategory h).functor.Monoidal :=
  CatLib.monoidalLift Q _ (congrFullSubcategory_mem e h)

instance congrFullSubcategory_braided [BraidedCategory C] [BraidedCategory D]
    [e.functor.Braided] : (e.congrFullSubcategory h).functor.Braided :=
  Q.braidedLift _ (congrFullSubcategory_mem e h)

end Equivalence

variable [MonoidalCategory C] [MonoidalCategory D]

/-- Corestriction followed by the inclusion recovers the original
monoidal functor, including its tensor and unit comparisons. -/
theorem ObjectProperty.liftCompιIso_monoidal (Q : ObjectProperty D) [Q.IsMonoidal]
    (F : C ⥤ D) [F.Monoidal] (m : ∀ X, Q (F.obj X)) :
    letI := CatLib.monoidalLift Q F m
    (Q.liftCompιIso F m).hom.IsMonoidal := by
  let := CatLib.monoidalLift Q F m
  refine ⟨?_,fun X Y => ?_⟩
  · change (𝟙 _ ≫ ε F) ≫ 𝟙 _ = ε F
    simp
  · change (𝟙 _ ≫ μ F X Y) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ F X Y
    simp

namespace Equivalence
variable (e : C ≌ D) [P.IsMonoidal] [Q.IsMonoidal] [Q.IsClosedUnderIsomorphisms]
    (h : Q.inverseImage e.functor = P)

/-- Compatibility of the restricted equivalence with both inclusions. -/
def congrFullSubcategoryIso :
    (e.congrFullSubcategory h).functor ⋙ Q.ι ≅ P.ι ⋙ e.functor :=
  Q.liftCompιIso (P.ι ⋙ e.functor) (congrFullSubcategory_mem e h)

instance congrFullSubcategoryIso_monoidal [e.functor.Monoidal] :
    (e.congrFullSubcategoryIso h).hom.IsMonoidal :=
  Q.liftCompιIso_monoidal (P.ι ⋙ e.functor) (congrFullSubcategory_mem e h)

end Equivalence
end CategoryTheory
