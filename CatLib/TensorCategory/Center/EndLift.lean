/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:55:51 +08:00
-/
module

public import CatLib.TensorCategory.Center.EndHalfBraiding

/-!
# Lifting morphisms into the central end

We use an objectwise representing end. Functoriality in the object `V` will follow
from the adjunction, so no functor structure on the assignment `V ↦ E V` is needed.
-/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory

namespace CatLib.FusionCenter

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- The half-braiding turns an underlying map into a natural family. -/
def centralFamily {V : C} (Z : Center C) (f : Z.1 ⟶ V) : tensorLeft Z.1 ⟶ tensorRight V where
  app T := (Z.2.β T).hom ≫ T ◁ f
  naturality T U a := by
    change (Z.1 ◁ a) ≫ (Z.2.β U).hom ≫ U ◁ f = ((Z.2.β T).hom ≫ T ◁ f) ≫ (a ▷ V)
    rw [Z.2.naturality_assoc, Category.assoc, whisker_exchange]

end CatLib.FusionCenter

namespace CatLib.CentralEnd
open CatLib.FusionCenter

/-- Maps to `obj V` correspond to natural families `A ⊗ X ⟶ X ⊗ V`, given
by tensoring with the identity of `X` and then evaluating. -/
structure Presentation (C : Type*) [Category* C] [MonoidalCategory C] where
  /-- The end representing each family. -/
  obj : C → C
  /-- Its universal family. -/
  ev : ∀ V : C, tensorLeft (obj V) ⟶ tensorRight V
  /-- The representing equivalence. -/
  homEquiv : ∀ A V : C, (A ⟶ obj V) ≃ (tensorLeft A ⟶ tensorRight V)
  /-- How the equivalence acts on morphisms. -/
  homEquiv_app : ∀ {A V : C} (g : A ⟶ obj V) (X : C),
    (homEquiv A V g).app X = (g ▷ X) ≫ (ev V).app X

variable {C : Type*} [Category* C] [MonoidalCategory C] (P : Presentation C)

set_option backward.isDefEq.respectTransparency false

/-- Build a presentation directly from the universal property of the evaluations. -/
def ofBijective (E : C → C) (ev : ∀ V : C, tensorLeft (E V) ⟶ tensorRight V)
    (bij : ∀ V A : C, Function.Bijective (fun f : A ⟶ E V => (tensoringLeft C).map f ≫ ev V)) :
    Presentation C where
  obj := E
  ev := ev
  homEquiv A V := Equiv.ofBijective _ (bij V A)
  homEquiv_app _ _ := rfl

/-- The representing equivalence is natural in its source object. -/
theorem homEquiv_precomp {A B V : C} (f : A ⟶ B) (g : B ⟶ P.obj V) :
    P.homEquiv A V (f ≫ g) = (curriedTensor C).map f ≫ P.homEquiv B V g := by
  ext X
  change (P.homEquiv A V _).app X = (f ▷ X) ≫ (P.homEquiv B V _).app X
  rw [P.homEquiv_app, P.homEquiv_app, comp_whiskerRight, Category.assoc]

/-- Evaluate the universal natural family on the tensor unit. -/
def endCounit (V : C) : P.obj V ⟶ V :=
  (ρ_ _).inv ≫ (P.ev V).app (𝟙_ C) ≫ (λ_ V).hom

/-- Lift a map out of a central object to the underlying end. -/
def endLift {V : C} (Z : Center C) (f : Z.1 ⟶ V) : Z.1 ⟶ P.obj V :=
  (P.homEquiv _ V).symm (centralFamily Z f)

/-- The lift evaluated on any tensor factor is the given central crossing followed by f. -/
theorem endLift_evaluation {V : C} (Z : Center C) (f : Z.1 ⟶ V) (T : C) :
    endLift P Z f ▷ T ≫ (P.ev V).app T = (Z.2.β T).hom ≫ T ◁ f := by
  rw [← P.homEquiv_app]
  exact congrArg (fun p : tensorLeft Z.1 ⟶ tensorRight V => p.app T)
    ((P.homEquiv _ V).apply_symm_apply (centralFamily Z f))

theorem endLift_counit {V : C} (Z : Center C) (f : Z.1 ⟶ V) :
    endLift P Z f ≫ endCounit P V = f := by
  rw [endCounit, rightUnitor_inv_naturality_assoc, ← Category.assoc (endLift P Z f ▷ 𝟙_ C),
    endLift_evaluation, HalfBraiding.β_unit_hom]
  simp

/-- Lifting commutes with precomposition by a morphism of central objects. -/
theorem endLift_natural {V : C} {Z W : Center C} (g : W ⟶ Z) (f : Z.1 ⟶ V) :
    endLift P W (g.f ≫ f) = g.f ≫ endLift P Z f := by
  apply (P.homEquiv _ V).injective
  rw [homEquiv_precomp]
  simp only [endLift, Equiv.apply_symm_apply]
  ext T
  change (W.2.β T).hom ≫ T ◁ (g.f ≫ f) = (g.f ▷ T) ≫ (Z.2.β T).hom ≫ T ◁ f
  rw [g.comm_assoc, whiskerLeft_comp]

/-- The right adjoint's counit induces a canonical comparison to the end. -/
def inductionComparison {I : C ⥤ Center C} (adj : Center.forget C ⊣ I) (V : C) :
    (I.obj V).1 ⟶ P.obj V := endLift P (I.obj V) (adj.counit.app V)

theorem inductionComparison_counit {I : C ⥤ Center C} (adj : Center.forget C ⊣ I) (V : C) :
    inductionComparison P adj V ≫ endCounit P V = adj.counit.app V :=
  endLift_counit P _ _

/-- On every central test object the comparison sends the adjunct of a map to
its canonical lift into the end. -/
theorem adjunct_inductionComparison {I : C ⥤ Center C} (adj : Center.forget C ⊣ I)
    {Z : Center C} {V : C} (f : Z.1 ⟶ V) :
    ((adj.homEquiv Z V) f).f ≫ inductionComparison P adj V = endLift P Z f := by
  rw [inductionComparison, ← endLift_natural]
  exact congrArg (endLift P Z) ((adj.homEquiv Z V).symm_apply_apply f)

end CatLib.CentralEnd
