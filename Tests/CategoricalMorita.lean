import results.CategoricalMoritaTheory

open CategoryTheory MonoidalCategory MonoidalLeftAction CatLib
open scoped MonoidalLeftAction
noncomputable section

variable (C M : Type*) [Category* C] [MonoidalCategory C] [Category* M] [MonoidalLeftAction C M]

example (m : M) (X : C) :
    ((ModuleFunctor.regularEquivalence C M).inverse.obj m).toFunctor.obj X = X ⊙ₗ m := rfl

example {F G : ModuleFunctor C C M} (a : F ⟶ G) :
    (ModuleFunctor.regularEquivalence C M).functor.map a = a.hom.app (𝟙_ C) := rfl

example (F : ModuleFunctor C C M) (X : C) : X ⊙ₗ F.toFunctor.obj (𝟙_ C) ≅ F.toFunctor.obj X :=
  (ModuleFunctor.forget.mapIso (ModuleFunctor.regularComparison F)).app X

#print axioms CatLib.ModuleFunctor.regularEquivalence
