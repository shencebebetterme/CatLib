/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.Models.GradedHilbert.Banach
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-! # A matrix realization of a unitary tensor category

The model is a finite semisimple C*-category: its morphism spaces are the
full products of complex matrix blocks, with conjugate transpose and the max
operator norm. The tensor operation must preserve adjoints and the associator
and both unit isomorphisms must be unitary. A complex linear strong monoidal
equivalence identifies the given category with this model.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace CatLib.GradedHilbert

/-- A unitary tensor model with explicit finite-dimensional Hilbert spaces
of multiplicities. Rigidity and the fusion property can be supplied by the
target fusion category through the strong monoidal equivalence. -/
structure UnitaryModel (C : Type*) [Category C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] where
  Label : Type
  finiteLabel : Finite Label
  monoidal : MonoidalCategory (GradedHilbert Label)
  equivalence : GradedHilbert Label ≌ C
  additive : equivalence.functor.Additive
  linear : equivalence.functor.Linear ℂ
  strongMonoidal : letI := monoidal; equivalence.functor.Monoidal
  tensor_dagger : letI := monoidal
    ∀ {X Y X' Y' : GradedHilbert Label} (f : X ⟶ X') (g : Y ⟶ Y'),
      dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g
  associator_dagger : letI := monoidal
    ∀ X Y Z : GradedHilbert Label, dagger (α_ X Y Z).hom = (α_ X Y Z).inv
  leftUnitor_dagger : letI := monoidal
    ∀ X : GradedHilbert Label, dagger (λ_ X).hom = (λ_ X).inv
  rightUnitor_dagger : letI := monoidal
    ∀ X : GradedHilbert Label, dagger (ρ_ X).hom = (ρ_ X).inv

end CatLib.GradedHilbert
