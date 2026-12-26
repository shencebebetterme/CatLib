/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.HigherCategory.HomotopyPullback.Laws
public import CatLib.HigherCategory.NerveEquivalence
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.CategoryTheory.CodiscreteCategory
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.CategoryTheory.Products.Basic

@[expose] public section
/-! # The map from a simplicial set to its path components -/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

namespace HigherCat

variable {K L : SSet.{u}} {S : Type u}

/-- The constant chain at an object, as a map from the point to the nerve. -/
def nerveConstPoint {C : Type u} [SmallCategory C] (X : C) : 𝟙_ SSet.{u} ⟶ nerve C where
  app k := ↾fun _ => (Functor.const _).obj X
  naturality k k' θ := by
    ext x
    rfl

/-- The nerve of a category with a terminal object is weakly contractible. -/
theorem isWeakEquivalence_toUnit_nerve {C : Type u} [SmallCategory C] {X : C}
    (hX : IsTerminal X) : IsWeakEquivalence (toUnit (nerve C)) := by
  refine isWeakEquivalence_of_homotopyInverse _ (nerveConstPoint X) ?_
    (congrArg HomotopyClass.mk (toUnit_unique _ _))
  have e : toUnit (nerve C) ≫ nerveConstPoint X = nerveMap ((Functor.const C).obj X) := by
    ext k c
    rfl
  rw [e, ← nerveMap_id]
  exact (homotopyClass_nerveMap_eq
    ({ app := fun c => hX.from c, naturality := fun _ _ _ => hX.hom_ext _ _ } :
      𝟭 C ⟶ (Functor.const C).obj X)).symm

end HigherCat
