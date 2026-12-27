/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TwoCategory.Classification.Centre
public import CatLib.TwoCategory.FusionTwo.UnitCondensate

@[expose] public section
open CatLib
/-! # Contexts of invertible bimodules -/

universe w u v₁ u₁

open CategoryTheory Bicategory Limits CatLib.TensorCategory CatLib.TwoCategory

namespace CatLib.HigherCategory.MultifusionClassification

/-- A linear Gray category with a central functor from `E` is a *context of invertible bimodules*
when it has semisimple categories of 2-morphisms, adjoints, duals and fusion units, `E` is
identified with the Müger centre of the endomorphisms of each unit, each unit detects the
endomorphisms of its object and no 2-category of morphisms is zero. -/
structure InvertibleContext (k : Type w) [Field k] {E : Type u₁} [Category.{v₁} E] [Preadditive E]
    [Linear k E] [MonoidalCategory E] [BraidedCategory E] {ι : Type} (X : CentralCat.{w, u} k ι E) :
    Prop where
  /-- The categories of 2-morphisms are finite semisimple. -/
  isFiniteSemisimple (i j : ι) (x y : X.toGrayCat.hom i j) : Linear.IsFiniteSemisimple k (x ⟶ y)
  /-- Every 1-morphism of the 2-categories of morphisms has adjoints. -/
  hasAdjoints {i j : ι} {x y : X.toGrayCat.hom i j} (f : x ⟶ y) : HasBothAdjoints f
  /-- Every object has duals. -/
  hasDuals : X.toGrayCat.HasDuals
  /-- The endomorphisms of each unit form a fusion category. -/
  isFusion (i : ι) : AdmitsFusion k (X.toGrayCat.EndUnit i)
  /-- `E` is identified with the Müger centre of the endomorphisms of each unit. -/
  mugerCenter_eq (i : ι) : (X.central.fn i).Full ∧ (X.central.fn i).Faithful ∧
    (X.central.fn i).essImage = mugerCenter (X.toGrayCat.EndUnit i)
  /-- Each unit detects the endomorphisms of its object. -/
  detectedByUnit (i : ι) :
    (X.toGrayCat.hom i i).DetectedBy fun _ : PUnit.{1} => X.toGrayCat.unit i
  /-- No 2-category of morphisms is zero. -/
  exists_not_isZero (i j : ι) : ∃ x : X.toGrayCat.hom i j, ¬ IsZero (𝟙 x)

end CatLib.HigherCategory.MultifusionClassification
