/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing
/-
Adjoints of the 1-morphisms of a base change of a multifusion 2-category.
-/
public import CatLib.TwoCategory.Classification.BaseChange.Cone
public import CatLib.TwoCategory.Classification.Centre.Dual
public import CatLib.TwoCategory.Classification.Centre.Universal
public import CatLib.TwoCategory.Reduction.RetractAdjoint

@[expose] public section
open CatLib
/-!
# Adjoints in a base change

The 1-morphisms between values of a base change are retracts of multiples of values.  Values of
1-morphisms with adjoints have adjoints, and so have the actions of objects with duals.

## Main results

* `CatLib.HigherCategory.MultifusionClassification.hasAdjoints_centralAct`: the actions have adjoints.
* `CatLib.HigherCategory.MultifusionClassification.IsBaseChange.hasAdjoints`: the 1-morphisms between
  values of a base change of a multifusion 2-category to super vector spaces have adjoints.
-/

universe w u v₁ u₁

open CategoryTheory MonoidalCategory CatLib.TwoCategory CatLib.TensorCategory

namespace CatLib.HigherCategory.MultifusionClassification

section

variable {k : Type w} [Field k] {ι : Type} {i j : ι}

/-- An exact pairing of endomorphisms of a unit is an adjunction. -/
theorem nonempty_adjunction_of_exactPairing {D : LinearGrayCat.{w, u} k ι} (z z' : D.EndUnit i)
    [p : ExactPairing z z'] : Nonempty (Bicategory.Adjunction z z') :=
  ⟨{ unit := p.coevaluation'
     counit := p.evaluation'
     left_triangle := by
       simpa [Bicategory.leftZigzag, bicategoricalComp] using p.evaluation_coevaluation'
     right_triangle := by
       simpa [Bicategory.rightZigzag, bicategoricalComp] using p.coevaluation_evaluation' }⟩

/-- The action of an object with duals on an object has adjoints. -/
theorem hasAdjoints_centralAct {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E]
    [MonoidalCategory E] [BraidedCategory E] [RigidCategory E] (X : CentralCat.{w, u} k ι E)
    (x : X.toGrayCat.hom i j) (e : E) : Bicategory.HasAdjoints ((centralAct X x).obj e) := by
  let _ := CatLib.mapExactPairing (X.central.fn i) e eᘁ
  let _ := CatLib.mapExactPairing (X.central.fn i) (ᘁe) e
  obtain ⟨a⟩ := nonempty_adjunction_of_exactPairing ((X.central.fn i).obj e)
    ((X.central.fn i).obj eᘁ)
  obtain ⟨b⟩ := nonempty_adjunction_of_exactPairing ((X.central.fn i).obj (ᘁe))
    ((X.central.fn i).obj e)
  exact ⟨⟨_, ⟨actRightAdj x a⟩⟩, _, ⟨actRightAdj x b⟩⟩

end

variable {k : Type u} [Field k] {E : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [SymmetricCategory E] (t : SuperFiberFunctor k E)
  {X : CentralCat.{u, u} k (Fin 1) E} {Y : CentralCat.{u, u} k (Fin 1) (SuperVec k).1}

/-- The 1-morphisms between values of a base change of a multifusion 2-category to super vector
spaces have adjoints. -/
theorem IsBaseChange.hasAdjoints (hX : X.toGrayCat.IsMultifusion)
    {Φ : X ⟶ restricted t.functor Y} (hΦ : IsBaseChange Φ)
    (hY : ∀ x y : Y.toGrayCat.hom 0 0, IsIdempotentComplete (x ⟶ y)) {x y : X.toGrayCat.hom 0 0}
    (h : (Φ.functor.obj 0 0 x : Y.toGrayCat.hom 0 0) ⟶ Φ.functor.obj 0 0 y) :
    Bicategory.HasAdjoints h := by
  have : AdmitsFusion k (SuperVec k).1 := VecG.isFusion
  let _ : RigidCategory (SuperVec k).1 := AdmitsMultitensor.rigidCategory k (SuperVec k).1
  obtain ⟨f, s, ⟨r⟩⟩ := hΦ.exists_retract h
  have := hY (Φ.functor.obj 0 0 y) (Φ.functor.obj 0 0 x)
  obtain ⟨⟨g, ⟨a⟩⟩, g', ⟨a'⟩⟩ := hX.isFiniteSemisimpleTwoCategory.hasAdjoints f
  exact Bicategory.HasAdjoints.of_retract (Bicategory.HasAdjoints.comp
    ⟨⟨_, ⟨mapAdjunction (Φ.functor.fn 0 0) a⟩⟩, _, ⟨mapAdjunction (Φ.functor.fn 0 0) a'⟩⟩
    (hasAdjoints_centralAct Y _ s)) r

end CatLib.HigherCategory.MultifusionClassification
