/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TwoCategory.WittBimodule.WittEquivalence
public import CatLib.TwoCategory.ContextEquivalence
public import CatLib.TwoCategory.WittContextUnits

@[expose] public section
/-!
# Witt contexts are contexts of invertible bimodules

A linear Gray category with a central functor from super vector spaces is a Witt context exactly
when it is a context of invertible bimodules without zero morphisms: the condition on centralisers
and the dominance of the composites say the same.

## Main definitions

* `CatLib.HigherCategory.MultifusionClassification.InvertibleContext.toWittContext`: contexts of invertible bimodules
  without zero morphisms are Witt contexts.

## Main results

* `CatLib.HigherCategory.MultifusionClassification.InvertibleContext.isWittEquivalence`: their morphisms that are not zero
  are Witt equivalences.
* `CatLib.TwoCategory.WittContext.invertibleContext`: Witt contexts are contexts of invertible bimodules.
* `CatLib.TwoCategory.WittContext.isWeakEquivalence`: their morphisms are weak equivalences.
-/

universe w u v₁ u₁

open CategoryTheory CatLib.TensorCategory CatLib.HigherCategory.MultifusionClassification

/-- The morphisms of a context of invertible bimodules that are not zero are Witt equivalences. -/
theorem CatLib.HigherCategory.MultifusionClassification.InvertibleContext.isWittEquivalence {k : Type w} [Field k]
    {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
    [BraidedCategory E] {X : CatLib.TwoCategory.CentralCat.{w, u} k ι E} (h : InvertibleContext k X)
    {i j : ι} {x : X.toGrayCat.hom i j} (hx : ¬ Limits.IsZero (𝟙 x)) : X.IsWittEquivalence x :=
  ⟨h.isNondegenerateOver i, h.isNondegenerateOver j, h.isWittEquivalenceOver x hx⟩

/-- A context of invertible bimodules without zero morphisms, as a Witt context. -/
abbrev CatLib.HigherCategory.MultifusionClassification.InvertibleContext.toWittContext {k : Type w} [Field k] {n : ℕ}
    {X : CatLib.TwoCategory.CentralCat.{w, u} k (Fin (n + 1)) (VecG.superVec k)} (h : InvertibleContext k X)
    (h0 : ∀ {i j : Fin (n + 1)} (x : X.toGrayCat.hom i j), ¬ Limits.IsZero (𝟙 x)) :
    CatLib.TwoCategory.WittContext.{w, u} k n :=
  ⟨X, WittInvertible.generates_unit h, fun i j => ⟨⟨(h.exists_not_isZero i j).choose⟩, fun x y =>
    ⟨h.isWittEquivalence (h0 x), h.isFiniteSemisimple i j x y, h.hasAdjoints⟩⟩, h.hasDuals⟩

/-- A Witt context is a context of invertible bimodules. -/
theorem CatLib.TwoCategory.WittContext.invertibleContext {k : Type w} [Field k] {n : ℕ}
    (X : CatLib.TwoCategory.WittContext.{w, u} k n) : InvertibleContext k X.1 where
  isFiniteSemisimple i j x y := ((X.2.2.1 i j).2 x y).2.1
  hasAdjoints {i j x y} f := ((X.2.2.1 i j).2 x y).2.2 f
  hasDuals := X.2.2.2
  isFusion := isFusion X
  mugerCenter_eq := mugerCenter_eq X
  detectedByUnit i := WittInvertible.detectedBy_of_generates (X.2.1 i)
  exists_not_isZero := exists_not_isZero X

/-- The morphisms of Witt contexts are weak equivalences of linear Gray categories. -/
theorem CatLib.TwoCategory.WittContext.isWeakEquivalence {k : Type w} [Field k] {n : ℕ}
    {X Y : CatLib.TwoCategory.WittContext.{w, u} k n} (Φ : X ⟶ Y) :
    CatLib.TwoCategory.LinearGrayCat.Functor.IsWeakEquivalence Φ.1.functor :=
  ((invertibleContext X).isWeakEquivalence_iff (invertibleContext Y) Φ.1.functor).2 Φ.2
