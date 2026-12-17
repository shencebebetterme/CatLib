/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:37:12 +08:00
-/
module

public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.CategoryTheory.Abelian.Projective.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-! # Right exactness of projective representable functors -/

@[expose] public section
namespace CatLib
open CategoryTheory Limits Opposite
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

/-- For a projective object `X` the linear functor `Hom(X,-)` preserves
finite colimits. Exactness and surjectivity follow by projective lifting. -/
theorem linearCoyoneda_preservesFiniteColimits_of_projective (k : Type*) [Field k]
    {P : Type*} [Category* P] [Abelian P] [Linear k P] (X : P) [Projective X] :
    PreservesFiniteColimits ((linearCoyoneda k P).obj (op X)) := by
  let F := (linearCoyoneda k P).obj (op X)
  apply ((Functor.preservesFiniteColimits_tfae F).out 1 4).mp
  intro S hs
  let := hs.epi_g
  constructor
  · apply (ShortComplex.moduleCat_exact_iff_ker_sub_range _).2
    intro a z
    exact ⟨hs.exact.liftFromProjective a z, hs.exact.liftFromProjective_comp _ _⟩
  · apply (ModuleCat.epi_iff_surjective _).2
    intro a
    exact ⟨Projective.factorThru a S.g, Projective.factorThru_comp _ _⟩

end CatLib
