/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:27:22 +08:00
-/
import CatLib.HopfAlgebra.Generation.Pointed

/-! EGNO 5.11.9 for a pointed Hopf algebra, with no characteristic or dimension bound. -/

open CatLib CategoryTheory Coalgebra
attribute [local instance] Abelian.hasFiniteBiproducts

universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]

example (hp : IsPointedCoalgebra k H) :
    Algebra.adjoin k {x : H | IsGroupLikeElem k x ∨
      ∃ g h : GroupLike k H, IsSkewPrimitiveElem k g.val h.val x} = ⊤ ↔
    TensorGeneratedBy (fun X : FiniteRightComodule k H =>
      ∃ s : ObjectCompositionSeries X, s.length = 2) :=
  FiniteRightComodule.pointed_generation_iff hp

#print axioms FiniteRightComodule.coefficientSpace_tensor
#print axioms FiniteRightComodule.coefficientSpace_unit
#print axioms FiniteRightComodule.coefficients_words
#print axioms FiniteRightComodule.tensorGeneratedBy_iff_adjoin
#print axioms FiniteRightComodule.pointed_generation_iff
