/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:30:50 +08:00
-/
import CatLib.HopfAlgebra.TaftWilson
import CatLib.HopfAlgebra.BasicDual

/-! The two universes are independent, and the coalgebra can be infinite dimensional. -/

open CatLib CatLib.GrouplikeExtension CatLib.TaftWilson Coalgebra
open scoped DirectSum

variable {k C : Type*} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]

noncomputable example (h : IsPointedCoalgebra k C) :
    FirstLayer k C ≃ₗ[k] ⨁ p : GroupLike k C × GroupLike k C, Parameters p.1 p.2 :=
  layerEquiv h

example (h : IsPointedCoalgebra k C) (hn : ¬ IsCosemisimpleCoalgebra k C) :
    ∃ (g h : GroupLike k C) (x : C), IsSkewPrimitiveElem k g.val h.val x ∧
      x ∉ k ∙ (g.val - h.val) :=
  exists_nontrivial_skewPrimitive h hn

#print axioms groupLikeDelta_apply
#print axioms groupLike_mem_coradical_zero
#print axioms skewPrimitive_mem_coradical_one
#print axioms IsPointedCoalgebra.commutative_mod_jacobson
#print axioms isPointedCoalgebra_iff_commutative_mod_jacobson
#print axioms coradical_one_eq_span
#print axioms layerEquiv
#print axioms directSumMap_layerEquiv
#print axioms exists_nontrivial_skewPrimitive
