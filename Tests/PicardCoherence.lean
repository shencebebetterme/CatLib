/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:16:28 +08:00
-/
import CatLib.FusionCategory.Grading.PicardCoherence

/-! # From the obstruction on the center to actual balanced products -/

open CategoryTheory CatLib CatLib.PicardMultiplication
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G]
    {C : Type (u+1)} [Category.{u} C] [FusionCategory k C] (P : PicardMultiplication k G C)

example (g h l : G) :
    ∃ (J : BimoduleCategoryEquivalence C C (P.piece (g*(h*l))).carrier
        (P.piece (g*(h*l))).carrier)
      (a : P.tripleLeft g h l ⋙ J.functor.toFunctor ≅ P.tripleRight g h l),
      BalancedBifunctor.IsReassociation (P.product g h).outer
        ((P.productTo (mul_assoc g h l)).outer.postcompose J.functor)
        (P.product h l).outer (P.product g (h*l)).outer a :=
  P.hasTripleComparisons g h l

variable [CharZero k]

example (h : P.obstruction₃ = 0) :
    ∃ Q : PicardMultiplication k G C, Q.piece = P.piece ∧
      ∃ a : Q.Reassociation, Q.CompatibleReassociation a := by
  obtain ⟨t,a,ha⟩ := P.obstruction₃_eq_zero_iff_reassociation.mp h
  exact ⟨P.realizing t,rfl,a,ha⟩

example (Q : PicardMultiplication k G C) (e : Q.classOf = P.classOf)
    {a : Q.Reassociation} (ha : Q.CompatibleReassociation a) : P.obstruction₃ = 0 :=
  P.obstruction₃_eq_zero_iff_products.mpr ⟨Q,e,a,ha⟩

#print axioms BimoduleTensorProduct.exists_triple_equivalence
#print axioms PicardMultiplication.hasTripleComparisons
#print axioms RealizesComparisons.associative_iff_compatible
#print axioms PicardMultiplication.obstruction₃_eq_zero_iff_reassociation
#print axioms PicardMultiplication.obstruction₃_eq_zero_congr
#print axioms PicardMultiplication.obstruction₃_eq_zero_iff_products
