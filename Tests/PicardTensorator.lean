/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:21:53 +08:00
-/
import CatLib.FusionCategory.Grading.PicardTensorator

/-! # Testing the unrestricted balanced tensorator criterion -/

open CategoryTheory CatLib PicardMultiplication
universe u
variable {k G : Type u} [Field k] [Group G] {B : Type (u+1)} [Category.{u} B]
    [FusionCategory k B] (P : PicardMultiplication k G B)

noncomputable example : (G → G → kˣ) ≃ P.BalancedTensorator := BalancedTensorator.equiv P

example (J : P.BalancedTensorator) : ∃! q, BalancedTensorator.scalar P q = J :=
  J.existsUnique_scalar

noncomputable example (J : P.BalancedTensorator) : P.products.total ≅ P.products.total :=
  J.totalIso

example (a b : P.CoherentReassociation) :
    a.classOf = b.classOf ↔ ∃ J : P.BalancedTensorator, J.Intertwines a.val b.val :=
  a.classOf_eq_iff_balanced b

example (a b : P.CoherentReassociation) :
    a.classification b.classOf = 0 ↔ ∃ J : P.BalancedTensorator, J.Intertwines a.val b.val := by
  rw [← a.classOf_eq_iff_balanced b, ← a.classification_self, Equiv.apply_eq_iff_eq, eq_comm]

#print axioms BimoduleTensorProduct.end_scalar
#print axioms BimoduleTensorProduct.aut_scalar
#print axioms PicardMultiplication.BalancedTensorator.equiv
#print axioms PicardMultiplication.BalancedTensorator.totalIso
#print axioms PicardMultiplication.CoherentReassociation.classOf_eq_iff_balanced
