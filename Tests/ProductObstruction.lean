/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:39:32 +08:00
-/
import CatLib.FusionCategory.Grading.ProductObstruction

/-! # Computing the fourth obstruction on the product torsor -/

open CategoryTheory CatLib PicardMultiplication
open scoped Classical
noncomputable section
universe u
variable {k G : Type u} [Field k] [Group G]
    {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]
    {P Q : PicardMultiplication k G B} (j : P.ProductIso Q) (w : Q.HasReassociation)

example : j.total.Faithful := inferInstance
example : j.total.Linear k := inferInstance
example : P.obstruction₄ (j.hasReassociation w) = Q.obstruction₄ w :=
  j.obstruction₄_congr _ w

variable [IsAlgClosed k] [CharZero k] (m : P.AssociativeProducts)
    (x : AssociativeProducts.Classes P) (v : AssociativeProducts.obstruction₄ x = 0)

example : AssociativeProducts.obstruction₄ m.classOf = 0 ↔
    Nonempty (P.withProducts m.val).CoherentReassociation := m.obstruction₄_eq_zero_iff
example : InvertibleBimoduleClass.Extension P.classOf := AssociativeProducts.extension x v
example [Finite G] : (AssociativeProducts.extension x v).system.grading.IsFaithful :=
  (AssociativeProducts.extension x v).system.faithful

#print axioms TensorReassociation.Comparison.ofOplax
#print axioms ProductIso.comparison
#print axioms ProductIso.obstruction₄_eq
#print axioms ProductIso.obstruction₄_congr
#print axioms AssociativeProducts.obstruction₄
#print axioms AssociativeProducts.obstruction₄_eq_zero_iff
#print axioms AssociativeProducts.extension
#print axioms AssociativeProducts.associatorTorsor
