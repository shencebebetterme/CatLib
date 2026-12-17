/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:33:44 +08:00
-/
import CatLib.FusionCategory.Grading.ProductGauge

/-! # Associative products on given bimodules -/

open CategoryTheory CatLib PicardMultiplication
open scoped Classical
noncomputable section
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G]
    {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]
    (P : PicardMultiplication k G B) (m n : P.AssociativeProducts)

example : P.obstruction₃ = 0 ↔ Nonempty P.AssociativeProducts :=
  P.obstruction₃_eq_zero_iff_associativeProducts

example : m.classOf = n.classOf ↔
    Nonempty ((P.withProducts m.val).ProductIso (P.withProducts n.val)) :=
  m.classOf_eq_iff_productIso n

example : m.classification m.classOf = 0 := m.classification_self
example (v : P.obstruction₃ = 0) :
    AddTorsor (groupCohomology (twistedCoefficients
      (BraidedAutEquivClass.invertibleCoefficients P.liftedClass_multiplicative.centerHom)) 2)
      (AssociativeProducts.Classes P) := AssociativeProducts.torsor v

#print axioms PicardMultiplication.RealizesComparisons.unique
#print axioms PicardMultiplication.obstruction₃_eq_zero_iff_associativeProducts
#print axioms AssociativeProducts.coherent_surjective
#print axioms AssociativeProducts.liftEquiv
#print axioms AssociativeProducts.classOf_eq_iff_productIso
#print axioms AssociativeProducts.classification
#print axioms AssociativeProducts.classification_self
#print axioms AssociativeProducts.torsor
#print axioms AssociativeProducts.vadd_mk
