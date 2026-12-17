/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:21:08 +08:00
-/
import CatLib.FusionCategory.Grading.PicardRepresentatives

/-! # Class-level input for the third obstruction -/

open CatLib CategoryTheory InvertibleBimoduleClass
universe u
variable {k G : Type u} [Field k] [Group G]
    {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    (c : G → InvertibleBimoduleClass.{u+1,u} k C C)
    (h₁ : c 1 = regular k C) (t : IsMultiplicative c)

example : ∃ P : PicardMultiplication k G C, P.classOf = c :=
  t.exists_picardMultiplication h₁

variable [IsAlgClosed k] [CharZero k]

example (z : t.onLift.obstruction₃ = 0) :
    ∃ P : PicardMultiplication k G C, P.classOf = c ∧
      ∃ a : P.Reassociation, P.CompatibleReassociation a :=
  (t.obstruction₃_eq_zero_iff_products h₁).mp z

example (P : PicardMultiplication k G C) (h : P.classOf = c)
    (a : P.Reassociation) (r : P.CompatibleReassociation a) : t.onLift.obstruction₃ = 0 :=
  t.obstruction₃_eq_zero_of_reassociation P h r

#print axioms isProduct_of_iff
#print axioms isMultiplicative_of_iff
#print axioms exists_representatives_at_one
#print axioms IsMultiplicative.exists_products_on
#print axioms exists_picardMultiplication_iff
#print axioms IsMultiplicative.obstruction₃_eq_zero_iff_products
#print axioms IsMultiplicative.obstruction₃_eq_zero_iff_products_on
