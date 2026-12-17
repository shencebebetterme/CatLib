/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:41:42 +08:00
-/
import CatLib.FusionCategory.Grading.ExtensionObstructions

/-! # The two obstruction tests starting with bimodule classes -/

noncomputable section
open CategoryTheory CatLib InvertibleBimoduleClass PicardMultiplication
open scoped Classical
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G]
    {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]
    {c : G → InvertibleBimoduleClass.{u+1,u} k B B}
    (t : IsMultiplicative c) (h₁ : c 1 = regular k B)

example : t.onLift.obstruction₃ = 0 ↔ Nonempty (AssociativeProducts.Classes (t.presentation h₁)) :=
  t.obstruction₃_eq_zero_iff_classes h₁

example : Nonempty (Extension c) ↔ ∃ x : AssociativeProducts.Classes (t.presentation h₁),
    AssociativeProducts.obstruction₄ x = 0 :=
  t.extension_iff h₁

example (P : PicardMultiplication k G B) (e : P.classOf = c) :
    Nonempty (Extension c) ↔
      ∃ x : AssociativeProducts.Classes P, AssociativeProducts.obstruction₄ x = 0 :=
  Extension.nonempty_iff_zero_locus P e

variable [Finite G] (x : AssociativeProducts.Classes (t.presentation h₁))
    (v : AssociativeProducts.obstruction₄ x = 0)

example : (t.extension h₁ x v).products.classOf = c := (t.extension h₁ x v).represents
example : FusionCategory k (t.extension h₁ x v).system.Total := inferInstance
example : (t.extension h₁ x v).system.grading.IsFaithful := (t.extension h₁ x v).system.faithful
example : (t.extension h₁ x v).marking.functor.Monoidal := inferInstance

#print axioms PicardMultiplication.obstruction₃_eq_zero_iff_classes
#print axioms Extension.nonempty_iff_zero_locus
#print axioms IsMultiplicative.obstruction₃_eq_zero_iff_classes
#print axioms IsMultiplicative.extension_iff
#print axioms IsMultiplicative.extension
