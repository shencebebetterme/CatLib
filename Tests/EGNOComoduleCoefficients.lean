/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:09:05 +08:00
-/
import CatLib.HopfAlgebra.ComoduleCoefficients

open CatLib CategoryTheory CategoryTheory.Limits
open scoped ModuleCat Classical

noncomputable section
attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : Type*} [Field k] {C : Type*} [AddCommGroup C] [Module k C] [Coalgebra k C]

example (X Y : FiniteRightComodule k C)
    (h : finiteRational.coefficientSpace _ X ≤ finiteRational.coefficientSpace _ Y) :
    ∃ n : ℕ, IsSubquotientOf X (⨁ fun _ : Fin n => Y) :=
  finiteRational.subquotient_of_coefficients _ X Y h

example {D : Type*} [Category* D] [Abelian D] (F : D ⥤ FiniteRightComodule k C) [F.Additive]
    (h : ∀ a : WithConv (C →ₗ[k] k), (∀ Z : D, ∀ x : (F.obj Z).obj, a • x = 0) → a = 0) :
    IsDominant F :=
  finiteRational.dominant_of_separates _ F h

#print axioms finiteRational.subquotient_of_annihilator
#print axioms finiteRational.subquotient_of_coefficients
#print axioms finiteRational.dominant_of_coefficients
#print axioms finiteRational.dominant_of_separates
