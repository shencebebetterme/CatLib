/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:31:03 +08:00
-/
import CatLib.TensorCategory.TensorOfQuotients

/-! EGNO 4.12.6. Quotients of a tensor product filtration. -/

open CatLib CategoryTheory MonoidalCategory

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [RigidCategory C]
    [MonoidalPreadditive C] {A X U B Y V Z : C}
    {i : A ⟶ X} {p : X ⟶ U} {j : B ⟶ Y} {q : Y ⟶ V}
    {w : i ≫ p = 0} {w' : j ≫ q = 0}
    (s : (ShortComplex.mk i p w).ShortExact) (t : (ShortComplex.mk j q w').ShortExact)
include s t

example (f : X ⊗ Y ⟶ Z) (hi : i ▷ Y ≫ f = 0) (hj : X ◁ j ≫ f = 0) :
    ∃ g : U ⊗ V ⟶ Z, (p ⊗ₘ q) ≫ g = f :=
  tensor_quotient_desc s t f hi hj

example (f : X ⊗ Y ⟶ Z) [Epi f] (hi : i ▷ Y ≫ f = 0) (hj : X ◁ j ≫ f = 0) :
    ∃ g : U ⊗ V ⟶ Z, Epi g ∧ (p ⊗ₘ q) ≫ g = f := by
  obtain ⟨g, h⟩ := tensor_quotient_desc s t f hi hj
  exact ⟨g, epi_of_epi_fac h, h⟩

#print axioms tensor_quotient_epi
#print axioms tensor_quotient_desc
#print axioms tensor_quotient_desc_unique
