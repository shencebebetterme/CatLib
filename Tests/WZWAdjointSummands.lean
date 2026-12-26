/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:43:28 +08:00
-/
import CatLib.Modular.WZW.AdjointMultiplicity

/-! # A unique outer summand in adjoint products -/

open CatLib CatLib.WZW DynkinType CategoryTheory MonoidalCategory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

example {k : ℕ} (hk : 2 ≤ k) (a : Weight E₈ k) (ha : E₈.level a.val = k) :
    ∃ n : ℕ, ∃ W : Fin n → E₈.TypeOneModules k,
      Nonempty (a.integrableModule ⊗ (TypeE8.adjoint hk).integrableModule ≅ ⨁ W) ∧
      ∃ i, ∀ j, j ≠ i → Simple (W j) := by
  obtain ⟨n,W,e,i,_,_,h⟩ := TypeE8.adjoint_summands hk a ha
  refine ⟨n,W,e,i,?_⟩
  intro j hj
  obtain ⟨c,⟨u⟩⟩ := h j hj
  have := c.simple_closed (le_trans (by decide) hk)
  exact Simple.of_iso u

example : E₈.level (TypeE8.adjoint (k := 2) le_rfl).adjointSum.val = 4 :=
  (TypeE8.adjoint (k := 2) le_rfl).adjointSum_level (TypeE8.adjoint_level _)

#print axioms DynkinType.BoundedAbove.highest_level
#print axioms Weight.adjoint_top_degree
#print axioms Weight.product_top_line
#print axioms Weight.adjoint_outer_mono
#print axioms Weight.second_subquotient_of_highest
#print axioms TypeE8.adjoint_summands
#print axioms TypeE8.adjoint_multiplicity
