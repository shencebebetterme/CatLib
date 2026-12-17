/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:11:26 +08:00
-/
import CatLib.CategoryTheory.Abelian.KrullSchmidt

/-! # EGNO 1.5.7 in an arbitrary abelian category -/

open CategoryTheory Limits CatLib
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [Abelian C] {X : C}

example (h : HasFiniteLength X) (ind : Indecomposable X) :
    IsLocalRing (End X) := h.isLocalRing_end ind

example (h : HasFiniteLength X) {m n : ℕ} {V : Fin m → C} {W : Fin n → C}
    (e : X ≅ ⨁ V) (f : X ≅ ⨁ W)
    (hV : ∀ i, Indecomposable (V i)) (hW : ∀ j, Indecomposable (W j)) :
    ∃ σ : Fin m ≃ Fin n, ∀ i, Nonempty (V i ≅ W (σ i)) :=
  h.indecomposable_decomposition_unique e f hV hW

#print axioms HasFiniteLength.of_mono
#print axioms HasFiniteLength.isIso_of_epi
#print axioms HasFiniteLength.isUnit_or_isNilpotent
#print axioms HasFiniteLength.isLocalRing_end
#print axioms KrullSchmidt.uniqueness
#print axioms HasFiniteLength.exists_indecomposable_decomposition
#print axioms HasFiniteLength.indecomposable_decomposition_unique
