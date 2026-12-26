/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Right
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
public import Mathlib.CategoryTheory.Limits.Preserves.Ulift

@[expose] public section
/-! # Right anodyne maps by the small object argument -/

open CategoryTheory Simplicial Limits Opposite MorphismProperty

universe u

namespace SSet

attribute [local instance] Cardinal.fact_isRegular_aleph0
  Cardinal.orderBotAleph0OrdToType

/-- A standard simplex in a larger universe. -/
def stdSimplexUliftIso (n : ℕ) :
    uliftFunctor.{u, 0}.obj (Δ[n] : SSet.{0}) ≅ (Δ[n] : SSet.{u}) :=
  NatIso.ofComponents fun _ ↦ Equiv.toIso
    (Equiv.ulift.trans (stdSimplex.objEquiv.trans stdSimplex.objEquiv.symm))

/-- A horn in a larger universe. -/
def hornUliftIso {n : ℕ} (i : Fin (n + 1)) :
    uliftFunctor.{u, 0}.obj (Λ[n, i] : SSet.{0}) ≅ (Λ[n, i] : SSet.{u}) :=
  NatIso.ofComponents fun m ↦ Equiv.toIso
    { toFun x := ⟨(stdSimplexUliftIso n).hom.app m ⟨x.down.1⟩, x.down.2⟩
      invFun x := ⟨⟨((stdSimplexUliftIso n).inv.app m x.1).down, x.2⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl }

end SSet
