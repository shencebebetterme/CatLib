/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.HigherCategory.SimplicialSet.MinimalProduct
public import CatLib.AlgebraicTopology.Realization.SerreFibration

@[expose] public section

/-!
# Realisations of minimal fibrations

A minimal fibration pulls back to a product over every simplex, so its realisation is a Serre
fibration.

## Main results

* `SSet.isSerreFibration_toTop_map`: the Serre fibration.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

namespace SSet

variable {E B : SSet.{u}} {p : E ⟶ B}

/-- The realisation of a minimal fibration is a Serre fibration. -/
theorem isSerreFibration_toTop_map (hp : IsMinimalKanFibration p) :
    ContinuousMap.IsSerreFibration (SSet.toTop.map p).hom := by
  refine isSerreFibration_toTop_map_of_trivial p fun n σ => ?_
  obtain ⟨ρ, hρ, -⟩ := hp.exists_isPullback_prod (yonedaEquiv.symm σ)
  exact ⟨_, (β_ _ Δ[n]).hom ≫ ρ,
    hρ.of_iso (β_ _ Δ[n]).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp)⟩

end SSet
