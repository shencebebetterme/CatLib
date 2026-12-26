/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
public import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
public import Mathlib.CategoryTheory.Subfunctor.Image

@[expose] public section
/-! # Left fibrations and the spaces of maps over a simplicial set -/

namespace SSet

universe u

open CategoryTheory Simplicial MonoidalCategory

/-- The left horn inclusions `Λ[n, i] ⟶ Δ[n]`, `0 ≤ i < n`. These are the inner horn inclusions of
Mathlib and the inclusions of the horns `Λ[n, 0]` (`SSet.leftHornInclusions_eq_sup`).
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, §1.2, unnumbered.
Catalogue: ht-def-left-fibration. -/
inductive leftHornInclusions : MorphismProperty SSet.{u} where
  | intro {n : ℕ} (i : Fin (n + 2)) (hn : i < Fin.last (n + 1)) :
    leftHornInclusions Λ[n + 1, i].ι

/-- Left fibrations: right lifting property against the left horn inclusions. These are the inner
fibrations of Mathlib that also lift against the horns `Λ[n, 0]`
(`SSet.leftFibrations_iff_innerFibrations`).
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, §1.2, unnumbered.
Catalogue: ht-def-left-fibration.

See more: lurie-htt p.71 -/
def leftFibrations : MorphismProperty SSet.{u} := leftHornInclusions.rlp

variable {C : SSet.{u}}

end SSet
