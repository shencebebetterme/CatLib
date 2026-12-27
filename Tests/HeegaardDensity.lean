/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:44:07 +08:00
-/
import CatLib.ModularFunctor.HeegaardDensity

/-! # Density tests for gluing along high-genus surfaces -/

open CatLib CatLib.ModularFunctor CatLib.FusionCategory CategoryTheory MonoidalCategory
open scoped InnerProductSpace

-- On the two-dimensional sphere even a prescribed complex phase can be realized.
example {z : ℂ} (hz : ‖z‖ ≤ 1) {v : EuclideanSpace ℂ (Fin 2)} (hv : v ≠ 0) :
    ∃ T : EuclideanSpace ℂ (Fin 2) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2),
      ⟪v, T v⟫_ℂ / ⟪v, v⟫_ℂ = z := by
  obtain ⟨w, hw, he⟩ := exists_norm_eq_inner_div (by simp) hv hz
  obtain ⟨T, ht⟩ := exists_linearIsometry_apply hv hw
  exact ⟨T, by rw [ht, he]⟩

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    [Nontrivial (SimpleClass C)] (U : MonoidalUnitaryStructure C) (hU : U.IsPositiveDefinite)
local notation "V" g => (𝟙_ C ⟶ surfaceObject (C := C) ℂ g [])

/-- Allow all operators to verify that the density hypothesis can be met
for the actual block spaces. -/
example (g : ℕ) : ProjectivelyDenseGluings U hU g (fun f : Module.End ℂ (V g) => f) := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  let : NormedAddCommGroup (V g) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℂ _ _ _ _
      (U.homCore hU (𝟙_ C) (surfaceObject ℂ g []))
  let : InnerProductSpace ℂ (V g) :=
    InnerProductSpace.ofCore (U.homCore hU (𝟙_ C) (surfaceObject ℂ g [])).toCore
  intro T
  apply subset_closure
  exact ⟨1, norm_one, T.toLinearMap, fun x => (one_smul ℂ (T x)).symm⟩

#print axioms exists_linearIsometry_apply
#print axioms card_le_finrank_surfaceObject
#print axioms closure_norm_heegaardValue
#print axioms closure_norm_heegaardValue_of_projective
