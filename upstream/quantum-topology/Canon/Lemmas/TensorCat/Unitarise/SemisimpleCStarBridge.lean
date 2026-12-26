/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Lemmas.TensorCat.Unitarise.SemisimpleCStarSchur
public import Canon.TensorCat.Unitary.CStarTensor

@[expose] public section
/-! # Semisimple C*-categories in the toolkit -/

universe v u

open CategoryTheory

namespace TensorCat

open DaggerCategory

variable (D : Type u) [Category.{v} D] [Preadditive D] [Linear ℂ D] [DaggerCategory D]

/-- A category that is semisimple, locally finite and satisfies the two positivity laws is a
semisimple C*-category. -/
theorem IsSemisimpleCStarCategory.of_isCStarCat [IsLocallyFinite ℂ D] [IsSemisimple D]
    [IsCStarCat D] : IsSemisimpleCStarCategory D where
  cstarPositive := IsCStarCat.cstarPositive
  exists_cstarNorm := exists_cstarSeminorm
  hasFiniteBiproducts := IsLocallyFinite.hasFiniteBiproducts ℂ D
  exists_simples_biproduct X := by
    obtain ⟨n, S, b, hS, hb, hX⟩ := IsSemisimple.isSemisimpleObject X
    exact ⟨n, S, b, fun i => (have := hS i; bijective_algebraMap_end_of_simple' (S i)), hb, hX⟩

end TensorCat
