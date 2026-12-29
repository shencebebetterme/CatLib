/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:35:56 +08:00
-/
module

public import CatLib.Classification.RankFive.DescentMatrix

/-! # The ordinary character table in the self-dual rank-five descent

The row indexed by the unit is the positive Perron character. In the
nondegenerate setting the Galois permutation is shared with the signed
character table.
-/

@[expose] public section
namespace CatLib.RankFive

/-- Real row characters with the ordinary dimensions on the first row. -/
structure OrdinaryMatrix (m : DescentMatrix) where
  A : Matrix (Fin 5) (Fin 5) ℂ
  real : ∀ i j, ((A i j).re : ℂ) = A i j
  mem : ∀ i j, A i j ∈ m.K
  pos : ∀ j, 0 < (A 0 j).re
  unit : ∀ i, A i 0 = 1
  weight : ∀ j, A 0 j ^ 2 = (m.x j : ℂ) / m.x 0
  action : ∀ (σ : ℂ ≃ₐ[ℚ] ℂ) i j, σ (A i j) = A (m.π σ i) j
  integral : ∀ i j, IsIntegral ℤ (A i j)
  square : ∀ i, ∑ j, A i j ^ 2 = (m.x i : ℂ)⁻¹
  orthogonal : ∀ i j, i ≠ j → ∑ t, A i t * A j t = 0
  fusion : ∀ a b c, ∃ n : ℕ, ∑ i, (m.x i : ℂ) * A i a * A i b * A i c = n

end CatLib.RankFive
