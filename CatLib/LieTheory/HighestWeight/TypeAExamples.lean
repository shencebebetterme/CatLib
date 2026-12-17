/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 17:59:46 +08:00
-/
module

public import CatLib.LieTheory.SpecialLinear

/-! # Highest weights in the defining and adjoint type A modules -/

@[expose] public section
namespace CatLib.LieTheory

open Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K ι H : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- On a family of diagonal matrices, the weights of the standard module
are exactly the coordinate functionals restricted to that family. -/
theorem diagonal_weight_iff_coordinate (d : H → ι → K) (μ : H → K) :
    (∃ v : ι → K, v ≠ 0 ∧ ∀ h, diagonal (d h) *ᵥ v = μ h • v) ↔
      ∃ i, μ = fun h => d h i := by
  constructor
  · rintro ⟨v, hv, he⟩
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
    refine ⟨i, funext fun h => mul_right_cancel₀ hi ?_⟩
    simpa [Matrix.mulVec_diagonal] using (congrFun (he h) i).symm
  · rintro ⟨i, rfl⟩
    refine ⟨Pi.single i 1, fun h => (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun h i), fun h => ?_⟩
    rw [Matrix.diagonal_mulVec_single, mul_one]
    ext j
    by_cases hij : i = j <;> simp_all

/-- Every strictly upper triangular matrix kills the first standard basis vector. -/
theorem strictlyUpper_mulVec_first {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (hA : ∀ i j, j ≤ i → A i j = 0) : A *ᵥ Pi.single 0 1 = 0 := by
  ext i
  simpa [Matrix.mulVec_single_one] using hA i 0 (Fin.zero_le _)

/-- The highest root vector in the adjoint action is the top-right matrix unit. -/
theorem strictlyUpper_lie_highestRoot {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (hA : ∀ i j, j ≤ i → A i j = 0) : ⁅A, Matrix.single (0 : Fin (n + 1)) (Fin.last n) (1 : K)⁆ = 0 := by
  change A * Matrix.single 0 (Fin.last n) 1 - Matrix.single 0 (Fin.last n) 1 * A = 0
  ext i j
  by_cases hi : i = 0 <;> by_cases hj : j = Fin.last n <;>
    simp_all [Matrix.mul_single_apply_same, Matrix.single_mul_apply_same,
      Matrix.mul_single_apply_of_ne, Matrix.single_mul_apply_of_ne, Fin.le_last]

end CatLib.LieTheory
