/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.Modular.Invariant.Basic
public import CatLib.Models.SlTwo.Crossing

/-! # Physical invariants and the ADE matrices in the highest-weight basis -/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo
open Matrix
open scoped Real

/-- Invariants in the normalization used by the ribbon category. -/
abbrev IsInvariant (k : ℕ) (Z : Matrix (Weight k) (Weight k) ℂ) :=
  IsModularInvariant 0 (complexS k) (twist k) Z

/-- The common scalar in the translation matrix, from central charge
`3 k / (k + 2)`. -/
def vacuumPhase (k : ℕ) : ℂ := Complex.exp (-π * Complex.I * k / (4 * ((k : ℂ) + 2)))

/-- Kac–Peterson and ribbon normalizations of the Hopf matrix. -/
theorem affine_sMatrix (k : ℕ) :
    (sineMatrix k).map Complex.ofReal = (sineMatrix k 0 0 : ℂ) • complexS k := by
  ext a b
  change (sineMatrix k a b : ℂ) = (sineMatrix k 0 0 : ℂ) * (sMatrix k a b : ℂ)
  rw [← Complex.ofReal_mul, sMatrix_def, mul_div_cancel₀ _ (sineMatrix_zero_zero_ne_zero k)]

/-- The conformal translation operator differs from the categorical
twist by the vacuum phase. -/
theorem affine_tMatrix (k : ℕ) :
    (diagonal fun a : Weight k => Complex.exp
      (2 * π * Complex.I * (((a : ℕ) + 1) ^ 2 / (4 * (k + 2)) - 1 / 8))) =
        diagonal fun a => vacuumPhase k * twist k a := by
  congr 1
  funext a
  rw [vacuumPhase,twist_def,← Complex.exp_add]
  congr 1
  have n : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : k + 2 ≠ 0)
  field_simp
  ring

theorem sine_invariant_iff (k : ℕ) (Z : Matrix (Weight k) (Weight k) ℂ) :
    IsModularInvariant 0 ((sineMatrix k).map Complex.ofReal) (twist k) Z ↔
      IsInvariant k Z := by
  have n : (sineMatrix k 0 0 : ℂ) ≠ 0 := by exact_mod_cast sineMatrix_zero_zero_ne_zero k
  rw [affine_sMatrix]
  simpa only [one_mul] using IsModularInvariant.scale_iff (S := complexS k)
    (o := 0) (t := twist k) (Z := Z) n (one_ne_zero : (1 : ℂ) ≠ 0)

theorem affine_invariant_iff (k : ℕ) (Z : Matrix (Weight k) (Weight k) ℂ) :
    IsModularInvariant 0 ((sineMatrix k).map Complex.ofReal)
      (fun a => vacuumPhase k * twist k a) Z ↔ IsInvariant k Z := by
  have n : (sineMatrix k 0 0 : ℂ) ≠ 0 := by exact_mod_cast sineMatrix_zero_zero_ne_zero k
  rw [affine_sMatrix]
  exact IsModularInvariant.scale_iff n (Complex.exp_ne_zero _)

/-- The matrix of type `D_{k/2+2}` at even level `k`. If `4 ∣ k` it is supported on pairs of even
labels, where it is `δ_{a,b} + δ_{a,k-b}`. Otherwise it is the permutation matrix that fixes the
even labels and sends an odd label `a` to `k - a`.

See more: standard textbooks
Convention: for even `k ≥ 2`, with labels the highest weights; at `k = 2` it is the identity. Outside the series the value has no meaning: at `k = 0` the first formula gives `2`, with no unique vacuum, and at odd `k` the second formula is used. -/
def dSeriesMatrix (k : ℕ) : Matrix (Weight k) (Weight k) ℂ :=
  Matrix.of fun a b =>
    if 4 ∣ k then
      if Even (a : ℕ) ∧ Even (b : ℕ) then
        (if a = b then 1 else 0) + (if (a : ℕ) + (b : ℕ) = k then 1 else 0)
      else 0
    else
      if Even (a : ℕ) then (if a = b then 1 else 0) else (if (a : ℕ) + (b : ℕ) = k then 1 else 0)

/-- The indicator column vector of a set `J` of labels at level `k`. -/
def labelVector (k : ℕ) (J : Finset ℕ) : Weight k → ℂ :=
  fun a => if (a : ℕ) ∈ J then 1 else 0

/-- The exceptional matrix of type `E₆` at level `10`: the sum of the squares of the blocks
`{0, 6}`, `{3, 7}` and `{4, 10}` of labels.

See more: standard textbooks
Convention: labels are highest weights, one less than the shifted labels of Cappelli, Itzykson and Zuber. -/
def exceptionalE6 : Matrix (Fin 11) (Fin 11) ℂ :=
  Matrix.vecMulVec (labelVector 10 {0, 6}) (labelVector 10 {0, 6}) +
    Matrix.vecMulVec (labelVector 10 {3, 7}) (labelVector 10 {3, 7}) +
    Matrix.vecMulVec (labelVector 10 {4, 10}) (labelVector 10 {4, 10})

/-- The exceptional matrix of type `E₇` at level `16`: the sum of the squares of the blocks
`{0, 16}`, `{4, 12}`, `{6, 10}` and `{8}` of labels and of the two products of `{2, 14}` and `{8}`.

See more: standard textbooks
Convention: labels are highest weights, one less than the shifted labels of Cappelli, Itzykson and Zuber. -/
def exceptionalE7 : Matrix (Fin 17) (Fin 17) ℂ :=
  Matrix.vecMulVec (labelVector 16 {0, 16}) (labelVector 16 {0, 16}) +
    Matrix.vecMulVec (labelVector 16 {4, 12}) (labelVector 16 {4, 12}) +
    Matrix.vecMulVec (labelVector 16 {6, 10}) (labelVector 16 {6, 10}) +
    Matrix.vecMulVec (labelVector 16 {8}) (labelVector 16 {8}) +
    Matrix.vecMulVec (labelVector 16 {2, 14}) (labelVector 16 {8}) +
    Matrix.vecMulVec (labelVector 16 {8}) (labelVector 16 {2, 14})

/-- The exceptional matrix of type `E₈` at level `28`: the sum of the squares of the blocks
`{0, 10, 18, 28}` and `{6, 12, 16, 22}` of labels.

See more: standard textbooks
Convention: labels are highest weights, one less than the shifted labels of Cappelli, Itzykson and Zuber. -/
def exceptionalE8 : Matrix (Fin 29) (Fin 29) ℂ :=
  Matrix.vecMulVec (labelVector 28 {0, 10, 18, 28}) (labelVector 28 {0, 10, 18, 28}) +
    Matrix.vecMulVec (labelVector 28 {6, 12, 16, 22}) (labelVector 28 {6, 12, 16, 22})

end CatLib.SlTwo
