/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:50:43 +08:00
-/
module

public import CatLib.Modular.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-! # Fusion multiplicities from the character table (§3.1)

EGNO's `ModularDatum` realizes the based ring as a ring of functions on the simple
labels. Evaluation at a label is its character. In these formulas `D.S` is unnormalized.
-/

@[expose] public section

namespace CatLib.ModularDatum

open scoped Matrix

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I] (D : ModularDatum K I)

/-- Evaluation at the column `r` is a character of the integral row ring of `D`. -/
def columnCharacter (r : I) : D.rowRing →ₐ[ℤ] K :=
  ((Pi.evalRingHom (fun _ : I => K) r).comp D.rowRing.subtype).toIntAlgHom

/-- The character at `r` evaluates the basis label `i` to the normalized S-entry. -/
@[simp] theorem columnCharacter_basis (r i : I) :
    D.columnCharacter r (D.based.basis i) = D.S i r / D.S D.vacuum r :=
  D.basis_apply i r

/-- Left multiplication by label `i`, in the integral basis of `D` with scalars
extended to `K`. Columns index the inputs and rows index the outputs. -/
noncomputable def fusionMatrix (i : I) : Matrix I I K :=
  (Algebra.leftMulMatrix D.based.basis (D.based.basis i)).map (Int.castRingHom K)

/-- Entry `(a,j)` of the fusion matrix is the multiplicity of `a` in `i ⊗ j`. -/
@[simp] theorem fusionMatrix_apply (i a j : I) :
    D.fusionMatrix i a j = (D.based.coeff i j a : K) := by
  simp [fusionMatrix, Algebra.leftMulMatrix_eq_repr_mul, PositiveBasis.coeff]

/-- Evaluation at column `r` sends the product of the two integral basis rows
`i,j` of `D` to the product of their values. Clearing one vacuum denominator gives
the common eigenvector relation (3.1.31) for all fusion matrices. -/
theorem normalizedFusionCharacter (i j r : I) :
    ∑ a, (D.based.coeff i j a : K) * D.S a r =
      D.S i r * D.S j r / D.S D.vacuum r := by
  have expand := congrArg (D.columnCharacter r) (D.based.basis.sum_repr (D.based.basis i * D.based.basis j))
  simp only [map_sum, zsmul_eq_mul, map_mul, map_intCast, columnCharacter_basis] at expand
  change (∑ a, (D.based.coeff i j a : K) * (D.S a r / D.S D.vacuum r)) = _ at expand
  calc
    _ = (∑ a, (D.based.coeff i j a : K) * (D.S a r / D.S D.vacuum r)) * D.S D.vacuum r := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by field_simp [D.dim_ne_zero]
    _ = _ := by rw [expand]; field_simp [D.dim_ne_zero]

/-- With output labels indexing rows and input labels indexing columns,
conjugating multiplication by label `i` with `D.S` gives the diagonal
matrix of its character values (Proposition 3.1.13). -/
theorem fusionMatrix_conjugation (i : I) :
    D.S * D.fusionMatrix i * D.S⁻¹ =
      Matrix.diagonal (fun r => D.S i r / D.S D.vacuum r) := by
  let E := Matrix.diagonal fun r => D.S i r / D.S D.vacuum r
  have intertwine : D.S * D.fusionMatrix i = E * D.S := by
    ext r j
    rw [Matrix.mul_apply, Matrix.diagonal_mul]
    calc
      _ = ∑ a, (D.based.coeff i j a : K) * D.S a r :=
        Finset.sum_congr rfl fun a _ => by rw [fusionMatrix_apply, D.symmetric.apply a r, mul_comm]
      _ = _ := by rw [normalizedFusionCharacter D, D.symmetric.apply j r]; ring
  change (D.S * D.fusionMatrix i) * D.S⁻¹ = E
  rw [intertwine, Matrix.mul_assoc,
    D.S.mul_nonsing_inv (D.S.isUnit_iff_isUnit_det.mp D.invertible_S), Matrix.mul_one]

/-- For labels `i,j,m`, invert the table of characters of `D` to recover the
integer coefficient of the output `m` in the product of `i` and `j`. -/
theorem verlinde_inverse (i j m : I) :
    (D.based.coeff i j m : K) =
      ∑ r, D.S i r * D.S j r / D.S D.vacuum r * D.S⁻¹ r m := by
  let N : I → K := fun a => D.based.coeff i j a
  have h : N ᵥ* D.S = fun r => D.S i r * D.S j r / D.S D.vacuum r :=
    funext (normalizedFusionCharacter D i j)
  have hinv := congrArg (fun v : I → K => v ᵥ* D.S⁻¹) h
  rw [Matrix.vecMul_vecMul, D.S.mul_nonsing_inv (D.S.isUnit_iff_isUnit_det.mp D.invertible_S),
    Matrix.vecMul_one] at hinv
  exact congrFun hinv m

/-- If orthogonality identifies the inverse column at `m` with the dual row divided
by the global dimension `g`, the inverse-table formula becomes (3.1.30) in the
unnormalized convention. -/
theorem verlinde_of_orthogonality (g : K) (i j m : I)
    (h : ∀ r, D.S⁻¹ r m = D.S (D.based.dual m) r / g) :
    (D.based.coeff i j m : K) =
      (∑ r, D.S i r * D.S j r * D.S (D.based.dual m) r / D.S D.vacuum r) / g := by
  rw [verlinde_inverse D i j m, Finset.sum_div]
  exact Finset.sum_congr rfl fun r _ => by rw [h]; ring

/-- The vacuum label of `D` is self-dual since the based-ring anti-isomorphism fixes 1. -/
private theorem dual_vacuum : D.based.dual D.vacuum = D.vacuum := by
  apply D.based.basis.injective
  rw [← D.based.anti_basis, D.vacuum_basis, map_one]
  rfl

/-- The vacuum coefficient in the product of row `i` with the dual of row `j`
is the Kronecker pairing. -/
private theorem coeff_dual_vacuum (i j : I) :
    D.based.coeff i (D.based.dual j) D.vacuum = if i = j then 1 else 0 := by
  unfold PositiveBasis.coeff
  rw [← D.based.tau_mul_dual, dual_vacuum D, D.vacuum_basis, mul_one, D.based.tau_mul,
    D.based.dual_involutive]
  by_cases h : i = j <;> simp [h]

/-- The Frobenius pairing of the integral basis forces the inverse entry at
`(r,m)` to be proportional to the dual row at `(m*,r)`. -/
private theorem inverse_entry_weighted (r m : I) :
    D.S⁻¹ r m = D.S (D.based.dual m) r * (D.S⁻¹ r D.vacuum / D.S D.vacuum r) := by
  let A : Matrix I I K := Matrix.of fun t j =>
    D.S (D.based.dual j) t * (D.S⁻¹ t D.vacuum / D.S D.vacuum t)
  have rightInverse : D.S * A = 1 := by
    ext i j
    calc
      _ = ∑ t, D.S i t * D.S (D.based.dual j) t / D.S D.vacuum t * D.S⁻¹ t D.vacuum :=
        Finset.sum_congr rfl fun t _ => by dsimp [A]; ring
      _ = (D.based.coeff i (D.based.dual j) D.vacuum : K) :=
        (verlinde_inverse D i (D.based.dual j) D.vacuum).symm
      _ = _ := by rw [coeff_dual_vacuum D]; simp [Matrix.one_apply]
  exact congrArg (fun M : Matrix I I K => M r m) (Matrix.inv_eq_right_inv rightInverse)

/-- Symmetry of the inverse table and invariance of dimensions under duality
make the proportionality constant independent of the column `r`. -/
private theorem inverse_vacuum_column (r : I) :
    D.S⁻¹ r D.vacuum = D.S D.vacuum r * D.S⁻¹ D.vacuum D.vacuum := by
  calc
    D.S⁻¹ r D.vacuum = D.S⁻¹ D.vacuum r := D.symmetric.inv.apply _ _
    _ = _ := by
      rw [inverse_entry_weighted D D.vacuum r, D.dim_vacuum, div_one,
        D.symmetric.apply D.vacuum (D.based.dual r), D.dim_dual]

/-- The sum of the squared dimensions of the simple labels of `D` is a unit;
its inverse is the vacuum-vacuum entry of the inverse character table. -/
theorem globalDimension_mul_inverseVacuum :
    (∑ r, D.S D.vacuum r ^ 2) * D.S⁻¹ D.vacuum D.vacuum = 1 := by
  have h := congrArg (fun M : Matrix I I K => M D.vacuum D.vacuum)
    (D.S.mul_nonsing_inv (D.S.isUnit_iff_isUnit_det.mp D.invertible_S))
  calc
    _ = ∑ r, D.S D.vacuum r * D.S⁻¹ r D.vacuum := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ => by rw [inverse_vacuum_column D r]; ring
    _ = 1 := by simpa [Matrix.mul_apply] using h

/-- Orthogonality of the unnormalized table. The inverse column at `m` is its
dual row divided by the sum of squared simple dimensions (Theorem 3.1.7). -/
theorem inverseEntry_eq_dual (r m : I) :
    D.S⁻¹ r m = D.S (D.based.dual m) r / ∑ a, D.S D.vacuum a ^ 2 := by
  have unit := globalDimension_mul_inverseVacuum D
  have nonzero : (∑ a, D.S D.vacuum a ^ 2) ≠ 0 := left_ne_zero_of_mul_eq_one unit
  rw [inverse_entry_weighted D r m, inverse_vacuum_column D r]
  field_simp [D.dim_ne_zero, nonzero]
  linear_combination D.S (D.based.dual m) r * unit

/-- Verlinde's formula (3.1.30) for the EGNO modular datum `D`. The integer
multiplicity of `m` in `i ⊗ j` is a sum of three entries of the unnormalized
table divided by vacuum entries and by the global dimension. -/
theorem verlinde (i j m : I) :
    (D.based.coeff i j m : K) =
      (∑ r, D.S i r * D.S j r * D.S (D.based.dual m) r / D.S D.vacuum r) /
        ∑ a, D.S D.vacuum a ^ 2 :=
  verlinde_of_orthogonality D _ i j m (fun r => inverseEntry_eq_dual D r m)

/-- Formula (3.1.30) with the book's normalization. Divide every entry of `D.S`
by a chosen `δ` whose square is the sum of squared simple dimensions.
The resulting table `s` computes each fusion multiplicity with a single finite sum. -/
theorem verlinde_normalized (δ : K) (hδ : δ ^ 2 = ∑ a, D.S D.vacuum a ^ 2) (i j m : I) :
    let s : I → I → K := fun a r => D.S a r / δ
    (D.based.coeff i j m : K) = ∑ r, s i r * s j r * s (D.based.dual m) r / s D.vacuum r := by
  dsimp only
  have nonzero : δ ≠ 0 := by
    intro zero
    have h := globalDimension_mul_inverseVacuum D
    rw [← hδ, zero] at h
    simp at h
  rw [verlinde D, ← hδ, Finset.sum_div]
  exact Finset.sum_congr rfl fun r _ => by field_simp [nonzero, D.dim_ne_zero]

/-- Every normalized entry in row `i`, column `r` of `D` is integral over the
integers (Theorem 3.1.21). The integral basis makes the row ring a finite ℤ-module,
and evaluation preserves monic polynomial equations. -/
theorem normalizedEntry_isIntegral (i r : I) :
    IsIntegral ℤ (D.S i r / D.S D.vacuum r) := by
  let : Module.Finite ℤ D.rowRing := Module.Finite.of_basis D.based.basis
  rw [← D.columnCharacter_basis r i]
  exact IsIntegral.map (D.columnCharacter r) (Algebra.IsIntegral.isIntegral (D.based.basis i))

end CatLib.ModularDatum
