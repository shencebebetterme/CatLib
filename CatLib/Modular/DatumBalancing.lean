/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:27:40 +08:00
-/
module

public import CatLib.Modular.DatumArithmetic

/-! # Balancing for an abstract modular datum

The projective cubic and the integral row products force the balancing
equations before a category has been constructed. We use the convention
`T i = θᵢ⁻¹`. No root-of-unity hypothesis is needed.
-/

@[expose] public section
namespace CatLib.ModularDatum
open Matrix

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I] (D : ModularDatum K I)
local notation "d" => D.S D.vacuum
local notation "A" => diagonal (fun i => (D.T i : K))

/-- The diagonal is constant on dual pairs. -/
theorem T_dual (i : I) : D.T (D.based.dual i) = D.T i := by
  have h := congrArg (fun M : Matrix I I K => M (D.based.dual i) i) D.commute_sq.eq
  simp only [mul_diagonal, diagonal_mul, pow_two D.S, sMatrix_square, ite_true] at h
  apply Units.ext
  exact mul_left_cancel₀ D.globalDimension_ne_zero ((mul_comm _ _).trans h.symm)

/-- Cancel one S in the projective cubic and read the result entrywise. -/
theorem exists_gauss_transform :
    ∃ t : Kˣ, ∀ i j,
      ∑ z, D.S i z * (D.T z : K) * D.S j z =
        (t : K) * ((↑(D.T i)⁻¹ : K) * ↑(D.T j)⁻¹ * D.S i j) := by
  obtain ⟨t, ht⟩ := D.cubic
  have h : A * (D.S * A * D.S) * A = (t : K) • D.S := by
    apply D.invertible_S.mul_left_cancel
    rw [mul_smul_comm, ← pow_two D.S, ← ht]
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  refine ⟨t, fun i j => ?_⟩
  have q := congrArg (fun M : Matrix I I K => M i j) h
  simp only [mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul] at q
  have z : ∑ a, D.S i a * (D.T a : K) * D.S j a = (D.S * A * D.S) i j := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun a _ => by rw [mul_diagonal, D.symmetric.apply j a]
  rw [z, ← mul_assoc, mul_comm _ (D.S i j)]
  simp only [Units.val_inv_eq_inv_val]
  field_simp
  linear_combination q

/-- The intrinsic balancing equation. Its coefficients are those of the
given integral row ring, without any categorifiability assumption. -/
theorem balancing (i j : I) :
    (↑(D.T i)⁻¹ : K) * ↑(D.T j)⁻¹ * D.S i j =
      ∑ a, (D.based.coeff i j a : K) * ((↑(D.T a)⁻¹ : K) * d a) := by
  obtain ⟨t, ht⟩ := D.exists_gauss_transform
  have hu (a : I) : (t : K) * ((↑(D.T a)⁻¹ : K) * d a) =
      ∑ z, D.S a z * (D.T z : K) * d z := by
    rw [ht, D.T_vacuum, D.symmetric.apply D.vacuum a]
    simp
  apply mul_left_cancel₀ t.ne_zero
  rw [← ht, Finset.mul_sum]
  simp_rw [mul_left_comm (t : K) (D.based.coeff i j _ : K), hu, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun a z =>
    (D.based.coeff i j a : K) * (D.S a z * (D.T z : K) * d z))]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, ← Finset.sum_mul, D.normalizedFusionCharacter]
  field_simp [D.dim_ne_zero]

end CatLib.ModularDatum
