/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 02:06:35 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TensorCommutant
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Balance in each color of a tensor invariant

An intertwiner between two different multidegrees vanishes by testing
scalar matrices in one factor. In equal multidegrees the resulting
integrality assertion is the integral commutant theorem.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.PlacePermutation
open Finset
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {I : Type*} [Fintype I] {d n m : I → ℕ} {K : Type*} [Field K]

theorem tensorPower_mul (n : I → ℕ) (g h : Matrices d K) :
    tensorPower n (g * h) = tensorPower n g * tensorPower n h := by
  ext b c
  simp only [tensorPower, Matrix.of_apply, Pi.mul_apply, Matrix.mul_apply]
  simp_rw [Fintype.prod_sum, ← prod_mul_distrib]

theorem tensorPower_scalar (n : I → ℕ) (z : I → K) :
    tensorPower (d := d) n (fun i => z i • (1 : Matrix (Fin (d i)) (Fin (d i)) K)) =
      (∏ i, z i ^ n i) • (1 : Matrix (Words d n) (Words d n) K) := by
  ext b c
  simp only [tensorPower, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, Fintype.prod_boole, funext_iff]
  congr 1
  convert! Fintype.prod_boole (M₀ := K) (p := fun x => ∀ j, b x j = c x j) using 1
  congr!

theorem tensorPower_one (n : I → ℕ) :
    tensorPower n (1 : Matrices d K) = 1 := by
  simpa [Pi.one_def] using tensorPower_scalar (d := d) n (fun _ => (1 : K))

theorem tensorPower_inv (n : I → ℕ) {g : Matrices d K} (hg : ∀ i, (g i).det ≠ 0) :
    tensorPower n g * tensorPower n g⁻¹ = 1 := by
  rw [← tensorPower_mul, show g * g⁻¹ = 1 from
    funext fun i => Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hg i)), tensorPower_one]

def Intertwines (A : Matrix (Words d m) (Words d n) K) : Prop :=
  ∀ g : Matrices d K, (∀ i, (g i).det ≠ 0) →
    A * tensorPower n g = tensorPower m g * A

variable [CharZero K]

theorem unbalanced_zero {A : Matrix (Words d m) (Words d n) K}
    (ha : Intertwines A) (hne : m ≠ n) : A = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  let z (j : I) : K := if i = j then 2 else 1
  have hz (j : I) : z j ≠ 0 := by unfold z; split <;> norm_num
  have he (r : I → ℕ) : ∏ j, z j ^ r j = (2 : K) ^ r i := by
    rw [Fintype.prod_eq_single i]
    · simp [z]
    · intro j hj
      simp [z, Ne.symm hj]
  have h := ha (fun j => z j • 1) (by
    intro j
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ (hz _))
  rw [tensorPower_scalar, tensorPower_scalar, he, he, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul] at h
  have hpow : (2 : K) ^ n i ≠ (2 : K) ^ m i := by
    have hnat : (2 : ℕ) ^ n i ≠ (2 : ℕ) ^ m i :=
      (pow_right_strictMono₀ (by decide : (1 : ℕ) < 2)).injective.ne hi.symm
    exact_mod_cast hnat
  exact (smul_eq_zero.mp (show ((2 : K) ^ n i - 2 ^ m i) • A = 0 by
    rw [sub_smul, h, sub_self])).resolve_left (sub_ne_zero.mpr hpow)

/-- A contraction is a matching of the two lists of occurrences in each
color. Equality of the lengths is required only when testing a matching. -/
theorem integral_intertwiner {w : AbsoluteValue K ℝ≥0} (hw : IsNonarchimedean w)
    (A : Matrix (Words d m) (Words d n) K) (ha : Intertwines A)
    (hm : ∀ b c, w (A b c) ≤ 1)
    (L : Matrix (Words d m) (Words d n) K →ₗ[K] K)
    (hL : ∀ h : m = n, ∀ σ : Perms n, w (L (h.symm ▸ tensorOp K d σ)) ≤ 1) :
    w (L A) ≤ 1 := by
  by_cases h : m = n
  · subst m
    exact integral_commutant hw A ha hm L (hL rfl)
  · simp [unbalanced_zero ha h]

end CatLib.Frobenius.PlacePermutation
