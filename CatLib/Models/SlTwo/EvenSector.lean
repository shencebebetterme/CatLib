/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 09:31:29 +08:00
-/

module

public import CatLib.Models.SlTwo.Orthogonality
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # The odd-level even sector and the level-4N boson -/

@[expose] public section
namespace CatLib.SlTwo

/-! ### Adjoint even-spin subcategory `PSU(2)` at level `2n + 1` -/
/-- At odd level `k = 2n + 1`, the adjoint sector consists of the even weights
`{0, 2, …, 2n} ⊆ Weight k` of `sl₂`. -/
def evenWeights (n : ℕ) : Finset (Weight (2 * n + 1)) :=
  Finset.univ.filter fun j : Weight (2 * n + 1) ↦ Even j.1
/-- Membership characterization for `evenWeights n`: `j` lies in the adjoint set iff `j.1` is
even. -/
lemma mem_evenWeights_iff {n : ℕ} {j : Weight (2 * n + 1)} :
    j ∈ evenWeights n ↔ Even j.1 := by simp [evenWeights]
/-- The adjoint sector at level `2n + 1` has `n + 1` weights. -/
theorem evenWeights_card (n : ℕ) : (evenWeights n).card = n + 1 := by
  have hbij : (evenWeights n).card = (Finset.univ : Finset (Fin (n + 1))).card := by
    refine Finset.card_bij (fun j _ ↦ ⟨j.1 / 2, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb hab ↦ ?_) (fun i _ ↦ ?_)
    · rcases mem_evenWeights_iff.mp ha with ⟨p, hp⟩
      rcases mem_evenWeights_iff.mp hb with ⟨q, hq⟩
      have hval : a.1 / 2 = b.1 / 2 := congrArg Fin.val hab
      exact Fin.ext (by omega)
    · refine ⟨⟨2 * i.1, by omega⟩, mem_evenWeights_iff.mpr ⟨i.1, by dsimp; omega⟩, ?_⟩
      exact Fin.ext (by simp)
  rw [hbij, Finset.card_fin]
/-- At level `2n + 1`, the Kac–Peterson matrix restricted to even weights satisfies
`∑ ℓ ∈ evenWeights n, Sᴷᴾ(a, ℓ) · Sᴷᴾ(b, ℓ) = δ(a, b) / 2` for even `a` and `b`. -/
theorem sineMatrix_adjoint_orthog (n : ℕ) {a b : Weight (2 * n + 1)}
    (ha : a ∈ evenWeights n) (hb : b ∈ evenWeights n) :
    ∑ l ∈ evenWeights n,
        sineMatrix (2 * n + 1) a l * sineMatrix (2 * n + 1) b l =
      if a = b then 1 / 2 else 0 := by
  have h1 := sineMatrix_orthog (2 * n + 1) a b
  have h2 := sineMatrix_orthog (2 * n + 1) a.rev b
  have hrev_ne : a.rev ≠ b := by
    intro h
    rcases mem_evenWeights_iff.mp ha with ⟨p, hp⟩
    rcases mem_evenWeights_iff.mp hb with ⟨q, hq⟩
    have hval := congrArg Fin.val h; simp only [Fin.val_rev] at hval; omega
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrev_ne] at h2
  have h2' : ∑ l : Weight (2 * n + 1),
      (-1 : ℝ) ^ l.1 * (sineMatrix (2 * n + 1) a l * sineMatrix (2 * n + 1) b l) = 0 := by
    convert h2 using 2 with l; rw [sineMatrix_reflect]; ring
  have hcomb :
      2 * ∑ l ∈ evenWeights n, sineMatrix (2 * n + 1) a l * sineMatrix (2 * n + 1) b l =
        (∑ l : Weight (2 * n + 1),
            sineMatrix (2 * n + 1) a l * sineMatrix (2 * n + 1) b l) +
          ∑ l : Weight (2 * n + 1),
            (-1 : ℝ) ^ l.1 * (sineMatrix (2 * n + 1) a l * sineMatrix (2 * n + 1) b l) := by
    rw [Finset.mul_sum, evenWeights, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hl : Even l.1
    · simp only [hl, ↓reduceIte, hl.neg_one_pow]; ring
    · simp only [hl, ↓reduceIte, (Nat.not_even_iff_odd.mp hl).neg_one_pow]; ring
  rw [h1, h2', add_zero] at hcomb
  split_ifs at hcomb ⊢ <;> linarith
/-- At level `k = 2n + 1`, the adjoint sector has global dimension
`∑ ℓ ∈ evenWeights n, d(ℓ)² = (k + 2) / (4 sin²(π / (k + 2)))`. -/
theorem adjoint_sum_qdim_sq (n : ℕ) :
    ∑ l ∈ evenWeights n, qdim (2 * n + 1) l ^ 2 =
      ((2 * n + 1 : ℕ) + 2 : ℝ) /
        (4 * Real.sin (Real.pi / (((2 * n + 1 : ℕ) : ℝ) + 2)) ^ 2) := by
  have h0 : (0 : Weight (2 * n + 1)) ∈ evenWeights n := mem_evenWeights_iff.mpr ⟨0, rfl⟩
  have horth := sineMatrix_adjoint_orthog n h0 h0
  simp only [↓reduceIte] at horth
  have hsum : ∑ l ∈ evenWeights n, qdim (2 * n + 1) l ^ 2 =
      (1 / 2 : ℝ) / sineMatrix (2 * n + 1) 0 0 ^ 2 := by
    have h : ∑ l ∈ evenWeights n, qdim (2 * n + 1) l ^ 2 =
        (∑ l ∈ evenWeights n,
            sineMatrix (2 * n + 1) 0 l * sineMatrix (2 * n + 1) 0 l) *
          (sineMatrix (2 * n + 1) 0 0 ^ 2)⁻¹ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [qdim_def, sMatrix_def]; ring
    rw [h, horth, ← div_eq_mul_inv]
  rw [hsum, sineMatrix_def]
  simp only [Fin.val_zero, Nat.cast_zero, zero_add, mul_one]
  have hm : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) + 2 := by positivity
  rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hm.ne']; ring
/-- For even weights at level `2n + 1`, the normalized `S`-matrix satisfies
`∑ ℓ even, S(a, ℓ) · S(b, ℓ) = δ(a, b) · ∑ ℓ even, d(ℓ)²`. -/
theorem sMatrix_adjoint_orthog (n : ℕ) {a b : Weight (2 * n + 1)}
    (ha : a ∈ evenWeights n) (hb : b ∈ evenWeights n) :
    ∑ l ∈ evenWeights n,
        sMatrix (2 * n + 1) a l * sMatrix (2 * n + 1) b l =
      if a = b then ∑ l ∈ evenWeights n, qdim (2 * n + 1) l ^ 2 else 0 := by
  have horth := sineMatrix_adjoint_orthog n ha hb
  have h0 : (0 : Weight (2 * n + 1)) ∈ evenWeights n := mem_evenWeights_iff.mpr ⟨0, rfl⟩
  have horth0 := sineMatrix_adjoint_orthog n h0 h0
  simp only [↓reduceIte] at horth0
  have hdiv :
      ∑ l ∈ evenWeights n, sMatrix (2 * n + 1) a l * sMatrix (2 * n + 1) b l =
        (∑ l ∈ evenWeights n,
            sineMatrix (2 * n + 1) a l * sineMatrix (2 * n + 1) b l) *
          (sineMatrix (2 * n + 1) 0 0 ^ 2)⁻¹ := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [sMatrix_def, sMatrix_def]; ring
  rw [hdiv, horth]
  split_ifs with hab
  · rw [← horth0, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [qdim_def, sMatrix_def]; ring
  · simp

/-- The vacuum-normalized S-matrix on the odd-level even sector is nonsingular. -/
theorem isUnit_evenSMatrix (n : ℕ) :
    IsUnit (Matrix.of (fun i j : evenWeights n => sMatrix (2*n+1) i j)) := by
  let k := 2*n+1
  let A := Matrix.of (fun i j : evenWeights n => sMatrix k i j)
  let D := ∑ l ∈ evenWeights n, qdim k l ^ 2
  have hD : 0 < D := Finset.sum_pos (fun l _ => sq_pos_of_pos (qdim_pos k l))
    ⟨0, mem_evenWeights_iff.mpr ⟨0, rfl⟩⟩
  have h : A * A = D • (1 : Matrix _ _ ℝ) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
    have hsum := sMatrix_adjoint_orthog n i.property j.property
    rw [← Finset.sum_coe_sort] at hsum
    change (∑ x : evenWeights n, sMatrix k i x * sMatrix k x j) = _
    conv_lhs => arg 2; ext x; rw [sMatrix_symm k x j]
    by_cases hij : i = j
    · subst j
      simpa only [D, k, ite_true, smul_eq_mul, mul_one] using hsum
    · have hv : i.val ≠ j.val := fun he => hij (Subtype.ext he)
      simpa only [hij, hv, ite_false, smul_eq_mul, mul_zero, k] using hsum
  apply (Matrix.isUnit_iff_isUnit_det A).2
  apply isUnit_iff_ne_zero.mpr
  intro hz
  have hd := congrArg Matrix.det h
  simp [hz] at hd
  exact (pow_ne_zero _ hD.ne') hd.symm

/-! ### The order-two boson of `sl₂` at level `4N` -/
/-- The simple-current boson of `sl₂` is the highest weight `b = 4N` at level `4N`. -/
def boson (N : ℕ) : Weight (4 * N) := ⟨4 * N, Nat.lt_succ_self (4 * N)⟩
/-- Definitional unfolding of `boson`. -/
lemma boson_def (N : ℕ) : boson N = ⟨4 * N, Nat.lt_succ_self (4 * N)⟩ := rfl
/-- Underlying natural-number coordinate of `boson N`. -/
@[simp] lemma boson_val (N : ℕ) : (boson N).1 = 4 * N := rfl
/-- At level `4N`, the boson is distinct from the vacuum when `N ≥ 1`. -/
theorem boson_ne_zero {N : ℕ} (hN : 0 < N) : boson N ≠ 0 := fun h ↦ by
  have hval := congrArg Fin.val h; simp only [boson_val, Fin.val_zero] at hval; omega
/-- The level `4N` boson has quantum dimension `d(4N) = 1`. -/
@[simp] theorem qdim_boson (N : ℕ) : qdim (4 * N) (boson N) = 1 := by
  have hrev : boson N = (0 : Weight (4 * N)).rev := by ext; simp
  rw [qdim_def, sMatrix_symm, hrev, sMatrix_reflect]; simp
/-- The level `4N` boson has trivial ribbon twist `θ(4N) = 1`. -/
@[simp] theorem twist_boson (N : ℕ) : twist (4 * N) (boson N) = 1 := by
  rw [twist_def, boson_val]
  have hm : (4 * (N : ℂ) + 2) ≠ 0 := by
    have : (0 : ℝ) < 4 * (N : ℝ) + 2 := by positivity
    exact_mod_cast this.ne'
  have harg :
      Real.pi * Complex.I * (((4 * N : ℕ) : ℂ) * (((4 * N : ℕ) : ℂ) + 2)) /
          (2 * (((4 * N : ℕ) : ℂ) + 2)) =
        (N : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; field_simp [hm]; ring
  rw [harg]; exact Complex.exp_nat_mul_two_pi_mul_I N
/-- The level `4N` boson has braiding phase `S(4N, ℓ) = (−1)^ℓ · d(ℓ)`. -/
theorem sMatrix_boson (N : ℕ) (l : Weight (4 * N)) :
    sMatrix (4 * N) (boson N) l = (-1 : ℝ) ^ l.1 * qdim (4 * N) l := by
  have hrev : boson N = (0 : Weight (4 * N)).rev := by ext; simp
  rw [hrev, sMatrix_reflect, sMatrix_zero_left]
/-- At level `4N`, reflection gives `S(4N − j, ℓ) = (−1)^ℓ · S(j, ℓ)`. -/
theorem sMatrix_fourMul_reflect (N : ℕ) (j l : Weight (4 * N)) :
    sMatrix (4 * N) ⟨4 * N - j.1, by omega⟩ l =
      (-1 : ℝ) ^ l.1 * sMatrix (4 * N) j l := by
  have hrev : (⟨4 * N - j.1, by omega⟩ : Weight (4 * N)) = j.rev := by ext; simp [Fin.val_rev]
  rw [hrev, sMatrix_reflect]
/-- At level `8 = 4 · 2`, the condensed core has dimension
`10 / (8 sin²(π / 10)) = ((5 + √5) / 2)² = dim(Fib)²`. -/
theorem level8_core_dim :
    (4 * 2 + 2 : ℝ) / (8 * Real.sin (Real.pi / (4 * 2 + 2)) ^ 2) =
      ((5 + Real.sqrt 5) / 2) ^ 2 := by
  have hcos : Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4 := Real.cos_pi_div_five
  have hpyth := Real.sin_sq_add_cos_sq (Real.pi / (4 * 2 + 2))
  rw [show Real.pi / 5 = 2 * (Real.pi / (4 * 2 + 2)) by ring, Real.cos_two_mul] at hcos
  have hsin2 : 8 * Real.sin (Real.pi / (4 * 2 + 2)) ^ 2 = 3 - Real.sqrt 5 := by linarith
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) < 3 - Real.sqrt 5 := by
    have : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  rw [hsin2, div_eq_iff hpos.ne']; nlinarith [hsq5]
/-- The vacuum twist at level `8` is `θ(0) = 1`. -/
theorem twist_eight_zero : twist 8 (0 : Weight 8) = 1 := twist_zero 8
/-- At level `8`, the twist at weight `4` is `θ(4) = exp(−4πi / 5)`. -/
theorem twist_eight_four :
    twist 8 ⟨4, by omega⟩ = Complex.exp (-(4 : ℂ) * Real.pi * Complex.I / 5) := by
  rw [twist_def]; simp only [Nat.cast_ofNat]
  rw [show Real.pi * Complex.I * ((4 : ℂ) * ((4 : ℂ) + 2)) / (2 * ((8 : ℂ) + 2)) =
      (-(4 : ℂ) * Real.pi * Complex.I / 5) + 2 * Real.pi * Complex.I by ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
/-- At level `8`, the twist at weight `2` is `θ(2) = exp(2πi / 5)`. -/
theorem twist_eight_two :
    twist 8 ⟨2, by omega⟩ = Complex.exp (2 * Real.pi * Complex.I / 5) := by
  rw [twist_def]; simp only [Nat.cast_ofNat]; congr 1; ring
/-- At level `8`, the twist at weight `6` is `θ(6) = exp(2πi / 5)`. -/
theorem twist_eight_six :
    twist 8 ⟨6, by omega⟩ = Complex.exp (2 * Real.pi * Complex.I / 5) := by
  rw [twist_def]; simp only [Nat.cast_ofNat]
  rw [show Real.pi * Complex.I * ((6 : ℂ) * ((6 : ℂ) + 2)) / (2 * ((8 : ℂ) + 2)) =
      (2 * Real.pi * Complex.I / 5) + 2 * Real.pi * Complex.I by ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

end CatLib.SlTwo
