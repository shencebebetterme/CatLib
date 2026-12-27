/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.LinearAlgebra.ProjectiveTrace
public import CatLib.NumberTheory.CyclotomicProjection
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # Infinite projective order detected by two cyclotomic trace formulas
-/

@[expose] public section
noncomputable section
namespace CatLib
/-- For `r ≥ 5` other than `6` and `10` there is `k` coprime to `r` with `r / 3 < k < 2r / 3`. -/
theorem exists_coprime_window {r : ℕ} (h5 : 5 ≤ r) (h6 : r ≠ 6) (h10 : r ≠ 10) :
    ∃ k : ℕ, k.Coprime r ∧ r < 3 * k ∧ 3 * k < 2 * r := by
  rcases Nat.even_or_odd' r with ⟨m, rfl | rfl⟩
  · rcases Nat.even_or_odd' m with ⟨l, rfl | rfl⟩
    · refine ⟨2 * l + 1, ?_, by omega, by omega⟩
      rw [Nat.coprime_mul_iff_right]
      constructor
      · rw [Nat.coprime_comm, Nat.coprime_two_left]
        exact ⟨l, rfl⟩
      · rw [add_comm, Nat.coprime_add_self_left]
        exact Nat.coprime_one_left _
    · refine ⟨2 * l + 3, ?_, by omega, by omega⟩
      rw [Nat.coprime_mul_iff_right]
      constructor
      · rw [Nat.coprime_comm, Nat.coprime_two_left]
        exact ⟨l + 1, by ring⟩
      · have : 2 * l + 3 = 2 + (2 * l + 1) := by ring
        rw [this, Nat.coprime_add_self_left, Nat.coprime_comm, Nat.coprime_two_right]
        exact ⟨l, rfl⟩
  · refine ⟨m + 1, ?_, by omega, by omega⟩
    have : 2 * m + 1 = m + (m + 1) := by ring
    rw [this, Nat.coprime_add_self_right, Nat.coprime_comm]
    simp

/-- For `r / 3 < k < 2r / 3` one has `cos (2πk / r) < -1 / 2`. -/
theorem cos_lt_neg_half {r k : ℕ} (h1 : r < 3 * k) (h2 : 3 * k < 2 * r) :
    Real.cos (2 * Real.pi * k / r) < -1 / 2 := by
  have hr : (0 : ℝ) < r := by
    have : 0 < r := by omega
    exact_mod_cast this
  have hpi := Real.pi_pos
  have h1' : (r : ℝ) < 3 * k := by exact_mod_cast h1
  have h2' : (3 : ℝ) * k < 2 * r := by exact_mod_cast h2
  set θ : ℝ := 2 * Real.pi * k / r with hθ
  have hθ1 : 2 * Real.pi / 3 < θ := by
    rw [hθ, div_lt_div_iff₀ (by norm_num) hr]
    nlinarith
  have hθ2 : θ < 4 * Real.pi / 3 := by
    rw [hθ, div_lt_div_iff₀ hr (by norm_num)]
    nlinarith
  have habs : |θ - Real.pi| < Real.pi / 3 := by
    rw [abs_lt]
    constructor <;> linarith
  have hcos : Real.cos (Real.pi / 3) < Real.cos |θ - Real.pi| :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) habs
  rw [Real.cos_abs, Real.cos_sub_pi, Real.cos_pi_div_three] at hcos
  linarith

/-- A complex primitive `r`-th root of unity `ζ`, `r ≥ 5`, `r ∉ {6, 10}`, has a conjugate
`ζ ^ k`, `k` coprime to `r`, with `ζ ^ k + ζ ^ (-k)` real and less than `-1`. -/
theorem exists_coprime_pow_add_inv_lt {r : ℕ} (h5 : 5 ≤ r) (h6 : r ≠ 6) (h10 : r ≠ 10) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ r) :
    ∃ (k : ℕ) (x : ℝ), k.Coprime r ∧ x < -1 ∧ ζ ^ k + (ζ ^ k)⁻¹ = x := by
  have hr : 0 < r := by omega
  have : NeZero r := ⟨hr.ne'⟩
  obtain ⟨k₀, hk₀, h1, h2⟩ := exists_coprime_window h5 h6 h10
  have hζ' := Complex.isPrimitiveRoot_exp_of_coprime k₀ r hr.ne' hk₀
  obtain ⟨k, -, hk⟩ := hζ.eq_pow_of_pow_eq_one hζ'.pow_eq_one
  have hkcop : k.Coprime r := (hζ.pow_iff_coprime hr k).mp (hk ▸ hζ')
  refine ⟨k, 2 * Real.cos (2 * Real.pi * k₀ / r), hkcop, ?_, ?_⟩
  · have := cos_lt_neg_half h1 h2
    linarith
  · rw [hk, ← Complex.exp_neg]
    have h3 : (2 * Real.pi * Complex.I * (k₀ / r) : ℂ) =
        ((2 * Real.pi * k₀ / r : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h3, ← neg_mul, ← Complex.two_cos]
    push_cast
    ring

/-- Let `ζ` be a complex primitive `r`-th root of unity with `r ≥ 5`, `r ∉ {6, 10}`, and
`c = ζ + ζ⁻¹`.  No positive power of a complex two-by-two matrix of determinant one and trace
`c ^ 2 - c` is a scalar matrix. -/
theorem pow_ne_smul_one_of_trace_eq {r : ℕ} (h5 : 5 ≤ r) (h6 : r ≠ 6) (h10 : r ≠ 10) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ r) (M : Matrix (Fin 2) (Fin 2) ℂ) (hdet : M.det = 1)
    (htr : M.trace = (ζ + ζ⁻¹) ^ 2 - (ζ + ζ⁻¹)) {m : ℕ} (hm : 0 < m) (s : ℂ) :
    M ^ m ≠ s • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hr : 0 < r := by omega
  obtain ⟨k, x, hk, hx, hkx⟩ := exists_coprime_pow_add_inv_lt h5 h6 h10 hζ
  obtain ⟨σ,hσ⟩ := CyclotomicProjection.power_automorphism hr hk.symm
  intro hs
  have h := M.norm_trace_pow_le_of_scalar_pow (by rw [hdet]; exact one_ne_zero) hm hs σ
  rw [Fintype.card_fin, hdet, htr, map_one, norm_one, mul_one, map_sub, map_pow, map_add,
    map_inv₀, hσ _ hζ.pow_eq_one, hkx] at h
  have eq : ((x : ℂ) ^ 2 - x) = ((x ^ 2 - x : ℝ) : ℂ) := by push_cast; ring
  have h2 : 2 < x ^ 2 - x := by nlinarith
  rw [eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at h
  norm_num at h
  nlinarith

/-- A complex primitive tenth root of unity `ζ` satisfies `c ^ 2 = c + 1` for `c = ζ + ζ⁻¹`. -/
theorem add_inv_sq_of_isPrimitiveRoot_ten {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 10) :
    (ζ + ζ⁻¹) ^ 2 = ζ + ζ⁻¹ + 1 := by
  have h0 : ζ ≠ 0 := hζ.ne_zero (by norm_num)
  have h5 : ζ ^ 5 = -1 := by
    have h := hζ.pow_eq_one
    have h2 : (ζ ^ 5 - 1) * (ζ ^ 5 + 1) = 0 := by ring_nf; rw [h]; ring
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd (hζ.dvd_of_pow_eq_one 5 (sub_eq_zero.mp h3)) (by norm_num)
    · exact eq_neg_of_add_eq_zero_left h3
  have h1 : ζ ≠ -1 := by
    intro h
    have : ζ ^ 2 = 1 := by rw [h]; ring
    exact absurd (hζ.dvd_of_pow_eq_one 2 this) (by norm_num)
  have h4 : ζ ^ 4 - ζ ^ 3 + ζ ^ 2 - ζ + 1 = 0 := by
    have : (ζ + 1) * (ζ ^ 4 - ζ ^ 3 + ζ ^ 2 - ζ + 1) = 0 := by ring_nf; rw [h5]; ring
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (eq_neg_of_add_eq_zero_left h) h1
    · exact h
  field_simp
  linear_combination h4

/-- The case `r = 10`.  Let `ζ` be a complex primitive tenth root of unity and `c = ζ + ζ⁻¹`.
No positive power of an invertible complex two-by-two matrix `M` with
`(tr M) ^ 2 = det M * (c + 2) * (c - 1) ^ 4` is a scalar matrix. -/
theorem pow_ne_smul_one_of_trace_sq_eq_ten {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 10)
    (M : Matrix (Fin 2) (Fin 2) ℂ) (hdet : M.det ≠ 0)
    (htr : M.trace ^ 2 = M.det * ((ζ + ζ⁻¹ + 2) * (ζ + ζ⁻¹ - 1) ^ 4)) {m : ℕ} (hm : 0 < m)
    (s : ℂ) : M ^ m ≠ s • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hc := add_inv_sq_of_isPrimitiveRoot_ten hζ
  have h' : M.trace ^ 2 = M.det * (7 - 4 * (ζ + ζ⁻¹)) := by
    rw [htr]
    congr 1
    linear_combination ((ζ + ζ⁻¹) ^ 3 - (ζ + ζ⁻¹) ^ 2 - 2 * (ζ + ζ⁻¹) + 5) * hc
  have hζ' := Complex.isPrimitiveRoot_exp_of_coprime 3 10 (by norm_num) (by norm_num)
  obtain ⟨k, -, hk⟩ := hζ.eq_pow_of_pow_eq_one hζ'.pow_eq_one
  have hkcop : k.Coprime 10 := (hζ.pow_iff_coprime (by norm_num) k).mp (hk ▸ hζ')
  obtain ⟨σ,hσ⟩ := CyclotomicProjection.power_automorphism (by norm_num : 0 < 10) hkcop.symm
  intro hs
  have h := M.norm_ratio_le_of_scalar_pow hdet h' hm hs σ
  rw [map_sub, map_mul, map_add, map_inv₀, hσ _ hζ.pow_eq_one, hk,
    map_ofNat, map_ofNat, ← Complex.exp_neg] at h
  have h3 : (2 * Real.pi * Complex.I * ((3 : ℕ) / (10 : ℕ)) : ℂ) =
      ((3 * Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h3, ← neg_mul, ← Complex.two_cos, ← Complex.ofReal_cos] at h
  have hcos : Real.cos (3 * Real.pi / 5) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have h6 : (7 - 4 * (2 * (Real.cos (3 * Real.pi / 5) : ℂ))) =
      ((7 - 8 * Real.cos (3 * Real.pi / 5) : ℝ) : ℂ) := by push_cast; ring
  rw [h6, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at h
  linarith

end CatLib
