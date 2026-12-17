/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 09:31:29 +08:00
-/

module

public import CatLib.Models.SlTwo.Fusion
public import CatLib.Models.SlTwo.Orthogonality
import Mathlib.Algebra.BigOperators.Field

/-! # Affine sl₂ fusion characters, Verlinde formula and ribbon balancing -/

@[expose] public section
namespace CatLib.SlTwo

/-- The vacuum-normalized S-entry as a ratio of sines. -/
theorem sMatrix_eq_div_sin (k : ℕ) (i j : Weight k) :
    sMatrix k i j =
      Real.sin (Real.pi * ((i.1 : ℝ) + 1) * ((j.1 : ℝ) + 1) / ((k : ℝ) + 2)) /
        Real.sin (Real.pi / ((k : ℝ) + 2)) := by
  rw [sMatrix_def, sineMatrix_def, sineMatrix_def]
  have hsq : Real.sqrt (2 / ((k : ℝ) + 2)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  simp only [Fin.val_zero, Nat.cast_zero, zero_add, mul_one]
  exact mul_div_mul_left _ _ hsq

private lemma sin_pi_div_k_add_two_pos (k : ℕ) :
    0 < Real.sin (Real.pi / ((k : ℝ) + 2)) := by
  have hm : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  refine Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hm) ?_
  rw [div_lt_iff₀ hm]
  nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) k]

/-- Every S column, divided by its vacuum entry, is a fusion character. -/
theorem character_law (k : ℕ) (i j x : Weight k) :
    sMatrix k i x * sMatrix k j x =
      qdim k x * ∑ m : Weight k, (fusion k i j m : ℝ) * sMatrix k m x := by
  let θ : ℝ := Real.pi * ((x.1 : ℝ) + 1) / ((k : ℝ) + 2)
  let s₀ : ℝ := Real.sin (Real.pi / ((k : ℝ) + 2))
  have hs₀ : s₀ ≠ 0 := (sin_pi_div_k_add_two_pos k).ne'
  have hm_ne : ((k : ℝ) + 2) ≠ 0 := by positivity
  have hS : ∀ a : Weight k, sMatrix k a x = Real.sin (((a.1 : ℝ) + 1) * θ) / s₀ := by
    intro a
    rw [sMatrix_eq_div_sin]
    congr 2
    dsimp only [θ]
    ring
  have hQ : qdim k x = Real.sin θ / s₀ := by
    rw [qdim_eq_div_sin]
  let L := max i.1 j.1 - min i.1 j.1
  let d := min (min i.1 j.1) (k - max i.1 j.1)
  have hsum_eq :
      ∑ m : Weight k,
          (fusion k i j m : ℝ) * (2 * Real.sin (((m.1 : ℝ) + 1) * θ) * Real.sin θ) =
        ∑ t ∈ Finset.range (d + 1),
          2 * Real.sin (((L + 2 * t : ℕ) + 1 : ℝ) * θ) * Real.sin θ := by
    calc ∑ m : Weight k,
            (fusion k i j m : ℝ) * (2 * Real.sin (((m.1 : ℝ) + 1) * θ) * Real.sin θ)
        = ∑ m : Weight k,
            (if fusion k i j m = 1 then
              2 * Real.sin (((m.1 : ℝ) + 1) * θ) * Real.sin θ else 0) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          conv_lhs => rw [fusion_eq_ite k i j m]
          split_ifs <;> simp
      _ = ∑ t ∈ Finset.range (d + 1),
            2 * Real.sin (((L + 2 * t : ℕ) + 1 : ℝ) * θ) * Real.sin θ :=
          sum_fusion_eq_range k i j
            (fun n ↦ 2 * Real.sin (((n : ℝ) + 1) * θ) * Real.sin θ)
  have htel :
      ∑ t ∈ Finset.range (d + 1),
          2 * Real.sin (((L + 2 * t : ℕ) + 1 : ℝ) * θ) * Real.sin θ =
        Real.cos ((L : ℝ) * θ) - Real.cos (((L + 2 * (d + 1) : ℕ) : ℝ) * θ) := by
    have hterm : ∀ t : ℕ,
        2 * Real.sin (((L + 2 * t : ℕ) + 1 : ℝ) * θ) * Real.sin θ =
          Real.cos (((L + 2 * t : ℕ) : ℝ) * θ) -
            Real.cos (((L + 2 * (t + 1) : ℕ) : ℝ) * θ) := by
      intro t
      have h1 : (((L + 2 * t : ℕ) : ℝ) * θ) =
          (((L + 2 * t : ℕ) + 1 : ℝ) * θ) - θ := by push_cast; ring
      have h2 : (((L + 2 * (t + 1) : ℕ) : ℝ) * θ) =
          (((L + 2 * t : ℕ) + 1 : ℝ) * θ) + θ := by push_cast; ring
      rw [h1, h2, Real.cos_sub, Real.cos_add]
      ring
    simp_rw [hterm]
    simpa only [mul_zero, add_zero] using
      Finset.sum_range_sub' (fun t ↦ Real.cos (((L + 2 * t : ℕ) : ℝ) * θ)) (d + 1)
  have hcosL :
      Real.cos ((L : ℝ) * θ) =
        Real.cos ((((i.1 : ℝ) + 1) * θ) - (((j.1 : ℝ) + 1) * θ)) := by
    rcases le_total i.1 j.1 with hij | hji
    · have hL : L = j.1 - i.1 := by dsimp only [L]; omega
      rw [hL, Nat.cast_sub hij]
      have hneg : ((j.1 : ℝ) - (i.1 : ℝ)) * θ =
          -((((i.1 : ℝ) + 1) * θ) - (((j.1 : ℝ) + 1) * θ)) := by ring
      rw [hneg, Real.cos_neg]
    · have hL : L = i.1 - j.1 := by dsimp only [L]; omega
      rw [hL, Nat.cast_sub hji]
      congr 1
      ring
  have hcosU :
      Real.cos (((L + 2 * (d + 1) : ℕ) : ℝ) * θ) =
        Real.cos ((((i.1 : ℝ) + 1) * θ) + (((j.1 : ℝ) + 1) * θ)) := by
    have hi : i.1 ≤ k := Nat.lt_succ_iff.mp i.2
    have hj : j.1 ≤ k := Nat.lt_succ_iff.mp j.2
    by_cases hsum : i.1 + j.1 ≤ k
    · have hU : L + 2 * (d + 1) = i.1 + j.1 + 2 := by dsimp only [L, d]; omega
      rw [hU]
      congr 1
      push_cast
      ring
    · have hU : L + 2 * (d + 1) = 2 * (k + 2) - (i.1 + j.1 + 2) := by
        dsimp only [L, d]; omega
      rw [hU, Nat.cast_sub (by omega : i.1 + j.1 + 2 ≤ 2 * (k + 2))]
      have harg :
          (((2 * (k + 2) : ℕ) : ℝ) - ((i.1 + j.1 + 2 : ℕ) : ℝ)) * θ =
            -((((i.1 : ℝ) + 1) * θ) + (((j.1 : ℝ) + 1) * θ)) +
              (((x.1 + 1 : ℕ) : ℤ) : ℝ) * (2 * Real.pi) := by
        dsimp only [θ]
        push_cast
        field_simp [hm_ne]
        ring
      rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_neg]
  have htrig :
      2 * Real.sin (((i.1 : ℝ) + 1) * θ) * Real.sin (((j.1 : ℝ) + 1) * θ) =
        ∑ m : Weight k,
          (fusion k i j m : ℝ) * (2 * Real.sin (((m.1 : ℝ) + 1) * θ) * Real.sin θ) := by
    rw [hsum_eq, htel, hcosL, hcosU, Real.cos_sub, Real.cos_add]
    ring
  rw [hS i, hS j, hQ]
  simp_rw [hS]
  have hrhs :
      Real.sin θ / s₀ * ∑ m : Weight k, (fusion k i j m : ℝ) *
          (Real.sin (((m.1 : ℝ) + 1) * θ) / s₀) =
        (∑ m : Weight k,
            (fusion k i j m : ℝ) * (2 * Real.sin (((m.1 : ℝ) + 1) * θ) * Real.sin θ)) /
          (2 * s₀ ^ 2) := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    field_simp [hs₀]
  rw [hrhs, ← htrig]
  field_simp [hs₀]

private lemma sum_qdim_sq_eq_inv (k : ℕ) :
    ∑ m : Weight k, qdim k m ^ 2 = (sineMatrix k 0 0 ^ 2)⁻¹ := by
  have horth := sineMatrix_orthog k 0 0
  simp only [↓reduceIte] at horth
  calc ∑ m : Weight k, qdim k m ^ 2
      = (∑ m : Weight k, sineMatrix k 0 m * sineMatrix k 0 m) *
          (sineMatrix k 0 0 ^ 2)⁻¹ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [qdim_def, sMatrix_def]
        ring
    _ = (sineMatrix k 0 0 ^ 2)⁻¹ := by rw [horth, one_mul]

theorem sMatrix_orthog_real (k : ℕ) (i j : Weight k) :
    ∑ l : Weight k, sMatrix k i l * sMatrix k j l =
      if i = j then ∑ m : Weight k, qdim k m ^ 2 else 0 := by
  calc ∑ l : Weight k, sMatrix k i l * sMatrix k j l
      = (∑ l : Weight k, sineMatrix k i l * sineMatrix k j l) *
          (sineMatrix k 0 0 ^ 2)⁻¹ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [sMatrix_def, sMatrix_def]
        ring
    _ = (if i = j then (1 : ℝ) else 0) * (sineMatrix k 0 0 ^ 2)⁻¹ := by
        rw [sineMatrix_orthog]
    _ = if i = j then ∑ m : Weight k, qdim k m ^ 2 else 0 := by
        rw [sum_qdim_sq_eq_inv]
        split_ifs <;> ring

/-- The rows of the normalized `S`-matrix of affine `sl₂` at level `k` are
Hermitian orthogonal, with squared norm `∑ m : Weight k, d(m)²`. -/
theorem sMatrix_orthog (k : ℕ) (i j : Weight k) :
    ∑ l : Weight k, (sMatrix k i l : ℂ) * star (sMatrix k j l : ℂ) =
      if i = j then ((∑ m : Weight k, qdim k m ^ 2 : ℝ) : ℂ) else 0 := by
  have h := congrArg Complex.ofReal (sMatrix_orthog_real k i j)
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.star_def, Complex.conj_ofReal,
    apply_ite Complex.ofReal, Complex.ofReal_zero] using h

/-- The Verlinde formula computes `fusion k a b c` from the normalized `S`-matrix
and the quantum dimensions `d(x)` of affine `sl₂` at level `k`. -/
theorem verlinde (k : ℕ) (a b c : Weight k) :
    (fusion k a b c : ℂ) =
      ((∑ m : Weight k, qdim k m ^ 2 : ℝ) : ℂ)⁻¹ *
        ∑ x : Weight k, (sMatrix k a x : ℂ) * (sMatrix k b x : ℂ) *
          star (sMatrix k c x : ℂ) / (qdim k x : ℂ) := by
  have hDpos : 0 < ∑ m : Weight k, qdim k m ^ 2 :=
    Finset.sum_pos (fun m _ ↦ sq_pos_of_pos (qdim_pos k m)) ⟨0, Finset.mem_univ _⟩
  have hreal :
      (fusion k a b c : ℝ) =
        (∑ m : Weight k, qdim k m ^ 2)⁻¹ *
          ∑ x : Weight k,
            sMatrix k a x * sMatrix k b x * sMatrix k c x / qdim k x := by
    have hstep :
        ∑ x : Weight k,
            sMatrix k a x * sMatrix k b x * sMatrix k c x / qdim k x =
          ∑ m : Weight k, (fusion k a b m : ℝ) *
            ∑ x : Weight k, sMatrix k m x * sMatrix k c x := by
      calc ∑ x : Weight k,
              sMatrix k a x * sMatrix k b x * sMatrix k c x / qdim k x
          = ∑ x : Weight k, ∑ m : Weight k,
              (fusion k a b m : ℝ) * (sMatrix k m x * sMatrix k c x) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            have hqx : qdim k x ≠ 0 := (qdim_pos k x).ne'
            rw [character_law k a b x, mul_assoc, mul_div_cancel_left₀ _ hqx, Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ ↦ by ring
        _ = ∑ m : Weight k, (fusion k a b m : ℝ) *
              ∑ x : Weight k, sMatrix k m x * sMatrix k c x := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum ..).symm
    have hsum :
        ∑ m : Weight k,
            (fusion k a b m : ℝ) * ∑ x : Weight k, sMatrix k m x * sMatrix k c x =
          (fusion k a b c : ℝ) * ∑ m : Weight k, qdim k m ^ 2 := by
      simp_rw [sMatrix_orthog_real]
      rw [Finset.sum_eq_single c]
      · simp only [↓reduceIte]
      · intro m _ hmc
        simp only [eq_false hmc, ite_false, mul_zero]
      · intro hc; exact absurd (Finset.mem_univ c) hc
    rw [hstep, hsum, ← mul_assoc, mul_comm (∑ m : Weight k, qdim k m ^ 2)⁻¹, mul_assoc,
      inv_mul_cancel₀ hDpos.ne', mul_one]
  have hC := congrArg Complex.ofReal hreal
  simpa only [Complex.ofReal_natCast, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sum,
    Complex.ofReal_div, Complex.star_def, Complex.conj_ofReal] using hC

/-- Ribbon balancing for affine `sl₂` at level `k` relates the normalized `S`-matrix,
Casimir twists and fusion coefficients by `θ(i)θ(j)S(i, j) = ∑ m, N(i, j, m)θ(m)d(m)`. -/
theorem balancing (k : ℕ) (i j : Weight k) :
    (sMatrix k i j : ℂ) =
      (twist k i)⁻¹ * (twist k j)⁻¹ *
        ∑ m : Weight k, (fusion k i j m : ℂ) * twist k m * (qdim k m : ℂ) := by
  let ω : ℂ := (Real.pi : ℂ) * Complex.I / (2 * ((k : ℂ) + 2))
  let E : ℂ → ℂ := fun z ↦ Complex.exp (z * ω)
  have hm_ne : ((k : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : k + 2 ≠ 0)
  have hE_add : ∀ a b : ℂ, E (a + b) = E a * E b := fun a b ↦ by
    dsimp only [E]; rw [add_mul, Complex.exp_add]
  have hE_inv : ∀ a : ℂ, (E a)⁻¹ = E (-a) := fun a ↦ by
    dsimp only [E]; rw [← Complex.exp_neg, neg_mul]
  have hE_period : ∀ (z : ℂ) (n : ℤ), E (z + 4 * ((k : ℂ) + 2) * (n : ℂ)) = E z := by
    intro z n
    rw [hE_add]
    have h1 : E (4 * ((k : ℂ) + 2) * (n : ℂ)) = 1 := by
      dsimp only [E, ω]
      have harg : 4 * ((k : ℂ) + 2) * (n : ℂ) * ((Real.pi : ℂ) * Complex.I / (2 * ((k : ℂ) + 2))) =
          (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        field_simp [hm_ne]
        ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I n
    rw [h1, mul_one]
  have htwist : ∀ a : Weight k, twist k a = E ((a.1 : ℂ) * ((a.1 : ℂ) + 2)) := by
    intro a
    rw [twist_def]
    dsimp only [E, ω]
    congr 1
    ring
  have hsin_E : ∀ r : ℝ,
      (Real.sin (Real.pi * r / ((k : ℝ) + 2)) : ℂ) * (2 * Complex.I) =
        E (2 * (r : ℂ)) - E (-2 * (r : ℂ)) := by
    intro r
    rw [Complex.ofReal_sin, Complex.sin]
    have hmul :
        (Complex.exp (-((Real.pi * r / ((k : ℝ) + 2) : ℝ) : ℂ) * Complex.I) -
            Complex.exp (((Real.pi * r / ((k : ℝ) + 2) : ℝ) : ℂ) * Complex.I)) *
          Complex.I / 2 * (2 * Complex.I) =
          Complex.exp (((Real.pi * r / ((k : ℝ) + 2) : ℝ) : ℂ) * Complex.I) -
            Complex.exp (-((Real.pi * r / ((k : ℝ) + 2) : ℝ) : ℂ) * Complex.I) := by
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc (Complex.exp (-((Real.pi * r / ((k : ℝ) + 2) : ℝ) : ℂ) * Complex.I) -
              Complex.exp (((Real.pi * r / ((k : ℝ) + 2) : ℝ) : ℂ) * Complex.I)) *
            Complex.I / 2 * (2 * Complex.I)
          = (Complex.exp (-((Real.pi * r / ((k : ℝ) + 2) : ℝ) : ℂ) * Complex.I) -
              Complex.exp (((Real.pi * r / ((k : ℝ) + 2) : ℝ) : ℂ) * Complex.I)) *
            (Complex.I * Complex.I) := by ring
        _ = _ := by rw [hI2]; ring
    rw [hmul]
    dsimp only [E, ω]
    congr 2 <;> (push_cast; field_simp [hm_ne])
  have hdenom : E 2 - E (-2) = (Real.sin (Real.pi / ((k : ℝ) + 2)) : ℂ) * (2 * Complex.I) := by
    simpa only [mul_one, Complex.ofReal_one] using (hsin_E 1).symm
  have hdenom_ne : E 2 - E (-2) ≠ 0 := by
    rw [hdenom]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (sin_pi_div_k_add_two_pos k).ne')
      (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  have hQ_mul : ∀ m : Weight k,
      (qdim k m : ℂ) * (E 2 - E (-2)) =
        E (2 * ((m.1 : ℂ) + 1)) - E (-2 * ((m.1 : ℂ) + 1)) := by
    intro m
    rw [qdim_eq_div_sin, Complex.ofReal_div, hdenom, ← mul_assoc,
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (sin_pi_div_k_add_two_pos k).ne')]
    simpa only [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one] using
      hsin_E ((m.1 : ℝ) + 1)
  have hS_mul :
      (sMatrix k i j : ℂ) * (E 2 - E (-2)) =
        E (2 * ((i.1 : ℂ) + 1) * ((j.1 : ℂ) + 1)) -
          E (-2 * ((i.1 : ℂ) + 1) * ((j.1 : ℂ) + 1)) := by
    rw [sMatrix_eq_div_sin, Complex.ofReal_div, hdenom, ← mul_assoc,
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (sin_pi_div_k_add_two_pos k).ne')]
    have hr := hsin_E (((i.1 : ℝ) + 1) * ((j.1 : ℝ) + 1))
    have harg : Real.pi * (((i.1 : ℝ) + 1) * ((j.1 : ℝ) + 1)) / ((k : ℝ) + 2) =
        Real.pi * ((i.1 : ℝ) + 1) * ((j.1 : ℝ) + 1) / ((k : ℝ) + 2) := by ring
    rw [harg] at hr
    simpa only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_natCast,
      Complex.ofReal_one, mul_assoc] using hr
  let L := max i.1 j.1 - min i.1 j.1
  let d := min (min i.1 j.1) (k - max i.1 j.1)
  have hsum_mul :
      (∑ m : Weight k, (fusion k i j m : ℂ) * twist k m * (qdim k m : ℂ)) *
          (E 2 - E (-2)) =
        E (((L + 2 * (d + 1) : ℕ) : ℂ) ^ 2 - 2) - E ((L : ℂ) ^ 2 - 2) := by
    calc (∑ m : Weight k, (fusion k i j m : ℂ) * twist k m * (qdim k m : ℂ)) *
            (E 2 - E (-2))
        = ∑ m : Weight k,
            (if fusion k i j m = 1 then
              E (((m.1 : ℂ) + 2) ^ 2 - 2) - E ((m.1 : ℂ) ^ 2 - 2) else 0) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          conv_lhs => rw [fusion_eq_ite k i j m]
          split_ifs
          · simp only [Nat.cast_one, one_mul]
            rw [mul_assoc, hQ_mul m, htwist m, mul_sub, ← hE_add, ← hE_add]
            congr 2 <;> ring
          · simp
      _ = ∑ t ∈ Finset.range (d + 1),
            (E (((L + 2 * (t + 1) : ℕ) : ℂ) ^ 2 - 2) -
              E (((L + 2 * t : ℕ) : ℂ) ^ 2 - 2)) := by
          rw [sum_fusion_eq_range k i j
            (fun n ↦ E (((n : ℂ) + 2) ^ 2 - 2) - E ((n : ℂ) ^ 2 - 2))]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          congr 2
          push_cast
          ring
      _ = E (((L + 2 * (d + 1) : ℕ) : ℂ) ^ 2 - 2) - E ((L : ℂ) ^ 2 - 2) := by
          simpa only [mul_zero, add_zero] using
            Finset.sum_range_sub (fun t ↦ E (((L + 2 * t : ℕ) : ℂ) ^ 2 - 2)) (d + 1)
  have hEL : E ((L : ℂ) ^ 2 - 2) = E (((i.1 : ℂ) - (j.1 : ℂ)) ^ 2 - 2) := by
    congr 1
    rcases le_total i.1 j.1 with hij | hji
    · have hL : L = j.1 - i.1 := by dsimp only [L]; omega
      rw [hL, Nat.cast_sub hij]; ring
    · have hL : L = i.1 - j.1 := by dsimp only [L]; omega
      rw [hL, Nat.cast_sub hji]
  have hEU : E (((L + 2 * (d + 1) : ℕ) : ℂ) ^ 2 - 2) =
      E (((i.1 : ℂ) + (j.1 : ℂ) + 2) ^ 2 - 2) := by
    have hi : i.1 ≤ k := Nat.lt_succ_iff.mp i.2
    have hj : j.1 ≤ k := Nat.lt_succ_iff.mp j.2
    by_cases hsum : i.1 + j.1 ≤ k
    · have hU : L + 2 * (d + 1) = i.1 + j.1 + 2 := by dsimp only [L, d]; omega
      rw [hU]; congr 1; push_cast; ring
    · have hU : L + 2 * (d + 1) = 2 * (k + 2) - (i.1 + j.1 + 2) := by dsimp only [L, d]; omega
      rw [hU, Nat.cast_sub (by omega : i.1 + j.1 + 2 ≤ 2 * (k + 2))]
      let n : ℤ := (k : ℤ) - (i.1 : ℤ) - (j.1 : ℤ)
      have hsq : (((2 * (k + 2) : ℕ) : ℂ) - ((i.1 + j.1 + 2 : ℕ) : ℂ)) ^ 2 - 2 =
          (((i.1 : ℂ) + (j.1 : ℂ) + 2) ^ 2 - 2) + 4 * ((k : ℂ) + 2) * (n : ℂ) := by
        dsimp only [n]; push_cast; ring
      rw [hsq, hE_period]
  apply mul_right_cancel₀ hdenom_ne
  rw [hS_mul, mul_assoc ((twist k i)⁻¹ * (twist k j)⁻¹), hsum_mul, hEU, hEL,
    htwist i, htwist j, hE_inv, hE_inv, ← hE_add, mul_sub, ← hE_add, ← hE_add]
  congr 2 <;> ring

end CatLib.SlTwo
