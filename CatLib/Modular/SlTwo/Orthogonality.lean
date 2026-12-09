/-
Adapted from PaperLib at e40841e3, under Apache 2.0. See licenses/PaperLib-LICENSE.
-/
module

public import CatLib.Modular.SlTwo.SMatrix
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # Discrete sine orthogonality and reflection at level k -/

@[expose] public section
namespace CatLib.SlTwo

private lemma cos_odd_mul_pi_sub (q : ℤ) (x : ℝ) :
    Real.cos ((2 * q + 1 : ℤ) * Real.pi - x) = -Real.cos x := by
  have h : ((2 * q + 1 : ℤ) : ℝ) * Real.pi - x =
      (-x + Real.pi) + (q : ℝ) * (2 * Real.pi) := by push_cast; ring
  rw [h, Real.cos_add_int_mul_two_pi, Real.cos_add_pi, Real.cos_neg]
private lemma sin_nat_succ_mul_pi_sub (n : ℕ) (x : ℝ) :
    Real.sin (((n : ℝ) + 1) * Real.pi - x) = (-1 : ℝ) ^ n * Real.sin x := by
  induction n with
  | zero => simp [Real.sin_pi_sub]
  | succ n ih =>
    have h : (((n + 1 : ℕ) : ℝ) + 1) * Real.pi - x =
        (((n : ℝ) + 1) * Real.pi - x) + Real.pi := by push_cast; ring
    rw [h, Real.sin_add_pi, ih, pow_succ]; ring
private lemma sum_cos_even_zero {m : ℕ} (hm : 0 < m) {d : ℤ} (hd0 : d ≠ 0)
    (hdm : |d| < (m : ℤ)) :
    ∑ t ∈ Finset.range m, Real.cos (2 * Real.pi * (d : ℝ) * (t : ℝ) / (m : ℝ)) = 0 := by
  set z : ℂ := Complex.exp (2 * Real.pi * (d : ℂ) / (m : ℂ) * Complex.I) with hz
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hz_ne : z ≠ 1 := by
    rw [hz, ne_eq, Complex.exp_eq_one_iff]
    rintro ⟨n, hn⟩
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
    have h1 : (d : ℂ) / (m : ℂ) = (n : ℂ) := mul_left_cancel₀ h2piI <| by
      calc (2 * (Real.pi : ℂ) * Complex.I) * ((d : ℂ) / (m : ℂ))
          = 2 * Real.pi * (d : ℂ) / (m : ℂ) * Complex.I := by ring
        _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
        _ = (2 * (Real.pi : ℂ) * Complex.I) * (n : ℂ) := by ring
    have h3 : d = n * (m : ℤ) := by exact_mod_cast (div_eq_iff hmC).mp h1
    have h4 : |d| = |n| * (m : ℤ) := by rw [h3, abs_mul, abs_of_pos (Int.natCast_pos.mpr hm)]
    have hn0 : n ≠ 0 := fun h ↦ by rw [h, zero_mul] at h3; exact hd0 h3
    have h1le : 1 ≤ |n| := Int.one_le_abs hn0
    nlinarith
  have hzm : z ^ m = 1 := by
    rw [hz, ← Complex.exp_nat_mul]
    have harg : (m : ℂ) * (2 * Real.pi * (d : ℂ) / (m : ℂ) * Complex.I) =
        (d : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hmC]
    rw [harg]; exact Complex.exp_int_mul_two_pi_mul_I d
  have hre : (∑ t ∈ Finset.range m, z ^ t).re = 0 := by
    rw [geom_sum_eq hz_ne, hzm, sub_self, zero_div]; rfl
  rw [Complex.re_sum] at hre
  convert hre using 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [hz, ← Complex.exp_nat_mul]
  have harg : (t : ℂ) * (2 * Real.pi * (d : ℂ) / (m : ℂ) * Complex.I) =
      (((2 * Real.pi * (d : ℝ) * (t : ℝ) / (m : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I_re]
private lemma sum_cos_ico_even {m : ℕ} (hm : 0 < m) {d : ℤ} (hd0 : d ≠ 0) (hdm : |d| < (m : ℤ)) :
    ∑ t ∈ Finset.Ico 1 m,
      Real.cos (Real.pi * ((2 * d : ℤ) : ℝ) * (t : ℝ) / (m : ℝ)) = -1 := by
  have hsplit : Finset.range m = insert 0 (Finset.Ico 1 m) := by
    ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have heq :
      ∑ t ∈ Finset.range m, Real.cos (Real.pi * ((2 * d : ℤ) : ℝ) * (t : ℝ) / (m : ℝ)) = 0 := by
    rw [← sum_cos_even_zero hm hd0 hdm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_; congr 1; push_cast; ring
  rw [hsplit, Finset.sum_insert (by simp)] at heq
  simp only [Nat.cast_zero, mul_zero, zero_div, Real.cos_zero] at heq
  linarith
private lemma sum_cos_ico_odd {m : ℕ} (hm : 0 < m) {r : ℤ} (hr : Odd r) :
    ∑ t ∈ Finset.Ico 1 m, Real.cos (Real.pi * (r : ℝ) * (t : ℝ) / (m : ℝ)) = 0 := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rcases hr with ⟨q, rfl⟩
  have hneg : ∀ t ∈ Finset.Ico 1 m,
      Real.cos (Real.pi * ((2 * q + 1 : ℤ) : ℝ) * ((m - t : ℕ) : ℝ) / (m : ℝ)) =
        -Real.cos (Real.pi * ((2 * q + 1 : ℤ) : ℝ) * (t : ℝ) / (m : ℝ)) := by
    intro t ht
    rw [Nat.cast_sub (Finset.mem_Ico.mp ht).2.le]
    have harg : Real.pi * ((2 * q + 1 : ℤ) : ℝ) * ((m : ℝ) - (t : ℝ)) / (m : ℝ) =
        ((2 * q + 1 : ℤ) : ℝ) * Real.pi -
          Real.pi * ((2 * q + 1 : ℤ) : ℝ) * (t : ℝ) / (m : ℝ) := by field_simp [hmR]
    rw [harg, cos_odd_mul_pi_sub]
  have hsum_eq :
      ∑ t ∈ Finset.Ico 1 m,
          Real.cos (Real.pi * ((2 * q + 1 : ℤ) : ℝ) * (t : ℝ) / (m : ℝ)) =
        -(∑ t ∈ Finset.Ico 1 m,
          Real.cos (Real.pi * ((2 * q + 1 : ℤ) : ℝ) * (t : ℝ) / (m : ℝ))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun t _ ↦ m - t) (fun t ht ↦ ?_) (fun a ha b hb hab ↦ ?_)
      (fun t ht ↦ ?_) (fun t ht ↦ by linarith [hneg t ht])
    · rw [Finset.mem_Ico] at ht ⊢; omega
    · rw [Finset.mem_Ico] at ha hb; omega
    · rw [Finset.mem_Ico] at ht
      exact ⟨m - t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  linarith
/-- Discrete sine orthogonality for the $\mathfrak{sl}_2$ Kac--Peterson $S$-matrix. -/
theorem sineMatrix_orthog (k : ℕ) (a b : Weight k) :
    ∑ l : Weight k, sineMatrix k a l * sineMatrix k b l = if a = b then 1 else 0 := by
  set m : ℕ := k + 2 with hm_def
  set r₁ : ℤ := (a.1 : ℤ) - (b.1 : ℤ) with hr₁
  set r₂ : ℤ := (a.1 : ℤ) + (b.1 : ℤ) + 2 with hr₂
  have hm_pos : 0 < m := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hcast_m : ((k : ℝ) + 2) = (m : ℝ) := by simp [hm_def]
  have hsq : Real.sqrt (2 / (m : ℝ)) * Real.sqrt (2 / (m : ℝ)) = 2 / (m : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  have hstep :
      ∑ l : Weight k, sineMatrix k a l * sineMatrix k b l =
        (1 / (m : ℝ)) *
          ((∑ t ∈ Finset.Ico 1 m, Real.cos (Real.pi * (r₁ : ℝ) * (t : ℝ) / (m : ℝ))) -
            ∑ t ∈ Finset.Ico 1 m, Real.cos (Real.pi * (r₂ : ℝ) * (t : ℝ) / (m : ℝ))) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_bij (fun l _ ↦ l.1 + 1) (fun l _ ↦ by rw [Finset.mem_Ico]; omega)
      (fun _ _ _ _ h ↦ Fin.ext (by omega)) (fun t ht ↦ ?_) (fun l _ ↦ ?_)
    · rw [Finset.mem_Ico] at ht
      exact ⟨⟨t - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · simp only [sineMatrix_def, hcast_m, Nat.cast_add, Nat.cast_one]
      have h1 : Real.pi * (r₁ : ℝ) * ((l.1 : ℝ) + 1) / (m : ℝ) =
          Real.pi * ((a.1 : ℝ) + 1) * ((l.1 : ℝ) + 1) / (m : ℝ) -
            Real.pi * ((b.1 : ℝ) + 1) * ((l.1 : ℝ) + 1) / (m : ℝ) := by rw [hr₁]; push_cast; ring
      have h2 : Real.pi * (r₂ : ℝ) * ((l.1 : ℝ) + 1) / (m : ℝ) =
          Real.pi * ((a.1 : ℝ) + 1) * ((l.1 : ℝ) + 1) / (m : ℝ) +
            Real.pi * ((b.1 : ℝ) + 1) * ((l.1 : ℝ) + 1) / (m : ℝ) := by rw [hr₂]; push_cast; ring
      rw [h1, h2, Real.cos_sub, Real.cos_add]
      have hfac :
          Real.sqrt (2 / (m : ℝ)) * Real.sin (Real.pi * ((a.1 : ℝ) + 1) * ((l.1 : ℝ) + 1) / m) *
              (Real.sqrt (2 / (m : ℝ)) *
                Real.sin (Real.pi * ((b.1 : ℝ) + 1) * ((l.1 : ℝ) + 1) / m)) =
            (Real.sqrt (2 / (m : ℝ)) * Real.sqrt (2 / (m : ℝ))) *
              (Real.sin (Real.pi * ((a.1 : ℝ) + 1) * ((l.1 : ℝ) + 1) / m) *
                Real.sin (Real.pi * ((b.1 : ℝ) + 1) * ((l.1 : ℝ) + 1) / m)) := by ring
      rw [hfac, hsq]; ring
  rw [hstep]
  by_cases hpar : Even r₁
  · rcases hpar with ⟨d, hd⟩
    have hr₁_eq : r₁ = 2 * d := by omega
    set d₂ : ℤ := d + (b.1 : ℤ) + 1
    have hr₂_eq : r₂ = 2 * d₂ := by omega
    have ha : (a.1 : ℤ) < (k : ℤ) + 1 := by exact_mod_cast a.2
    have hb : (b.1 : ℤ) < (k : ℤ) + 1 := by exact_mod_cast b.2
    have hsum2 :
        ∑ t ∈ Finset.Ico 1 m, Real.cos (Real.pi * (r₂ : ℝ) * (t : ℝ) / (m : ℝ)) = -1 := by
      rw [hr₂_eq]
      exact sum_cos_ico_even hm_pos (by omega) (by rw [abs_of_pos (by omega : 0 < d₂)]; omega)
    by_cases hab : a = b
    · subst hab
      have hr₁0 : r₁ = 0 := sub_self _
      have hsum1 : ∑ t ∈ Finset.Ico 1 m,
          Real.cos (Real.pi * (r₁ : ℝ) * (t : ℝ) / (m : ℝ)) = (m : ℝ) - 1 := by
        simp only [hr₁0, Int.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero,
          Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      rw [hsum1, hsum2, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      field_simp [hmR.ne']; ring
    · have hsum1 :
          ∑ t ∈ Finset.Ico 1 m, Real.cos (Real.pi * (r₁ : ℝ) * (t : ℝ) / (m : ℝ)) = -1 := by
        rw [hr₁_eq]
        exact sum_cos_ico_even hm_pos (fun h ↦ hab (Fin.ext (by omega))) (by rw [abs_lt]; omega)
      rw [hsum1, hsum2, ite_eq_right_iff.mpr fun h ↦ absurd h hab]; ring
  · have hodd1 : Odd r₁ := Int.not_even_iff_odd.mp hpar
    have hodd2 : Odd r₂ := by rcases hodd1 with ⟨q, hq⟩; exact ⟨q + (b.1 : ℤ) + 1, by omega⟩
    have hab : a ≠ b := fun h ↦ hpar (by subst h; simp [hr₁])
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab,
      sum_cos_ico_odd hm_pos hodd1, sum_cos_ico_odd hm_pos hodd2]; ring
/-- Total global dimension $\sum_{j=0}^k d_j^2 = (k + 2) / (2 \sin^2(\pi / (k + 2)))$ for
$\mathfrak{sl}_2$ at level $k$. -/
theorem sum_qdim_sq (k : ℕ) :
    ∑ j : Weight k, qdim k j ^ 2 =
      ((k : ℝ) + 2) / (2 * Real.sin (Real.pi / ((k : ℝ) + 2)) ^ 2) := by
  have horth := sineMatrix_orthog k 0 0
  simp only [↓reduceIte] at horth
  have hsum : ∑ j : Weight k, qdim k j ^ 2 = (1 : ℝ) / sineMatrix k 0 0 ^ 2 := by
    have h : ∑ j : Weight k, qdim k j ^ 2 =
        (∑ j : Weight k, sineMatrix k 0 j * sineMatrix k 0 j) *
          (sineMatrix k 0 0 ^ 2)⁻¹ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [qdim_def, sMatrix_def]; ring
    rw [h, horth, one_mul, one_div]
  rw [hsum, sineMatrix_def]
  simp only [Fin.val_zero, Nat.cast_zero, zero_add, mul_one]
  have hm : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hm.ne']
/-- Reflection symmetry $S^{\mathrm{KP}}_{k - j, \ell} = (-1)^\ell S^{\mathrm{KP}}_{j, \ell}$
for $\mathfrak{sl}_2$. -/
theorem sineMatrix_reflect (k : ℕ) (j l : Weight k) :
    sineMatrix k j.rev l = (-1 : ℝ) ^ l.1 * sineMatrix k j l := by
  simp only [sineMatrix_def, Fin.val_rev]
  rw [show k + 1 - (j.1 + 1) = k - j.1 by omega, Nat.cast_sub (by omega : j.1 ≤ k)]
  have hm : ((k : ℝ) + 2) ≠ 0 := by positivity
  have harg : Real.pi * ((k : ℝ) - (j.1 : ℝ) + 1) * ((l.1 : ℝ) + 1) / ((k : ℝ) + 2) =
      ((l.1 : ℝ) + 1) * Real.pi -
        Real.pi * ((j.1 : ℝ) + 1) * ((l.1 : ℝ) + 1) / ((k : ℝ) + 2) := by field_simp [hm]; ring
  rw [harg, sin_nat_succ_mul_pi_sub]; ring
/-- Reflection symmetry $S_{k - j, \ell} = (-1)^\ell S_{j, \ell}$ for the normalized
$\mathfrak{sl}_2$ $S$-matrix. -/
theorem sMatrix_reflect (k : ℕ) (j l : Weight k) :
    sMatrix k j.rev l = (-1 : ℝ) ^ l.1 * sMatrix k j l := by
  simp only [sMatrix_def, sineMatrix_reflect]; ring

end CatLib.SlTwo
