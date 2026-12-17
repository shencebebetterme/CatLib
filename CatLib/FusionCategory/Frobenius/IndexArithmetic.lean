/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 10:12:41 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IndexDivisors

/-! # An integer polynomial for the last gap below five

Instead of bounding field degrees, apply Kronecker to t³ − t with
t = x + a/x − b. For (a,b) = (4,5), (5,5), (6,6) every conjugate
lies in [−6/5,1] before applying the cubic, hence strictly inside the
unit circle afterwards.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.IndexDivisors
open IntermediateField
open scoped Classical IntermediateField
set_option maxHeartbeats 900000

private theorem small_integer {x : ℂ} (hi : IsIntegral ℤ x)
    (h : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ‖σ x‖ < 1) : x = 0 := by
  let K := ℚ⟮x⟯
  let X : K := AdjoinSimple.gen ℚ x
  let : FiniteDimensional ℚ K := adjoin.finiteDimensional (hi.tower_top (A := ℚ))
  let : NumberField K := { to_finiteDimensional := inferInstance }
  have iX : IsIntegral ℤ X := (isIntegral_algebraMap_iff (A := K) (B := ℂ)).mp hi
  by_contra hx
  have nX : X ≠ 0 := fun e => hx (congrArg Subtype.val e)
  have bound (φ : K →+* ℂ) : ‖φ X‖ ≤ 1 := by
    obtain ⟨σ, he⟩ := extend_complex_embedding K φ.toRatAlgHom
    have e : σ x = φ X := he X
    rw [← e]
    exact (h σ).le
  obtain ⟨n, hn, pow⟩ := NumberField.Embeddings.pow_eq_one_of_norm_le_one K ℂ nX iX bound
  have eq : x ^ n = 1 := congrArg Subtype.val pow
  have lt : ‖x‖ < 1 := h (AlgEquiv.refl)
  have := pow_lt_one₀ (norm_nonneg _) lt hn.ne'
  rw [← norm_pow, eq, norm_one] at this
  exact this.false

private theorem cubic_bound {t : ℝ} (lo : -6/5 ≤ t) (hi : t ≤ 1) :
    |t ^ 3 - t| < 1 := by
  rw [show t ^ 3 - t = t * (t ^ 2 - 1) by ring, abs_mul]
  by_cases l : |t| < 1
  · have r : |t ^ 2 - 1| ≤ 1 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg t, sq_abs t, abs_nonneg t]
    exact (mul_le_of_le_one_right (abs_nonneg _) r).trans_lt l
  have r : |t ^ 2 - 1| ≤ 11/25 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_abs t]
  have v : |t| ≤ 6/5 := abs_le.mpr ⟨by linarith, by linarith⟩
  exact lt_of_le_of_lt (mul_le_mul v r (abs_nonneg _) (by norm_num)) (by norm_num)

private theorem trap {x : ℝ} (s : IndexSpectrum (x - 1)) (lt : x < 5)
    (a b : ℕ) (ha : IsIntegral ℤ (a / (x : ℂ)))
    (bound : ∀ y : ℝ, 1 ≤ y → y ≤ 5 → -6/5 ≤ y + a/y - b ∧ y + a/y - b ≤ 1) :
    x + a/x - b = 0 ∨ x + a/x - b = 1 ∨ x + a/x - b = -1 := by
  have ix : IsIntegral ℤ (x : ℂ) := by
    have u : IsIntegral ℤ ((x - 1 : ℝ) : ℂ) :=
      (isIntegral_algebraMap_iff (R := ℤ) (A := ℝ)).mpr s.integral
    simpa using u.add isIntegral_one
  let T := (x : ℂ) + a / (x : ℂ) - b
  have it : IsIntegral ℤ T := (ix.add ha).sub (isIntegral_natCast _)
  have z : T ^ 3 - T = 0 := by
    apply small_integer ((it.pow 3).sub it)
    intro σ
    obtain ⟨u, hu, ux, eq⟩ := s.conjugates σ
    simp only [Complex.ofReal_sub, Complex.ofReal_one, map_sub, map_one] at eq
    have e : σ (x : ℂ) = ((u + 1 : ℝ) : ℂ) := by push_cast; exact sub_eq_iff_eq_add.mp eq
    let y := u + 1
    have bnd := bound y (by unfold y; linarith) (by unfold y; linarith)
    have v : σ T = ((y + a / y - b : ℝ) : ℂ) := by
      simp [T, map_div₀, e, y]
    rw [map_sub, map_pow, v, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    exact cubic_bound bnd.1 bnd.2
  have r : (x + a/x - b) ^ 3 - (x + a/x - b) = 0 := by
    apply Complex.ofReal_injective
    push_cast
    exact z
  set t := x + a/x - b
  rw [show t ^ 3 - t = t * ((t - 1) * (t + 1)) by ring, mul_eq_zero, mul_eq_zero] at r
  rcases r with h | h | h
  · exact .inl h
  · exact .inr (.inl (by linarith))
  exact .inr (.inr (by linarith))

theorem last_gap {x : ℝ} (s : IndexSpectrum (x - 1)) (lo : 4 < x) (lt : x < 5)
    (a : IsIntegral ℤ (4 / (x : ℂ)) ∨ IsIntegral ℤ (5 / (x : ℂ)) ∨
      IsIntegral ℤ (6 / (x : ℂ))) : x = 3 + Real.sqrt 3 := by
  have xp : 0 < x := by linarith
  rcases a with a | a | a
  · have h := trap s lt 4 5 (by norm_num; exact a) (by
      intro y l u
      have yp : 0 < y := by linarith
      norm_num
      constructor <;> field_simp <;> nlinarith [sq_nonneg (y-2)])
    norm_num at h
    rcases h with h | h | h <;> field_simp at h <;> nlinarith
  · have h := trap s lt 5 5 (by norm_num; exact a) (by
      intro y l u
      have yp : 0 < y := by linarith
      norm_num
      constructor <;> field_simp <;> nlinarith [sq_nonneg (y-2)])
    norm_num at h
    rcases h with h | h | h <;> field_simp at h <;> nlinarith
  have h := trap s lt 6 6 (by norm_num; exact a) (by
    intro y l u
    have yp : 0 < y := by linarith
    norm_num
    constructor <;> field_simp <;> nlinarith [sq_nonneg (5*y-12)])
  norm_num at h
  have sq : (x - 3) ^ 2 = 3 := by
    rcases h with h | h | h <;> field_simp at h <;> nlinarith
  have := Real.sqrt_sq (by linarith : 0 ≤ x - 3)
  rw [sq] at this
  linarith

/-- A d-number between four and five whose translate by minus one has
the Gram spectrum property must be the exceptional value. -/
theorem exceptional {x : ℝ} (s : IndexSpectrum (x - 1)) (lo : 4 < x) (lt : x < 5)
    (d : IsDNumber (x : ℂ)) : x = 3 + Real.sqrt 3 := by
  obtain ⟨n, hn, val⟩ := s.jones (by linarith)
  have pos : 0 < n := by omega
  let θ := 2 * (Real.pi / n)
  let z := Complex.exp ((θ : ℂ) * Complex.I)
  have h : IsPrimitiveRoot z n := by
    convert Complex.isPrimitiveRoot_exp n pos.ne' using 1
    unfold z θ
    push_cast
    ring_nf
  have e : (x : ℂ) = 3 + z + z⁻¹ := by
    have eq : x = 3 + 2 * Real.cos θ := by
      unfold θ
      rw [Real.cos_two_mul]
      linarith
    rw [eq]
    unfold z
    rw [← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    simp only [Complex.cos_neg, Complex.sin_neg]
    ring
  have zn := h.ne_zero pos.ne'
  have nz : z ^ 3 ≠ 1 := by
    intro p
    have a : (z - 1) * (z ^ 2 + z + 1) = 0 := by linear_combination p
    rcases mul_eq_zero.mp a with r | r
    · have y : (x : ℂ) = 5 := by rw [e, sub_eq_zero.mp r]; norm_num
      exact lt.ne (by exact_mod_cast y)
    have y : (x : ℂ) = 2 := by
      rw [e]
      field_simp
      linear_combination r
    have : x = 2 := by exact_mod_cast y
    linarith
  exact last_gap s lo lt (divisors pos h nz e (by exact_mod_cast (by linarith : x ≠ 0)) d)

end CatLib.Frobenius.IndexDivisors
