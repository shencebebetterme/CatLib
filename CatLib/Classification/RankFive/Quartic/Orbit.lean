/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:48:11 +08:00
-/
module

public import CatLib.Classification.RankFive.Quartic.Fusion
import CatLib.NumberTheory.FixedIntegers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# The reciprocal column on an orbit of length four

Let 4 be the fixed index. For each other row `i`, the reciprocal of
`A i 4` is a signed square root of `x i / x 4`. Dividing row orthogonality
by the product of the fourth-column entries gives autocorrelations for
these four signed roots. The signs disappear in pairs under Galois
conjugation.
-/

@[expose] public section
namespace CatLib.RankFive.OrdinaryMatrix

variable {m : DescentMatrix} (M : OrdinaryMatrix m)
  (fixed : ∀ σ, m.π σ 4 = 4) (full : ∀ i, i ≠ 4 → ∃ σ, m.π σ 0 = i)

lemma conjugate_weight (σ : ℂ ≃ₐ[ℚ] ℂ) (j : Fin 5) :
    (m.x (m.π σ 0) : ℂ) * M.A (m.π σ 0) j ^ 2 = (m.x (m.π σ j) : ℂ) := by
  have h : (m.x 0 : ℂ) * M.A 0 j ^ 2 = (m.x j : ℂ) := by
    rw [M.weight,mul_div_cancel₀ _ (weight_ne _)]
  simpa only [map_mul, map_pow, M.action, m.xaction] using congrArg σ h

include M fixed full in
lemma fixed_column (i : Fin 5) (hi : i ≠ 4) :
    (m.x i : ℂ) * M.A i 4 ^ 2 = (m.x 4 : ℂ) := by
  obtain ⟨σ,rfl⟩ := (full i hi)
  simpa only [fixed] using M.conjugate_weight σ 4

include M fixed full in
lemma fixed_column_ne (i : Fin 5) (hi : i ≠ 4) : M.A i 4 ≠ 0 := by
  intro eq
  have h := M.fixed_column fixed full i hi
  rw [eq, zero_pow (by decide : 2 ≠ 0), mul_zero] at h
  exact weight_ne 4 h.symm

/-- Reciprocals of the entries in the fixed column. -/
noncomputable def root (i : Fin 5) : ℝ := ((M.A i 4).re)⁻¹

lemma root_cast (i : Fin 5) : (M.root i : ℂ) = (M.A i 4)⁻¹ := by
  rw [root,Complex.ofReal_inv,M.real]

include M fixed full in
lemma root_weight (i : Fin 5) (hi : i ≠ 4) : M.root i ^ 2 * m.x 4 = m.x i := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_pow,M.root_cast,inv_pow,
    ← M.fixed_column fixed full i hi, mul_comm (m.x i : ℂ),
    inv_mul_cancel_left₀ (pow_ne_zero 2 (M.fixed_column_ne fixed full i hi))]

lemma root_action (σ : ℂ ≃ₐ[ℚ] ℂ) (i : Fin 5) :
    σ (M.root i : ℂ) = (M.root (m.π σ i) : ℂ) := by
  rw [M.root_cast, M.root_cast, map_inv₀, M.action]

include M fixed full in
private lemma root_product (σ : ℂ ≃ₐ[ℚ] ℂ) (j : Fin 5) (hj : j ≠ 4) :
    M.A 0 j * M.A (m.π σ 0) j =
    (M.A 0 4 * M.A (m.π σ 0) 4) * ((M.root j : ℂ) * M.root (m.π σ j)) := by
  have sq : M.A 0 j ^ 2 = (M.A 0 4 * (M.root j : ℂ)) ^ 2 := by
    rw [mul_pow,M.weight,M.weight]
    have h := congrArg Complex.ofReal (M.root_weight fixed full j hj)
    rw [Complex.ofReal_mul,Complex.ofReal_pow] at h
    rw [← h]
    ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h|h
  · have x := congrArg σ h
    rw [map_mul,M.action,M.action,M.root_action] at x
    rw [h,x]
    ring
  · have x := congrArg σ h
    rw [map_neg,map_mul,M.action,M.action,M.root_action] at x
    rw [h,x]
    ring

include M fixed full in
lemma correlation (σ : ℂ ≃ₐ[ℚ] ℂ) (hσ : m.π σ 0 ≠ 0) :
    M.root 0 * M.root (m.π σ 0) + M.root 1 * M.root (m.π σ 1) +
    M.root 2 * M.root (m.π σ 2) + M.root 3 * M.root (m.π σ 3) = -1 := by
  have h4 : m.π σ 0 ≠ 4 := by
    rw [← fixed σ]
    exact (m.π σ).injective.ne (by decide : (0:Fin 5) ≠ 4)
  have h := M.orthogonal 0 (m.π σ 0) hσ.symm
  rw [Fin.sum_univ_five, M.root_product fixed full σ 0 (by decide),
    M.root_product fixed full σ 1 (by decide),M.root_product fixed full σ 2 (by decide),
    M.root_product fixed full σ 3 (by decide)] at h
  apply Complex.ofReal_injective
  push_cast
  apply mul_left_cancel₀ (mul_ne_zero
    (M.fixed_column_ne fixed full 0 (by decide)) (M.fixed_column_ne fixed full _ h4))
  linear_combination h

include M fixed full in
lemma fixed_weight : (m.x 4 : ℂ) * (M.A 4 4 ^ 2 + 4) = 1 := by
  have h := M.column 4 4
  simp only [mul_assoc,← pow_two,Fin.sum_univ_five,ite_true] at h
  rw [M.fixed_column fixed full 0 (by decide),M.fixed_column fixed full 1 (by decide),
    M.fixed_column fixed full 2 (by decide),M.fixed_column fixed full 3 (by decide)] at h
  linear_combination h

include fixed in
private lemma fixed_integer (i : Fin 5) : ∃ n : ℤ, (n:ℂ) = M.A 4 i := by
  apply integer_of_fixed_complex (M.integral 4 i)
  intro σ
  rw [M.action, fixed]

private lemma three_squares (u v w : ℤ) (h : u^2 + v^2 + w^2 = 3) :
    u^2 = 1 ∧ v^2 = 1 ∧ w^2 = 1 := by
  have small (z : ℤ) (hz : z^2 ≤ 3) : z^2 ≤ 1 := by
    have zlo : -1 ≤ z := by
      by_contra! g
      have : z ≤ -2 := by omega
      nlinarith
    have zhi : z ≤ 1 := by
      by_contra! g
      have : 2 ≤ z := by omega
      nlinarith
    nlinarith
  have hu := small u (by nlinarith [sq_nonneg v, sq_nonneg w])
  have hv := small v (by nlinarith [sq_nonneg u, sq_nonneg w])
  have hw := small w (by nlinarith [sq_nonneg u, sq_nonneg v])
  exact ⟨by linarith,by linarith,by linarith⟩

include M fixed full in
private lemma fixed_signs (one : M.A 4 4 ^ 2 = 1) : ∀ i, M.A 4 i ^ 2 = 1 := by
  obtain ⟨u,hu⟩ := M.fixed_integer fixed 1
  obtain ⟨v,hv⟩ := M.fixed_integer fixed 2
  obtain ⟨w,hw⟩ := M.fixed_integer fixed 3
  have h := M.square 4
  have hf := M.fixed_weight fixed full
  have q : M.A 4 4 ^ 2 + 4 = (m.x 4 : ℂ)⁻¹ :=
    (mul_left_cancel₀ (weight_ne (m := m) 4)) (hf.trans (mul_inv_cancel₀ (weight_ne _)).symm)
  rw [← q,Fin.sum_univ_five,M.unit,one,← hu,← hv,← hw] at h
  have e : (u:ℂ)^2 + (v:ℂ)^2 + (w:ℂ)^2 = 3 := by linear_combination h
  have eq : u^2 + v^2 + w^2 = 3 := by exact_mod_cast e
  obtain ⟨h1,h2,h3⟩ := three_squares u v w eq
  intro i
  fin_cases i
  · rw [show (⟨0,by decide⟩ : Fin 5) = 0 from rfl,M.unit,one_pow]
  · change M.A 4 1 ^ 2 = 1
    rw [← hu]
    exact_mod_cast h1
  · change M.A 4 2 ^ 2 = 1
    rw [← hv]
    exact_mod_cast h2
  · change M.A 4 3 ^ 2 = 1
    rw [← hw]
    exact_mod_cast h3
  · exact one

include M fixed full in
lemma fixed_parameters : ∃ n : ℤ, m.x 4 * ((n:ℝ)^2 + 4) = 1 ∧
    (n^2 = 1 → ∀ i, i ≠ 0 → 4 * m.x 0 ≤ m.x i) := by
  obtain ⟨n,hn⟩ := M.fixed_integer fixed 4
  refine ⟨n,?_,?_⟩
  · apply Complex.ofReal_injective
    push_cast
    rw [hn]
    exact M.fixed_weight fixed full
  · intro one i hi
    have sign := M.fixed_signs fixed full (by rw [← hn]; exact_mod_cast one)
    have lower := M.dim_lower_of_sign 4 sign i hi
    rw [← M.dim_weight i]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [lower]) (m.xpos 0).le

end CatLib.RankFive.OrdinaryMatrix
