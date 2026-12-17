/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 02:21:21 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CayleyIdentity
public import CatLib.FusionCategory.Frobenius.IntegralPolarization

/-! # Normalized averaging on matrix polynomials

An integral polynomial of arbitrary degree can be averaged against the
`n`th determinant power with a logarithmic loss. The bound depends only
on the matrix size and the chosen determinant power.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Cayley
open Finset MvPolynomial Fischer Polarization
open scoped NNReal Matrix
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {K : Type*} [Field K] {d n p B : ℕ}

theorem normalization_ne_zero (d n : ℕ) : normalization d n ≠ 0 :=
  prod_ne_zero_iff.mpr fun i _ => (Nat.ascFactorial_pos i n).ne'

theorem normalization_bound (p : ℕ) (h : d+n ≤ B) :
    (normalization d n).factorization p ≤
      (d*n).factorial.factorization p + d * Nat.log p B := by
  have hn (i : ℕ) : (i+n).choose n ≠ 0 := (Nat.choose_pos (Nat.le_add_left _ _)).ne'
  have hd : n.factorial ^ d ∣ (d*n).factorial := by
    simpa using Nat.prod_factorial_dvd_factorial_sum (range d) (fun _ => n)
  simp only [normalization, Nat.ascFactorial_eq_factorial_mul_choose, prod_mul_distrib,
    prod_const, card_range]
  rw [Nat.factorization_mul (pow_ne_zero _ (Nat.factorial_ne_zero _))
      (prod_ne_zero_iff.mpr (fun i _ => hn i)), Finsupp.add_apply,
    Nat.factorization_prod (fun i _ => hn i), Finsupp.finsetSum_apply]
  apply Nat.add_le_add ((Nat.factorization_le_iff_dvd (pow_ne_zero _ (Nat.factorial_ne_zero _))
    (Nat.factorial_ne_zero _)).mpr hd p)
  calc
    _ ≤ ∑ _ ∈ range d, Nat.log p B := sum_le_sum fun i hi =>
      Nat.factorization_choose_le_log.trans <|
        Nat.log_mono_right ((Nat.add_le_add_right (mem_range.mp hi).le _).trans h)
    _ = _ := by simp

theorem weight_bound (p : ℕ) (a : (Fin d × Fin d) →₀ ℕ) (ha : a.degree = d*n)
    (h : d + n ≤ B) (h' : d*n ≤ B) :
    (normalization d n).factorization p ≤
      (weight a).factorization p + (d*d+d) * Nat.log p B := by
  have he := Nat.multinomial_spec univ a
  rw [← Finsupp.degree_eq_sum, ha] at he
  have hf := multinomial_bound p univ a
  rw [← Finsupp.degree_eq_sum, ha, card_univ, Fintype.card_prod, Fintype.card_fin] at hf
  refine (normalization_bound p h).trans ?_
  rw [← he, show (∏ i, (a i).factorial) = weight a from rfl,
    Nat.factorization_mul (weight_pos a).ne' (Nat.multinomial_pos _ _).ne',
    Finsupp.add_apply, Nat.add_mul, ← add_assoc]
  exact Nat.add_le_add_right (Nat.add_le_add_left (hf.trans
    (Nat.mul_le_mul_left _ (Nat.log_mono_right h'))) _) _

def average (d n : ℕ) : Poly (Fin d) K →ₗ[K] K :=
  (normalization d n : K)⁻¹ • inner (D (Fin d) K ^ n)

theorem average_apply (f : Poly (Fin d) K) :
    average d n f = (normalization d n : K)⁻¹ * inner (D (Fin d) K ^ n) f := rfl

theorem average_right (g : Matrix (Fin d) (Fin d) K) (f : Poly (Fin d) K) :
    average d n (right g f) = g.det ^ n * average d n f := by
  rw [average_apply, ← right_adjoint, map_pow (right _), right_D, Matrix.det_transpose,
    smul_pow, map_smul, LinearMap.smul_apply, smul_eq_mul, average_apply, mul_left_comm]

theorem homogeneous_D (d : ℕ) : (D (Fin d) K).IsHomogeneous d := by
  rw [D, Matrix.det_apply']
  refine IsHomogeneous.sum _ _ _ fun σ _ => ?_
  rw [← map_intCast (C : K →+* Poly (Fin d) K)]
  apply IsHomogeneous.C_mul
  simpa using IsHomogeneous.prod univ (fun i => generic (Fin d) K (σ i) i)
    (fun _ => 1) (fun i _ => isHomogeneous_X K (σ i, i))

variable [CharZero K] {w : AbsoluteValue K ℝ≥0}

theorem average_D (d n : ℕ) : average d n (D (Fin d) K ^ n) = 1 := by
  rw [average_apply, inner_D_pow, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr
    (normalization_ne_zero _ _))]

theorem integral_D (hw : IsNonarchimedean w) (d : ℕ)
    (a : (Fin d × Fin d) →₀ ℕ) : w ((D (Fin d) K).coeff a) ≤ 1 := by
  rw [D, Matrix.det_apply', coeff_sum]
  refine sum_unit hw fun σ _ => ?_
  rw [← map_intCast (C : K →+* Poly (Fin d) K), coeff_C_mul, map_mul]
  apply mul_le_one'
  · refine hw.apply_intCast_le_one (by simp) (map_one w) fun x => ?_
    refine (pow_left_inj₀ (by positivity) (by positivity) (by decide : (2 : ℕ) ≠ 0)).mp ?_
    rw [← map_pow, ← map_pow, neg_sq]
  · change w ((∏ i, (monomial (Finsupp.single (σ i, i) 1) 1 : Poly (Fin d) K)).coeff a) ≤ 1
    rw [← monomial_sum_one, coeff_monomial]
    split <;> simp

theorem average_bound (hw : IsNonarchimedean w) (hp : p.Prime) (hwp : w p < 1)
    (h : d+n ≤ B) (h' : d*n ≤ B) {f : Poly (Fin d) K}
    (hf : ∀ a, w (f.coeff a) ≤ 1) :
    w ((p : K) ^ ((d*d+d) * Nat.log p B) * average d n f) ≤ 1 := by
  rw [average_apply]
  conv_lhs =>
    arg 2
    rhs
    rhs
    arg 2
    rw [as_sum f]
  rw [map_sum, mul_sum, mul_sum]
  refine sum_unit hw fun a _ => ?_
  rw [inner_symm, inner_monomial]
  by_cases ha : a.degree = d*n
  · have ht := pow_coeff hw (integral_D hw d) n a
    have hn := normalization_ne_zero d n
    have hh := weight_bound p a ha h h'
    rw [map_mul, map_mul, map_inv₀, map_mul, map_mul, map_pow,
      nat_value hw hp hwp hn, nat_value hw hp hwp (weight_pos a).ne']
    have hle := pow_le_pow_of_le_one (by positivity) hwp.le hh
    rw [pow_add] at hle
    rw [← mul_assoc, mul_comm _ ((w p ^ _)⁻¹), mul_assoc,
      inv_mul_le_iff₀ (by exact pow_pos (w.pos (Nat.cast_ne_zero.mpr hp.ne_zero)) _), mul_one]
    calc
      _ ≤ w p ^ ((d*d+d) * Nat.log p B) * (w p ^ (weight a).factorization p) := by
        gcongr
        exact (mul_le_of_le_one_left' (hf a)).trans (mul_le_of_le_one_right' ht)
      _ ≤ _ := by rw [mul_comm]; exact hle
  · rw [((homogeneous_D d).pow n).coeff_eq_zero ha]
    simp

end CatLib.Frobenius.Cayley
