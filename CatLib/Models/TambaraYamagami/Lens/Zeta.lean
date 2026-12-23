/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 07:17:38 +08:00
-/
module

public import CatLib.Algebra.Bicharacter.NormalizedGauss
public import CatLib.Models.TambaraYamagami.Lens.Spectrum

/-! # Turaev–Vainerman, the normalized refinement sum and its eighth power -/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami.Lens
open Bicharacter
open scoped Classical ComplexConjugate
attribute [local instance] Bicharacter.refinementCount
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {A : Type*} [AddCommGroup A] [Fintype A] (χ : A → A → ℂˣ)
section
variable [IsNondegenerateBicharacter χ]

def zeta (n : ℕ) : ℂ := (∑ q : Refinements χ, gamma χ q.val 1 ^ n) / scale χ n

theorem gamma_shift (q : Refinements χ) (a : A) :
    gamma χ (parameters χ q a).val 1 = gamma χ q.val 1 / (q.val a : ℂ) := by
  change gamma χ (shift χ q a).val 1 = _
  simp only [gamma,gauss,pow_one,shift_sum]
  rw [div_right_comm]

/-- Formula (3) for an arbitrary choice of refinement. -/
theorem zeta_formula (q : Refinements χ) (n : ℕ) :
    zeta χ n = conj (gamma χ q.val n) * gamma χ q.val 1 ^ n := by
  rw [zeta,← (parameters χ q).sum_comp]
  have e (a : A) : gamma χ (parameters χ q a).val 1 ^ n =
      conj ((q.val a : ℂ)^n) * gamma χ q.val 1 ^ n := by
    rw [gamma_shift,div_pow,div_eq_mul_inv,← inv_pow,Complex.inv_eq_conj (q.property.norm _),
      map_pow,mul_comm]
  simp_rw [e]
  rw [← Finset.sum_mul,← map_sum]
  unfold gamma
  rw [map_div₀,Complex.conj_ofReal,div_mul_eq_mul_div]
  rfl

theorem zeta_eight (n : ℕ) : zeta χ n = 0 ∨ zeta χ n ^ 8 = 1 := by
  obtain ⟨q,h⟩ := homogeneous_refinement χ
  have w := q.property.gamma_eight h 1 (fun a ha => by
    rw [mem_radical,one_smul] at ha
    rw [ha,q.property.zero,one_pow])
  rw [zeta_formula χ q]
  rcases q.property.gamma_cases h n with a|a
  · left;rw [a,map_zero,zero_mul]
  right
  rw [mul_pow,← map_pow,a,map_one,one_mul,← pow_mul,mul_comm,pow_mul,w,one_pow]

theorem zeta_one : zeta χ 1 = 1 := by
  obtain ⟨q,_⟩ := homogeneous_refinement χ
  rw [zeta_formula χ q,pow_one,mul_comm,Complex.mul_conj',gamma_one,Complex.ofReal_one,one_pow]

theorem zeta_multiple {n : ℕ} (dv : 8*Fintype.card A ∣ n) : zeta χ n = 1 := by
  obtain ⟨q,h⟩ := homogeneous_refinement χ
  have w := q.property.gamma_eight h 1 (fun a ha => by
    rw [mem_radical,one_smul] at ha
    rw [ha,q.property.zero,one_pow])
  rw [zeta_formula χ q,gamma_trivial χ q ((Nat.mul_dvd_mul_right (by decide : 2 ∣ 8) _).trans dv),
    map_one,one_mul]
  exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one w).trans
    ((dvd_mul_right _ _).trans dv))

theorem zeta_zero_iff (q : Refinements χ) (n : ℕ) :
    zeta χ n = 0 ↔ ∃ a, n • a = 0 ∧ q.val a ^ n ≠ 1 := by
  have ne : gamma χ q.val 1 ≠ 0 := norm_pos_iff.mp (by rw [gamma_one];norm_num)
  rw [zeta_formula χ q,mul_eq_zero,or_iff_left (pow_ne_zero _ ne),map_eq_zero_iff _ (by exact
    (starRingEnd ℂ).injective),← q.property.zero_iff χ n]
  rw [gamma,div_eq_zero_iff,or_iff_left (by exact_mod_cast (scale_pos χ n).ne')]

end

theorem spectrum_zeta (τ : ℂ) [IsParameterPair χ τ] (n : ℕ) :
    spectrum χ τ n = (τ * scale χ 1)^n * (scale χ n * zeta χ n) := by
  have e (q : Refinements χ) : square χ τ q = τ * scale χ 1 * gamma χ q.val 1 := by
    have ne : (scale χ 1 : ℂ) ≠ 0 := by exact_mod_cast (scale_pos χ 1).ne'
    rw [gamma,mul_assoc,mul_div_cancel₀ _ ne]
    simp [gauss,square]
  have ne : (scale χ n : ℂ) ≠ 0 := by exact_mod_cast (scale_pos χ n).ne'
  rw [zeta,mul_div_cancel₀ _ ne,Finset.mul_sum,spectrum]
  exact Finset.sum_congr rfl fun q _ => by rw [e,mul_pow]

end CatLib.TambaraYamagami.Lens
