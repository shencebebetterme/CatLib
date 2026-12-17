/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:59:04 +08:00
-/
module

public import CatLib.Modular.WZW.Vacuum

/-! # Positive normalization and total dimension

The phase of the positive-exponent Weyl formula cancels against the
factors `2i` in the denominator. The norm of the vacuum row determines
the sum of squared quantum dimensions.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open Weight AlternatingFourier
open scoped Classical

variable (t : DynkinType) (k : ℕ)

/-- The real sine product for the normalized vacuum row. -/
def vacuumEntry (a : Weight t k) : ℝ :=
  (2 : ℝ) ^ t.positiveCount / Real.sqrt (Fintype.card (t.LevelGroup k)) *
    ∏ i, Real.sin (Real.pi * a.rootValue i / t.shiftedLevel k)

theorem vacuumEntry_pos (a : Weight t k) : 0 < t.vacuumEntry k a :=
  mul_pos (div_pos (by positivity) (Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)))
    (Finset.prod_pos fun i _ => a.rootSine_pos i)

/-- Positivity fixes the phase in the Kac–Peterson formula. -/
theorem normalizedS_vacuum (a : Weight t k) :
    t.normalizedS k (vacuum t k) a = (t.vacuumEntry k a : ℂ) := by
  have hc : Fintype.card t.PositiveRoot = t.positiveCount :=
    @Set.fintypeCard_eq_ncard _ {i | (t.base ℝ).IsPos i} t.positiveRootFintype
  have hf (i : t.PositiveRoot) :
      a.quantumFactor i = (2 * Complex.I) *
        (Real.sin (Real.pi * a.rootValue i / t.shiftedLevel k) : ℂ) := by
    rw [quantumFactor_eq, weylQuantumFactor, Complex.exp_ofReal_mul_I, ← Complex.cos_sub_sin_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  rw [normalizedS_vacuum_product, weylScale, vacuumEntry]
  simp only [hf, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hc,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat,
    Complex.ofReal_prod]
  rw [div_mul_eq_mul_div, ← mul_assoc, ← mul_pow, ← mul_pow,
    show -Complex.I * (2 * Complex.I) = 2 by
    linear_combination -2 * Complex.I_mul_I]
  ring

/-- The numerical global dimension of the WZW data. -/
def globalDimension : ℝ := ∑ a : Weight t k, a.qdim ^ 2

/-- The square of the vacuum entry times the global dimension is one. -/
theorem globalDimension_mul :
    t.globalDimension k * (t.vacuumEntry k (vacuum t k)) ^ 2 = 1 := by
  let S := t.normalizedS k
  let o := vacuum t k
  let v := t.vacuumEntry k o
  have h (a : Weight t k) : S o a = (a.qdim * v : ℝ) := by
    rw [Complex.ofReal_mul]
    exact (t.normalizedS_symmetric k _ _).trans <| by
      rw [show (v : ℂ) = S o o from (t.normalizedS_vacuum k _).symm]
      exact (div_eq_iff (t.normalizedS_vacuum_ne_zero k _)).mp (t.normalizedS_qdim k _)
  have e : ∑ a, S o a * star (S o a) = 1 := by
    change (S * star S) o o = 1
    rw [Matrix.mem_unitaryGroup_iff.mp (t.normalizedS_unitary k), Matrix.one_apply_eq]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_one, ← e, globalDimension, Finset.sum_mul, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, mul_pow]

end CatLib.WZW.DynkinType
