/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:21:00 +08:00
-/
module

public import CatLib.Modular.VafaDimensionBound

/-! # The dimension bound on the multiplicative central charge -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory CatLib.Vafa
open scoped Classical

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C]
  [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)] (r : RibbonStructure C)
  (hm : r.IsModular k)
local notation "I" => SimpleClass C

/-- A bound on the least common order of the diagonal entries gives
a period of the twist matrix with the same divisibility bound. -/
theorem exists_twistMatrix_period_of_integral {x : k}
    (bound : IsIntegral ℤ (x / (Finset.univ.lcm fun i : I => orderOf (twistUnit k r i) : ℕ))) :
    ∃ N : ℕ, 0 < N ∧ (Matrix.diagonal (twistScalar k r)) ^ N = 1 ∧ IsIntegral ℤ (x / N) := by
  let N := Finset.univ.lcm fun i : I => orderOf (twistUnit k r i)
  refine ⟨N, Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i _ =>
    (twistUnit_isOfFinOrder k r i).orderOf_pos.ne'), ?_, bound⟩
  have period (i : I) : twistScalar k r i ^ N = 1 := congrArg Units.val
    (orderOf_dvd_iff_pow_eq_one.mp (Finset.dvd_lcm (Finset.mem_univ i)) : twistUnit k r i ^ N = 1)
  rw [Matrix.diagonal_pow, ← Matrix.diagonal_one]
  exact congrArg Matrix.diagonal (funext period)

/-- A matrix period with the algebraic-integer bound of EGNO 8.18.2(i)
under the squared-dimension divisibility used in its proof. -/
theorem exists_twistMatrix_period {z : k} (hz : z^2 = ∑ i : I, ribbonSimpleDimensionOver k r i ^ 2)
    (codes : ∀ i : I, IsIntegral ℤ ((∑ j : I, ribbonSimpleDimensionOver k r j ^ 2) /
      ribbonSimpleDimensionOver k r i ^ 2)) :
    ∃ N : ℕ, 0 < N ∧ (Matrix.diagonal (twistScalar k r)) ^ N = 1 ∧ IsIntegral ℤ (z^5 / N) :=
  exists_twistMatrix_period_of_integral k r (twistPeriod_divides_five_halves k r hz codes)

include hm in
/-- EGNO 8.18.2(ii). The order of either normalized Gauss sum divides
`4 · rank(C) · D^(5/2)` in the algebraic integers. Choosing either
square root in the normalization gives the same divisibility assertion. -/
theorem centralChargeOrder_divides_five_halves {z : k}
    (hz : z^2 = ∑ i : I, ribbonSimpleDimensionOver k r i ^ 2) :
    IsIntegral ℤ (4 * (Fintype.card I : k) * z^5 / (orderOf (positiveGaussSum k r / z) : ℕ)) := by
  let N := Finset.univ.lcm fun i : I => orderOf (twistUnit k r i)
  have pos : N ≠ 0 := Finset.lcm_ne_zero_iff.mpr fun i _ => (twistUnit_isOfFinOrder k r i).orderOf_pos.ne'
  have period (i : I) : twistScalar k r i ^ N = 1 := by
    have e : twistUnit k r i ^ N = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (Finset.dvd_lcm (Finset.mem_univ i))
    exact congrArg Units.val e
  let n := orderOf (positiveGaussSum k r / z)
  have nz : n ≠ 0 := (normalizedGaussSum_isOfFinOrder k r hm hz).orderOf_pos.ne'
  have dvd : n ∣ 4 * Fintype.card I * N :=
    orderOf_dvd_iff_pow_eq_one.mpr (normalizedGaussSum_pow_eq_one k r hm hz period)
  obtain ⟨q, eq⟩ := dvd
  have e : (4 : k) * (Fintype.card I : k) * N = (n : k) * (q : k) := by exact_mod_cast eq
  have ratio : 4 * (Fintype.card I : k) * z^5 / n = (q : k) * (z^5 / N) := by
    field_simp [Nat.cast_ne_zero.mpr nz, Nat.cast_ne_zero.mpr pos]
    linear_combination z^5 * e
  rw [ratio]
  exact (isIntegral_natCast (R := ℤ) (B := k) q).mul (modular_twistPeriod_divides_five_halves k r hm hz)

end CatLib.FusionCenter
