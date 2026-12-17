/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 03:06:07 +08:00
-/
module

public import Mathlib.Order.WellQuasiOrder
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Order.Bounds.Basic

/-! # Fixed-length sums of unit fractions

A solution cannot be strictly smaller than another solution in the
product order. Dickson's lemma therefore gives finiteness without any
choice of ordering of the denominators.
-/

@[expose] public section
namespace CatLib
open scoped Classical

variable (I : Type*) [Fintype I]

/-- The positive denominator vectors with `∑ᵢ 1/qᵢ = t` form a finite set. -/
theorem finite_unitFraction_solutions (t : ℚ) :
    {q : I → ℕ | (∀ i, 0 < q i) ∧ ∑ i, (q i : ℚ)⁻¹ = t}.Finite := by
  refine IsAntichain.finite_of_wellQuasiOrdered (r := (· ≤ ·)) ?_ wellQuasiOrdered_le
  intro f hf g hg ne le
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  have strict : ∑ j, (g j : ℚ)⁻¹ < ∑ j, (f j : ℚ)⁻¹ := by
    apply Finset.sum_lt_sum
    · intro j _
      exact (inv_le_inv₀ (by exact_mod_cast hg.1 j) (by exact_mod_cast hf.1 j)).mpr
        (by exact_mod_cast le j)
    · refine ⟨i, Finset.mem_univ _, ?_⟩
      exact (inv_lt_inv₀ (by exact_mod_cast hg.1 i) (by exact_mod_cast hf.1 i)).mpr
        (by exact_mod_cast lt_of_le_of_ne (le i) hi)
  exact (ne_of_lt strict) (hg.2.trans hf.2.symm)

/-- If each positive `mᵢ` divides `D = ∑ᵢ mᵢ` and one `mᵢ = 1`,
then `D` is bounded in terms of the number of summands alone. -/
theorem exists_bound_of_dvd_sum :
    ∃ B : ℕ, ∀ m : I → ℕ, (∀ i, 0 < m i) → (∃ i, m i = 1) →
      (∀ i, m i ∣ ∑ j, m j) → ∑ j, m j ≤ B := by
  obtain ⟨B,hB⟩ := ((finite_unitFraction_solutions I 1).biUnion
    (fun q _ => Set.finite_range q)).bddAbove
  refine ⟨B,fun m pos unit divides => ?_⟩
  obtain ⟨i,hi⟩ := unit
  let D := ∑ j, m j
  have dp : 0 < D := Finset.sum_pos (fun i _ => pos i) (Finset.univ_nonempty_iff.mpr ⟨i⟩)
  choose q hq using divides
  have qp (j) : 0 < q j := by
    apply Nat.pos_of_ne_zero
    intro z
    exact dp.ne' (by rw [show D = _ from hq j,z,mul_zero])
  have sum : ∑ j, (q j : ℚ)⁻¹ = 1 := by
    have d : (D : ℚ) ≠ 0 := by positivity
    have eq (j : I) : (q j : ℚ)⁻¹ = (m j : ℚ)/D := by
      apply (eq_div_iff d).mpr
      rw [show D = _ from hq j,Nat.cast_mul,mul_left_comm,
        inv_mul_cancel₀ (by exact_mod_cast (qp j).ne'),mul_one]
    simp_rw [eq]
    rw [← Finset.sum_div,← Nat.cast_sum]
    exact div_self d
  apply hB
  exact Set.mem_biUnion ⟨qp,sum⟩ ⟨i,by simpa [hi] using (hq i).symm⟩

end CatLib
