/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:56:22 +08:00
-/
module

public import CatLib.NumberTheory.CyclotomicOutliers.RelativeDecay
public import CatLib.NumberTheory.CyclotomicOutliers.ConditionalMoment

/-! # Recovering sums of roots from conditional averages -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset
open scoped Classical
set_option maxHeartbeats 850000
variable {N M : ℕ} {x z : ℂ}
set_option backward.isDefEq.respectTransparency false
namespace Sample
variable (A : Sample N) {ι : Type*}

theorem conditional_fixed (hz : z ∈ R N) (prim : IsPrimitiveRoot z M) (hm : 0 < M)
    (h : x^M = 1) : A.conditional z x = x := by
  let := NeZero.of_pos hm
  obtain ⟨i,_,rfl⟩ := prim.eq_pow_of_pow_eq_one h
  have e (j) (hj : j ∈ A.fixing z) : A.g j (z^i) = z^i := by
    rw [map_pow,(mem_filter.mp hj).2]
  rw [conditional,sum_congr rfl e,sum_const,nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (A.fixing_pos hz).ne')]

theorem conditional_div (hz : z ∈ R N) {y : ℂ} (hy : y^N = 1)
    {b : ℝ} (h : ∑ i ∈ A.fixing z, ‖A.g i x‖ ≤ (A.fixing z).card * b) :
    ‖A.conditional z (x/y)‖ ≤ b := by
  have unit (i) : ‖A.g i y‖ = 1 := Complex.norm_eq_one_of_pow_eq_one
    (by rw [← map_pow,hy,map_one] : A.g i y ^ N = 1) A.pos.ne'
  rw [conditional,norm_div,Complex.norm_natCast,div_le_iff₀ (Nat.cast_pos.mpr (A.fixing_pos hz)),mul_comm b]
  apply (norm_sum_le _ _).trans
  simpa only [map_div₀,norm_div,unit,div_one] using h

theorem conditional_sum (s : Finset ι) (v : ι → ℂ) (c : ι → ℕ) (z y : ℂ) :
    A.conditional z ((∑ i ∈ s, c i * v i)/y) =
      ∑ i ∈ s, c i * A.conditional z (v i/y) := by
  simp only [conditional,sum_div,map_sum,map_div₀,map_mul,map_natCast,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- Group terms by their M-th powers. A single conditional average
recovers a whole group up to error one when r bounds the coefficient sum. -/
theorem fiber_bound (s : Finset ι) (v : ι → ℂ) (c : ι → ℕ) (root : ∀ i, v i ^ N = 1)
    (hz : z ∈ R N) (prim : IsPrimitiveRoot z M) (hm : 0 < M)
    {r : ℕ} (hr : 0 < r) (mass : ∑ i ∈ s, c i ≤ r)
    (small : ∀ p : ℕ, p.Prime → p ≤ r → p ∣ M)
    {b : ℝ} (h : ∑ i ∈ A.fixing z, ‖A.g i (∑ j ∈ s, c j * v j)‖ ≤ (A.fixing z).card * b)
    (l : ι) : ‖∑ i ∈ s.filter (fun i => v i ^ M = v l ^ M), c i * v i‖ ≤ b+1 := by
  have cond := A.conditional_div hz (root l) h
  rw [conditional_sum] at cond
  have norm := Complex.norm_eq_one_of_pow_eq_one (root l) A.pos.ne'
  have nz := norm_ne_zero_iff.mp (norm.trans_ne one_ne_zero : ‖v l‖ ≠ 0)
  let y := fun i => v i / v l
  have err (i) : ‖(if v i ^ M = v l ^ M then (c i:ℂ) * v i else 0) / v l -
      c i * A.conditional z (y i)‖ ≤ (c i:ℝ) / r := by
    have a : y i ^ N = 1 := by unfold y; rw [div_pow,root,root,div_one]
    have eq : y i ^ M = 1 ↔ v i ^ M = v l ^ M := by
      unfold y
      rw [div_pow,div_eq_one_iff_eq (pow_ne_zero M nz)]
    split
    · rename_i e
      rw [A.conditional_fixed hz prim hm (eq.mpr e),mul_div_assoc,show y i = v i/v l from rfl,
        sub_self,norm_zero]
      positivity
    rename_i ne
    have decay := A.relative_decay r hm small hz prim.pow_eq_one (root_mem a)
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨_,A.pos,a⟩) (mt eq.mp ne)
    rw [zero_div,zero_sub,norm_neg,norm_mul,Complex.norm_natCast,div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left
      ((le_div_iff₀ (Nat.cast_pos.mpr hr)).mpr (by rwa [mul_comm])) (by positivity)
  rw [sum_filter,← div_one ‖_‖,← norm,← norm_div,sum_div,norm]
  refine (norm_le_norm_sub_add _ (∑ i ∈ s, c i * A.conditional z (v i / v l))).trans ?_
  rw [← sum_sub_distrib,add_comm b]
  refine add_le_add ((norm_sum_le _ _).trans ((sum_le_sum fun i _ => err i).trans ?_)) cond
  rw [← sum_div,← Nat.cast_sum,div_le_one (Nat.cast_pos.mpr hr)]
  exact_mod_cast mass

end Sample
end CatLib.CyclotomicMean
