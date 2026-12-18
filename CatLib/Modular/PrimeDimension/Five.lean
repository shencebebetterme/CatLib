/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:24:56 +08:00
-/
module

public import CatLib.Modular.PrimeDimension.Orbits

/-! # The two exceptional weights in dimension five -/

@[expose] public section
noncomputable section
namespace CatLib.Codegree

open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace PrimeData
variable {I : Type*} [Fintype I] (A : PrimeData I 5)
    (units : A.ones.card = 2) (others : A.other.card = 2)
include units others

theorem golden :
    ∃ i j, i ≠ j ∧ A.other = {i,j} ∧ A.w i + A.w j = 3 ∧ A.w i*A.w j = 1 := by
  obtain ⟨i,j,ne,e⟩ := Finset.card_eq_two.mp others
  have mass := A.mass
  rw [units,e,Finset.sum_pair ne] at mass
  norm_num at mass
  have sum : A.w i + A.w j = 3 := by linarith
  have inv (σ : ℂ ≃ₐ[ℚ] ℂ) (k : I) : k ∈ A.other ↔ A.perm σ k ∈ A.other := by
    rw [A.mem_other,A.mem_other,ne_eq,ne_eq,A.invariant]
  have low := product_ge_one (s := A.other) A.w (fun k _ => A.integral k)
    (fun k _ => (A.weight k).ne') (fun σ => ⟨_,inv σ,A.weight_perm σ⟩)
  have high : 1 ≤ ∏ k ∈ A.other, |A.w k-1| := by
    apply product_ge_one (fun k => A.w k-1)
    · intro k _
      rw [Complex.ofReal_sub,Complex.ofReal_one]
      exact (A.integral k).sub isIntegral_one
    · exact fun k hk => sub_ne_zero.mpr ((A.mem_other k).mp hk)
    · exact fun σ => ⟨_,inv σ,fun k => by simp [A.weight_perm]⟩
  rw [e,Finset.prod_pair ne,abs_of_pos (A.weight i),abs_of_pos (A.weight j)] at low
  rw [e,Finset.prod_pair ne,← abs_mul] at high
  refine ⟨i,j,ne,e,sum,le_antisymm ?_ low⟩
  rcases le_abs.mp high with h|h
  · nlinarith [sq_nonneg (A.w i-A.w j),congrArg (· ^ 2) sum]
  · nlinarith

theorem sum_codegrees : ∑ i, 5/A.w i = 25 := by
  obtain ⟨i,j,ne,e,sum,prod⟩ := A.golden units others
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => A.w k = 1)]
  change ∑ k ∈ A.ones, 5/A.w k + ∑ k ∈ A.other, 5/A.w k = 25
  rw [Finset.sum_congr (s₁ := A.ones) rfl (show ∀ k ∈ A.ones, 5/A.w k = (fun _ => (5:ℝ)) k
    from fun k hk => by rw [(A.mem_ones k).mp hk,div_one]),Finset.sum_const,units,e,
      Finset.sum_pair ne,div_add_div _ _ (A.weight i).ne' (A.weight j).ne',prod]
  norm_num
  linarith

end PrimeData

end CatLib.Codegree
