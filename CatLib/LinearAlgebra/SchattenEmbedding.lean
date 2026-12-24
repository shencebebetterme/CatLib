/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 21:23:24 +08:00
-/
module

public import CatLib.LinearAlgebra.SchattenHolder

/-! # Finite measure comparisons for reciprocal exponents

Hölder compares two Schatten norms using the trace of the unit.
For atomic measures whose atoms all have mass at least one, the
opposite comparison needs no factor.
-/

@[expose] public section
noncomputable section
namespace CatLib
open Finset
set_option maxHeartbeats 450000

namespace WeightedLp
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] {w : I → ℝ}
    {a b : ℝ}

theorem lp_le_of_atoms (h : ∀ i, 1 ≤ w i) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (e : a ≤ b) (f : I → E) : lp w a f ≤ lp w b f := by
  have hw (i) := zero_lt_one.trans_le (h i)
  obtain ⟨d,hd,c⟩ := density hw (ha.1.trans e) f
  refine lp_le_of_density hw ha (lp_nonneg hw _ _) hd (fun i =>
    (c i).trans (mul_le_mul_of_nonneg_left ?_ (lp_nonneg hw _ _)))
  have hi : d i ≤ 1 := calc
    d i ≤ w i * d i := le_mul_of_one_le_left (hd.1 i) (h i)
    _ ≤ ∑ j, w j * d j := single_le_sum (f := fun j => w j * d j)
      (fun j _ => mul_nonneg (hw j).le (hd.1 j)) (mem_univ i)
    _ ≤ 1 := hd.2
  rcases (hd.1 i).eq_or_lt with k | k
  · rcases e.eq_or_lt with r | r
    · rw [r]
    rw [← k,Real.zero_rpow (ha.1.trans_lt r).ne']
    exact Real.rpow_nonneg (le_refl _) _
  exact Real.rpow_le_rpow_of_exponent_ge k hi e

end WeightedLp

namespace IsPositiveTrace
attribute [local irreducible] schatten
variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    [FiniteDimensional ℂ A] {t : A →ₗ[ℂ] ℂ} (ht : IsPositiveTrace t)
    {a b : ℝ}

theorem schatten_embed (ha : 0 ≤ a) (hb : b ≤ 1) (e : a ≤ b) (x : A) :
    ht.schatten b x ≤ (t 1).re ^ (b-a) * ht.schatten a x := by
  by_cases n : (1 : A) = 0
  · rw [show x = 0 from by rw [← one_mul x,n,zero_mul],ht.schatten_zero ⟨ha.trans e,hb⟩,
      ht.schatten_zero ⟨ha,e.trans hb⟩,mul_zero]
  have h := ht.product_holder (sub_nonneg.mpr e) ha hb (sub_add_cancel b a) 1 x
  rwa [one_mul,ht.schatten_partial (by simp) n
    ⟨sub_nonneg.mpr e,(sub_le_self _ ha).trans hb⟩,star_one,one_mul] at h

end IsPositiveTrace
end CatLib
