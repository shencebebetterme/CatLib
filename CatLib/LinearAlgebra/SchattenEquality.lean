/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:27:14 +08:00
-/
module

public import CatLib.LinearAlgebra.SchattenBasic

/-! # Extremal norm ratios and partial isometries

Finite tracial version of Liu–Palcoux–Wu, Corollary 4.2.
Both extremal ratios force every nonzero singular value to be the
operator norm, equivalently the element is a multiple of a partial isometry.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsPositiveTrace
open Finset WeightedLp
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    {t : A →ₗ[ℂ] ℂ} (ht : IsPositiveTrace t) [FiniteDimensional ℂ A]

theorem schatten_one_le (x : A) : ht.schatten 1 x ≤ ht.schatten 0 x * ht.size x := by
  rw [ht.schatten_one,ht.size_eq,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_comm (ht.schatten 0 x)]
  exact mul_le_mul_of_nonneg_left (ht.singular_le x i) ((ht.expansion x).frame.mass_pos ht i).le

theorem schatten_two_sum (x : A) : ht.schatten (1/2) x ^ 2 =
    ∑ i, (ht.expansion x).frame.mass t i * (ht.expansion x).value i ^ 2 := by
  rw [schatten,lp_two_sq ((ht.expansion x).frame.mass_pos ht)]
  simp_rw [SingularExpansion.norm_coeff]

theorem one_eq_iff_constant (x : A) :
    ht.schatten 1 x = ht.schatten 0 x * ht.size x ↔
      ∀ i, (ht.expansion x).value i = ht.schatten 0 x := by
  rw [ht.schatten_one,ht.size_eq,mul_sum]
  simp_rw [mul_comm (ht.schatten 0 x)]
  rw [sum_eq_sum_iff_of_le (fun i _ => mul_le_mul_of_nonneg_left (ht.singular_le x i)
    ((ht.expansion x).frame.mass_pos ht i).le)]
  simp only [mem_univ,forall_true_left]
  exact forall_congr' fun i => (mul_right_inj' ((ht.expansion x).frame.mass_pos ht i).ne')

theorem two_eq_iff_constant (x : A) :
    ht.schatten (1/2) x ^ 2 = ht.schatten 0 x * ht.schatten 1 x ↔
      ∀ i, (ht.expansion x).value i = ht.schatten 0 x := by
  let D := ht.expansion x
  rw [ht.schatten_two_sum,ht.schatten_one,mul_sum]
  have k (i : D.Index) (r : ℝ) : D.frame.mass t i * D.value i ^ 2 ≤
      r * (D.frame.mass t i * D.value i) ↔ D.value i ≤ r := by
    rw [sq,← mul_assoc,mul_comm r,mul_le_mul_iff_right₀
      (mul_pos (D.frame.mass_pos ht i) (D.pos i))]
  rw [sum_eq_sum_iff_of_le (fun i _ => (k i _).mpr (ht.singular_le _ _))]
  simp only [mem_univ,forall_true_left]
  refine forall_congr' fun i => ?_
  rw [sq,← mul_assoc,mul_comm (ht.schatten 0 x)]
  exact mul_right_inj' (mul_pos (D.frame.mass_pos ht i) (D.pos i)).ne'

theorem partial_of_constant {x : A} (h : ∀ i, (ht.expansion x).value i = ht.schatten 0 x) :
    ∃ u, u * star u * u = u ∧ x = (ht.schatten 0 x : ℂ) • u := by
  let D := ht.expansion x
  refine ⟨D.frame.combine 1,?_,?_⟩
  · rw [mul_assoc,D.frame.unitary_coefficients (fun i => by simp),D.frame.combine_initial]
  · rw [← map_smul]
    suffices (ht.schatten 0 x : ℂ) • (1 : D.Index → ℂ) = D.coeff by rw [this,D.combine]
    exact funext fun i => by rw [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,
      SingularExpansion.coeff,h]

theorem schatten_partial_iff (x : A) :
    ht.schatten (1/2) x ^ 2 = ht.schatten 0 x * ht.schatten 1 x ↔
      ∃ (c : ℂ) (u : A), u * star u * u = u ∧ x = c • u := by
  constructor
  · exact fun h => ⟨_,ht.partial_of_constant ((ht.two_eq_iff_constant x).mp h)⟩
  rintro ⟨c,u,h,rfl⟩
  by_cases n : u = 0
  · rw [n,smul_zero,ht.schatten_zero (by norm_num),ht.schatten_zero (by simp)]
    simp
  rw [ht.schatten_smul (by norm_num),ht.schatten_smul (by simp),
    ht.schatten_smul (by simp),mul_pow,ht.schatten_two,
    ht.schatten_partial h n (by simp),ht.schatten_partial h n (by simp),
    Real.rpow_zero,Real.rpow_one]
  ring

theorem support_partial_iff (x : A) :
    ht.schatten 1 x = ht.schatten 0 x * ht.size x ↔
      ∃ (c : ℂ) (u : A), u * star u * u = u ∧ x = c • u := by
  rw [← ht.schatten_partial_iff,ht.one_eq_iff_constant,ht.two_eq_iff_constant]

end CatLib.IsPositiveTrace
