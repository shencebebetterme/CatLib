/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:11:17 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.DegreeThree

/-! # Negative conjugates among the five small houses -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset
open scoped Classical
set_option maxHeartbeats 850000
variable {N M : ℕ} {x z : ℂ}
set_option backward.isDefEq.respectTransparency false
/-- If taking the negative never occurs, the two remaining roots have
an integral sum. Its square must satisfy a quadratic equation. -/
theorem negative_of_quartic {a b : ℤ} (hx : IsIntegral ℤ x)
    (moving : ∃ τ : Aut, τ x ≠ x)
    (eq : (x^2)^2 - a*x^2 + b = 0)
    (no : ∀ k : ℤ, (k^2-a)^2 ≠ 4*b) :
    ∃ σ : Aut, σ x = -x := by
  by_contra! neg
  obtain ⟨τ,ne⟩ := moving
  have pair (σ : Aut) : σ x = x ∨ (σ x)^2 + x^2 = a := by
    have q := congrArg σ eq
    simp only [map_add,map_sub,map_mul,map_pow,map_intCast,map_zero] at q
    have prod : ((σ x)^2 - x^2) * ((σ x)^2 + x^2 - a) = 0 := by
      linear_combination q - eq
    exact (mul_eq_zero.mp prod).imp
      (fun h => (sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp h)).resolve_right (neg σ))
      sub_eq_zero.mp
  have tr := (pair τ).resolve_left ne
  have all (σ : Aut) : σ x = x ∨ σ x = τ x := by
    refine (pair σ).imp_right fun h => ?_
    have same : (σ x)^2 = (τ x)^2 := by linear_combination h - tr
    refine (sq_eq_sq_iff_eq_or_eq_neg.mp same).resolve_right fun e => neg (σ.trans τ.symm) ?_
    change τ.symm (σ x) = _
    rw [e,map_neg,τ.symm_apply_apply]
  have fixed (σ : Aut) : σ (x + τ x) = x + τ x := by
    have diff := σ.injective.ne ne
    have r : σ (τ x) = x ∨ σ (τ x) = τ x := all (τ.trans σ)
    rw [map_add]
    rcases all σ with h|h <;> rcases r with g|g <;> rw [h,g] <;> grind
  obtain ⟨k,hk⟩ := integer_of_fixed_complex (hx.add (hx.map (τ.toAlgHom.restrictScalars ℤ))) fixed
  change (k:ℂ) = x + τ x at hk
  have prod : (τ x)^2 * x^2 = b := by linear_combination x^2 * tr - eq
  apply no k
  apply Int.cast_injective (α := ℂ)
  push_cast
  rw [hk,← tr,← prod]
  ring

theorem negative_small {d : ℝ} (int : IsIntegral ℤ (d:ℂ)) (lo : 2 < d) (hi : d < 3)
    (rad : d = (Real.sqrt 7 + Real.sqrt 3)/2 ∨ d = Real.sqrt 5 ∨
      d = Real.sqrt (3+Real.sqrt 5)) : ∃ σ : Aut, σ (d:ℂ) = -(d:ℂ) := by
  have moving : ∃ τ : Aut, τ (d:ℂ) ≠ (d:ℂ) := by
    by_contra! fixed
    obtain ⟨k,hk⟩ := integer_of_fixed_complex int fixed
    have e : (k:ℝ) = d := by exact_mod_cast hk
    rw [← e] at lo hi
    norm_cast at lo hi
    omega
  have data : ∃ a b : ℤ, ((d^2)^2 - a*d^2 + b = 0) ∧
      ((a = 5 ∧ b = 1) ∨ (a = 5 ∧ b = 0) ∨ (a = 6 ∧ b = 4)) := by
    rcases rad with rfl|rfl|rfl
    · refine ⟨5,1,?_,by simp⟩
      have prod : (Real.sqrt 7 * Real.sqrt 3)^2 = 21 := by
        rw [mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)]
        norm_num
      have e : ((Real.sqrt 7 + Real.sqrt 3)/2)^2 = (5 + Real.sqrt 7 * Real.sqrt 3)/2 := by
        nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 7 by norm_num),Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
      rw [e]
      push_cast
      linear_combination prod/4
    · exact ⟨5,0,by norm_num [Real.sq_sqrt],by simp⟩
    refine ⟨6,4,?_,by simp⟩
    rw [Real.sq_sqrt (by positivity)]
    push_cast
    linear_combination Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  obtain ⟨a,b,eq,h⟩ := data
  apply negative_of_quartic (a := a) (b := b) int moving (by exact_mod_cast eq)
  intro k bad
  have top : k^2 ≤ 10 := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> nlinarith
  have l : -3 ≤ k := by nlinarith
  have r : k ≤ 3 := by nlinarith
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> interval_cases k <;> norm_num at bad
end CatLib.CyclotomicMean
