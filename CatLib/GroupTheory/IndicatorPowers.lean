/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 19:46:39 +08:00
-/
module

public import CatLib.GroupTheory.EtaleTransfer
import Mathlib.Tactic.Abel

/-! # Power factors for group-theoretical indicators in integer degrees -/

@[expose] public section
noncomputable section
namespace CatLib.GroupIndicator
set_option backward.isDefEq.respectTransparency false

variable {G A : Type*} [Group G] [CommGroup A] (ω : G → G → G → A)

/-- Schauenburg's πₘ(x), with the supplied cocycle in the direction of the power law. -/
def factor (x : G) (m : ℤ) : A :=
  Int.inductionOn' (motive := fun _ => A) m 0 1
    (fun j _ t => t * ω x (x^j) x) (fun j _ t => t / ω x (x^(j-1)) x)

@[simp] theorem factor_zero (x : G) : factor ω x 0 = 1 := by
  unfold factor
  rw [Int.inductionOn'_self]

theorem factor_succ (x : G) (m : ℤ) :
    factor ω x (m+1) = factor ω x m * ω x (x^m) x := by
  unfold factor
  by_cases hm : 0 ≤ m
  · rw [Int.inductionOn'_add_one hm]
  · have h : m + 1 ≤ 0 := by omega
    conv_rhs =>
      arg 1
      rw [← add_sub_cancel_right m 1, Int.inductionOn'_sub_one h]
    rw [add_sub_cancel_right, div_mul_cancel]

theorem recurrence {f g : ℤ → A} (z : f 0 = g 0)
    (step : ∀ i, f (i+1) / f i = g (i+1) / g i) (m : ℤ) : f m = g m := by
  induction m with
  | zero => exact z
  | succ i ih =>
    have e := step i
    rwa [ih, div_left_inj] at e
  | pred i ih =>
    have e := step (-i-1)
    rwa [sub_add_cancel, ih, div_right_inj] at e

theorem factor_mul (η : G → G → G → A) (x : G) (m : ℤ) :
    factor (ω * η) x m = factor ω x m * factor η x m := by
  refine recurrence (g := fun j => factor ω x j * factor η x j) (by simp) ?_ m
  intro i
  simp only [factor_succ, Pi.mul_apply]
  apply Additive.ofMul.injective
  simp only [ofMul_mul,ofMul_div]
  abel

theorem factor_inv (x : G) (m : ℤ) : factor ω⁻¹ x m = (factor ω x m)⁻¹ := by
  refine recurrence (g := fun j => (factor ω x j)⁻¹) (by simp) ?_ m
  intro i
  simp [factor_succ]

theorem factor_coboundary (η : G → G → A) (x : G) (e : η x 1 = η 1 x) (m : ℤ) :
    factor (associatorCoboundary η) x m = η x (x^m) / η (x^m) x := by
  refine recurrence (g := fun j => η x (x^j) / η (x^j) x) (by simp [e]) ?_ m
  intro i
  rw [factor_succ,associatorCoboundary,mul_self_zpow,mul_zpow_self]
  apply Additive.ofMul.injective
  simp only [ofMul_mul,ofMul_div]
  abel

theorem theta_zpow (x : G) (m : ℤ) :
    doubleTheta ω x (x^m) x = ω x (x^m) x := by
  rw [doubleTheta, rightConjugation_mul_apply,
    rightConjugation_target (Commute.self_zpow x m).eq,
    rightConjugation_target (show x*x=x*x from rfl), mul_div_cancel_right]

variable {ω} (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)

include h n in
theorem factor_add (x : G) (m l : ℤ) :
    factor ω x (m+l) = factor ω x m * factor ω x l * doubleTheta ω x (x^m) (x^l) := by
  refine recurrence (f := fun i => factor ω x (m+i))
    (g := fun i => factor ω x m * factor ω x i * doubleTheta ω x (x^m) (x^i))
    (by simp [doubleTheta,n.right,n.middle]) ?_ l
  intro i
  have e := doubleTheta_cocycle h x (x^m) (x^i) x
  rw [rightConjugation_target (Commute.self_zpow x m).eq, ← zpow_add, theta_zpow,
    theta_zpow, mul_zpow_self] at e
  rw [← add_assoc, factor_succ, factor_succ]
  apply Additive.ofMul.injective
  simp only [ofMul_mul,ofMul_div]
  have t := congrArg Additive.ofMul e
  simp only [ofMul_mul] at t
  rw [show Additive.ofMul (ω x (x^(m+i)) x) = _ from eq_sub_of_add_eq' t]
  abel

end CatLib.GroupIndicator
