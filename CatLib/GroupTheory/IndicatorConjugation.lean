/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 19:56:08 +08:00
-/
module

public import CatLib.GroupTheory.IndicatorPowers
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-! # Covariance of the indicator weights under conjugation -/

@[expose] public section
noncomputable section
namespace CatLib.GroupIndicator
set_option backward.isDefEq.respectTransparency false

variable {G A : Type*} [Group G] [CommGroup A] {ω : G → G → G → A}
  (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
local notation "θ" => doubleTheta ω
local notation "γ" => conjugationCochain ω
local notation "c" => rightConjugation

theorem slide (x y : G) : x*y = y*c y x := by simp [rightConjugation, mul_assoc]

theorem factor_map {H : Type*} [Group H] (ω : G → G → G → A) (f : H →* G) (x : H) (m : ℤ) :
    factor ω (f x) m = factor (fun a b d => ω (f a) (f b) (f d)) x m := by
  refine recurrence (by simp) ?_ m
  intro i
  rw [factor_succ,factor_succ,map_zpow,mul_div_cancel_left,mul_div_cancel_left]

def ratio (ω : G → G → G → A) (g s y : G) :=
  doubleTheta ω g s y / doubleTheta ω g y (c y s)

include h n in
theorem factor_conjugate (x y : G) (m : ℤ) :
    factor ω (c y x) m = factor ω x m * ratio ω x (x^m) y := by
  have e : (fun a b d => ω (c y a) (c y b) (c y d)) = ω * associatorCoboundary (γ y) :=
    funext fun a => funext fun b => funext fun d => conjugationCochain_gauge h y a b d
  have r := factor_map ω (c y).toMonoidHom x m
  change factor ω (c y x) m = factor (fun a b d => ω (c y a) (c y b) (c y d)) x m at r
  rw [r,e,factor_mul,
    factor_coboundary _ _ (by simp [conjugationCochain,n.left,n.right,n.middle])]
  congr 1
  have eq := conjugationCochain_crossing ω x (x^m) y
  rw [rightConjugation_target (Commute.self_zpow x m).eq] at eq
  rw [ratio,div_eq_div_iff_mul_eq_mul]
  exact eq.symm.trans (mul_comm _ _)

include h in
theorem ratio_product {a b s : G} (p : a*s=s*a) (q : b*s=s*b) (y : G) :
    ratio ω a s y * ratio ω b s y * γ s a b =
      ratio ω (a*b) s y * γ (c y s) (c y a) (c y b) := by
  have e := congrArg Additive.ofMul (doubleTheta_conjugationCochain h a b s y)
  have f := congrArg Additive.ofMul (doubleTheta_conjugationCochain h a b y (c y s))
  rw [rightConjugation_target p,rightConjugation_target q,slide s y] at e
  apply Additive.ofMul.injective
  simp only [ratio,ofMul_mul,ofMul_div] at e f ⊢
  linear_combination (norm := abel) e - f

theorem comm_of_power_eq {g x : G} {m : ℤ} (p : (g*x)^m=x^m) :
    g * x^m = x^m * g := by
  have e := (Commute.self_zpow (g*x) m).eq
  rw [p,mul_assoc, (Commute.self_zpow x m).eq,← mul_assoc,← mul_assoc] at e
  exact mul_right_cancel e

include h n in
theorem weight_conjugate (g x y : G) (m : ℤ) (p : (g*x)^m=x^m) :
    factor ω (c y x) m / factor ω (c y g*c y x) m /
        γ ((c y x)^m) (c y g) (c y x) * ratio ω g (x^m) y =
    factor ω x m / factor ω (g*x) m / γ (x^m) g x := by
  rw [← map_mul,← map_zpow,factor_conjugate h n,factor_conjugate h n,p]
  have e := congrArg Additive.ofMul (ratio_product h (comm_of_power_eq p)
    (Commute.self_zpow x m).eq y)
  apply Additive.ofMul.injective
  simp only [ofMul_div,ofMul_mul] at e ⊢
  linear_combination (norm := abel) e

end CatLib.GroupIndicator
