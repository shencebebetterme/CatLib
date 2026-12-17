/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 12:40:59 +08:00
-/
module

public import CatLib.GroupTheory.AssociatorTransgression
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-! # Antipode coefficients of a normalized associator

The DPR antipode reverses the arrow and inverts its flux. Its scalar corrects
the projective multiplication and the coproduct coefficient γ_x(g,g⁻¹).
-/

@[expose] public section
namespace CatLib
variable {G A : Type*} [Group G] [CommGroup A] {ω : G → G → G → A}
  (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)

/-- The coefficient of E((g⁻¹)^x,x⁻¹) in S(E(g,x)) is
σ(g,x) = (γ_x(g,g⁻¹) θ_{g⁻¹}(x,x⁻¹))⁻¹. -/
def antipodeScalar (ω : G → G → G → A) (g x : G) : A :=
  (conjugationCochain ω x g g⁻¹ * doubleTheta ω g⁻¹ x x⁻¹)⁻¹

include n in
/-- The inverse-flux coefficient on each projection is σ(g,1) = 1. -/
theorem antipodeScalar_one (g : G) : antipodeScalar ω g 1 = 1 := by
  simp [antipodeScalar, conjugationCochain, doubleTheta, n.left, n.right, n.middle]

include h n in
/-- The two possible normalizing scalars of a reversed arrow coincide. -/
theorem doubleTheta_reverse (g x : G) :
    doubleTheta ω (rightConjugation x g) x⁻¹ x = doubleTheta ω g x x⁻¹ := by
  have eq := doubleTheta_cocycle h g x x⁻¹ x
  simp only [mul_inv_cancel, inv_mul_cancel] at eq
  simpa only [show doubleTheta ω g 1 x = 1 by simp [doubleTheta, n.left, n.middle],
    show doubleTheta ω g x 1 = 1 by simp [doubleTheta, n.middle, n.right], mul_one] using eq.symm

include h n in
/-- The coefficients σ carry twisted composition into reversed twisted composition. -/
theorem antipodeScalar_mul (g x y : G) :
    doubleTheta ω g x y * antipodeScalar ω g (x*y) =
      antipodeScalar ω (rightConjugation x g) y * antipodeScalar ω g x *
        doubleTheta ω (rightConjugation (x*y) g⁻¹) y⁻¹ x⁻¹ := by
  let t := g⁻¹
  let u := rightConjugation x t
  let v := rightConjugation (x*y) t
  have comp : rightConjugation y u = v := by simp [v,u,rightConjugation,mul_assoc]
  have p := doubleTheta_cocycle h t x y (x*y)⁻¹
  have q := doubleTheta_cocycle h u y y⁻¹ x⁻¹
  have m := doubleTheta_conjugationCochain h g g⁻¹ x y
  rw [show y*(x*y)⁻¹ = x⁻¹ by simp] at p
  rw [mul_inv_cancel, comp, show doubleTheta ω u 1 x⁻¹ = 1 by simp [doubleTheta, n.left, n.middle],
    mul_one, ← mul_inv_rev] at q
  rw [mul_inv_cancel, show doubleTheta ω 1 x y = 1 by simp [doubleTheta, n.left, n.right, n.middle],
    one_mul, (rightConjugation x).map_inv g] at m
  apply Additive.ofMul.injective
  have pm := congrArg Additive.ofMul p
  have qm := congrArg Additive.ofMul q
  have mm := congrArg Additive.ofMul m
  simp only [antipodeScalar, ofMul_mul, ofMul_inv] at pm qm mm ⊢
  dsimp only [u,v,t] at pm qm
  simp only [(rightConjugation x).map_inv g] at qm pm
  linear_combination (norm := abel) mm - pm + qm

include h n in
/-- The scalar β(g) = ω(g,g⁻¹,g) compensates for changing left evaluation to right evaluation. -/
theorem conjugationCochain_pivot (a x : G) :
    ω (rightConjugation x a) (rightConjugation x a)⁻¹ (rightConjugation x a) *
        conjugationCochain ω x a a⁻¹ =
      ω a a⁻¹ a * conjugationCochain ω x a⁻¹ a := by
  have eq := conjugationCochain_gauge h x a a⁻¹ a
  simp only [associatorCoboundary, mul_inv_cancel, inv_mul_cancel, (rightConjugation x).map_inv a] at eq
  have l : conjugationCochain ω x 1 a = 1 := by simp [conjugationCochain, n.left, n.middle]
  have r : conjugationCochain ω x a 1 = 1 := by simp [conjugationCochain, n.right, n.middle]
  rwa [l,r,mul_one,one_mul,← mul_div_assoc,eq_div_iff_mul_eq'] at eq

end CatLib
