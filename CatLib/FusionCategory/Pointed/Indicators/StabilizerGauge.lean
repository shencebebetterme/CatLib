/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:20:50 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Indicators.StabilizerWeight
public import CatLib.GroupTheory.IndicatorConjugation

/-! # Adaptation and the correction to the stabilizer formula -/

@[expose] public section
noncomputable section
namespace CatLib.GroupIndicator
open CategoryTheory MonoidalCategory Limits GradedVec TwistedGradedVec TwistedGradedVec.SubgroupDatum
open scoped Classical
open GroupTheoreticalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
universe u
variable {G k : Type u} [Group G] [Field k] {ω : G → G → G → kˣ}
    {h : IsAssociatorCocycle ω} {P : SubgroupDatum h}

variable (g : G) (x : P.H) (s : stabilizerAt P.H g)
local notation "w" => back g s
local notation "z" => s.val.val

theorem correction_adapted (adapt : ∀ (a b : G) (y : P.H), ω a b y = 1)
    (triv : ∀ a b, P.ψ a b = 1) : correction (P := P) g x s = 1 := by
  simp [correction,adapt,triv]

/-- The gauge expression in (5.6), derived without choosing a section. -/
theorem correction_gauge (p : g*x.val*z=z*(g*x.val)) (η : G → G → kˣ) (δ : P.H → kˣ)
    (adapt : ∀ (a b : G) (y : P.H), ω a b y = associatorCoboundary η a b y)
    (triv : ∀ a b, P.ψ a b * η a b * (δ a * δ b / δ (a*b)) = 1) :
    correction (P := P) g x s =
      η (g*x.val) z / η z (g*x.val) * η (z*g) w * η z g * δ s.val * δ (w) := by
  have e := back_shift (P := P) g x s p
  have r : z*g*(w*x).val = g*x.val := by rw [Subgroup.coe_mul,← mul_assoc,back_slide]
  have t := congrArg Additive.ofMul (triv (w) x)
  have l := congrArg Additive.ofMul (triv (w*x) s.val)
  rw [e] at l
  apply Additive.ofMul.injective
  rw [correction,adapt,adapt,adapt _ _ s.val]
  simp only [associatorCoboundary, back_slide,r,e, ← Subgroup.coe_mul,
    ofMul_mul,ofMul_inv,ofMul_div,ofMul_one] at t l ⊢
  linear_combination (norm := abel) - t - l

/-- With trivial ψ the correction is the product of the two factors
in the erratum to Corollary 5.3. -/
theorem correction_trivial (n : IsNormalizedAssociator ω)
    (p : g*x.val*z=z*(g*x.val)) (triv : ∀ a b, P.ψ a b = 1) :
    correction (P := P) g x s =
      (doubleTheta ω z g x * ω g (rightConjugation g z) w)⁻¹ := by
  let a := (w)⁻¹
  have d : rightConjugation g z = a.val := by simp [rightConjugation,a,back,mul_assoc]
  have b : g*a.val=z*g := by rw [← d,← slide]
  have e : (w*x).val*z=x.val := congrArg Subtype.val (back_shift (P := P) g x s p)
  have q : a.val*(w*x).val=x.val := by simp [a]
  have u (i j l : P.H) : ω i j l = 1 := by simpa [triv] using (P.law i j l).symm
  have t := congrArg Additive.ofMul (h g a (w) x)
  have l := congrArg Additive.ofMul (h g a (w*x).val s.val)
  rw [b,u,show a.val*(w).val=1 by simp [a],n.middle,← Subgroup.coe_mul] at t
  rw [b,u,q,e] at l
  rw [correction,doubleTheta,d,rightConjugation_target p.symm,← Subgroup.coe_mul]
  apply Additive.ofMul.injective
  simp only [triv,ofMul_mul,ofMul_inv,ofMul_div,ofMul_one] at t l ⊢
  linear_combination (norm := abel) - t - l

end CatLib.GroupIndicator
