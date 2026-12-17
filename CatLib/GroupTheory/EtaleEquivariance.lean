/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 16:46:22 +08:00
-/
module

public import CatLib.GroupTheory.TwistedEtaleDatum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-! # Left equivariance of a twisted subgroup algebra

Davydov–Simmons, *On Lagrangian algebras in group-theoretical braided
fusion categories*, Proposition 2.15, equations (16)–(18). Their leftward
associator is α = ω⁻¹. With a = xfx⁻¹ and b = xgx⁻¹, the multiplier
α(f,g|x) is Γ_x(a,b)⁻¹ in CatLib's right-transport notation.
-/

@[expose] public section
namespace CatLib.TwistedEtaleDatum
variable {G A : Type*} [Group G] [CommGroup A] {ω : G → G → G → A}
    (P : TwistedEtaleDatum ω)

/-- Conjugation by x ∈ H preserves F and sends f to xfx⁻¹. -/
def conjugate (x : P.H) (f : P.F) : P.F := ⟨MulAut.conj x.val f.val,P.normal x f⟩

private theorem slide (x : P.H) (f : P.F) :
    (P.conjugate x f).val*x.val = x.val*f.val := inv_mul_cancel_right _ _

/-- The multiplication cochain trivializes the restriction of the
leftward associator, dγ(f,g,t) = α(f,g,t). -/
theorem gamma_coboundary (f g t : P.F) :
    associatorCoboundary P.γ f g t = (ω f g t)⁻¹ := by
  rw [associatorCoboundary,mul_comm (P.γ (f*g) t),P.assoc]
  simp [mul_comm]

/-- Equation (16). With a = (xy)f(xy)⁻¹, the action multiplier
α(f|x,y) = θ_a(x,y) compares ε_{xy}(f) with ε_x(yfy⁻¹) ε_y(f). -/
theorem epsilon_action (x y : P.H) (f : P.F) :
    P.ε (x*y) f = P.ε x (P.conjugate y f) * P.ε y f *
      doubleTheta ω (P.conjugate (x*y) f) x y := by
  have e : P.conjugate (x*y) f = P.conjugate x (P.conjugate y f) := by
    apply Subtype.ext
    exact DFunLike.congr_fun (map_mul MulAut.conj x.val y.val) f.val
  change (P.R (x*y) (P.conjugate (x*y) f))⁻¹ =
    (P.R x (P.conjugate x (P.conjugate y f)))⁻¹ * (P.R y (P.conjugate y f))⁻¹ * _
  rw [e,← mul_inv,P.action x y _ _ (P.slide x (P.conjugate y f)),mul_inv_rev,
    inv_mul_cancel_right]

/-- Equation (17). The coefficient ε_x respects the twisted product
e_f e_g = γ(f,g)e_{fg} with multiplier Γ_x(xfx⁻¹,xgx⁻¹)⁻¹. -/
theorem epsilon_product (x : P.H) (f g : P.F) :
    P.γ f g * P.ε x (f*g) =
      (conjugationCochain ω x (P.conjugate x f) (P.conjugate x g))⁻¹ *
        P.ε x f * P.ε x g * P.γ (P.conjugate x f) (P.conjugate x g) := by
  let a := P.conjugate x f
  let b := P.conjugate x g
  have e : P.conjugate x (f*g) = a*b := Subtype.ext (map_mul (MulAut.conj x.val) f.val g.val)
  have p := congrArg Additive.ofMul (P.product x a b f g (P.slide x f) (P.slide x g))
  change P.γ f g * (P.R x (P.conjugate x (f*g)))⁻¹ =
    (conjugationCochain ω x a b)⁻¹ * (P.R x a)⁻¹ * (P.R x b)⁻¹ * P.γ a b
  rw [e]
  apply Additive.ofMul.injective
  simp only [ofMul_mul,ofMul_inv] at p ⊢
  linear_combination (norm := abel) -p

/-- Equation (18). Braided commutativity gives
γ(f,g) = ε_f(g) γ(fgf⁻¹,f). -/
theorem epsilon_comm (f g : P.F) :
    P.γ f g = P.ε (Subgroup.inclusion P.le f) g * P.γ (f*g*f⁻¹) f := by
  rw [P.epsilon_on_F,div_mul_cancel]

end CatLib.TwistedEtaleDatum
