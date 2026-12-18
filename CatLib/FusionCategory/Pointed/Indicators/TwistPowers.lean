/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 19:50:00 +08:00
-/
module

public import CatLib.GroupTheory.IndicatorPowers
public import CatLib.FusionCategory.Pointed.Indicators.Regular
public import CatLib.TensorCategory.Ribbon.Vafa.Channels

/-! # Twisted regular characters in arbitrary winding number -/

@[expose] public section
noncomputable section
namespace CatLib.GroupIndicator
open CategoryTheory MonoidalCategory Limits GradedVec TwistedGradedVec FusionCenter
open scoped Classical
attribute [local instance] centerRigid fusionCategory_center Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {G : Type} [Group G] [Fintype G] {ω : G → G → G → ℂˣ}
    (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
local notation "T" => TwistedGradedVec ω h
local notation "Z" => Center (T)
local notation "L" => SimpleClass (Z)
set_option quotPrecheck false in
local notation "d" => fun i : L => ribbonTrace ℂ (centerRibbon h) i.rep (𝟙 _)
local notation "t" => twistScalar ℂ (centerRibbon h)
local notation "θ" => doubleTheta ω

theorem twist_nz (i : L) : (t) i ≠ 0 := (Vafa.twistUnit ℂ (centerRibbon h) i).ne_zero

include n in
/-- On degree a the m-th twist is πₘ(a) times transport through aᵐ. -/
theorem twist_power (i : L) (a : G) (m : ℤ) (v : i.rep.1.obj.obj ⟨a⟩) :
    (t) i ^ m • v = ((factor ω a m : ℂˣ) : ℂ) •
      centralTransport i.rep (a^m) (Commute.self_zpow a m).eq v := by
  let F (j : ℤ) := ((factor ω a j : ℂˣ) : ℂ) •
    centralTransport i.rep (a^j) (Commute.self_zpow a j).eq v
  have step (j : ℤ) : (t) i • F j = F (j+1) := by
    have e (w : i.rep.1.obj.obj ⟨a⟩) : (t) i • w =
        centralTransport i.rep a (a := a) rfl w := by
      rw [← twist_on_flux, ← twistScalar_smul_id ℂ (centerRibbon h) i]
      rfl
    rw [e]
    dsimp only [F]
    rw [map_smul, centralTransport_comp i.rep (a^j) a _ _ v
      ((Commute.self_zpow a j).mul_right (Commute.refl a)).eq,
      theta_zpow,smul_smul,factor_succ,Units.val_mul]
    simp only [zpow_add_one]
  change (t) i ^ m • v = F m
  induction m with
  | zero =>
    dsimp only [F]
    simp only [zpow_zero, factor_zero, Units.val_one, one_smul]
    exact ((conjugationAction i.rep).transport_one n a v).symm
  | succ j ih =>
    rw [zpow_add₀ (twist_nz h i),zpow_one,mul_comm,mul_smul,ih,step]
  | pred j ih =>
    apply smul_right_injective _ (twist_nz h i)
    dsimp only
    rw [step,sub_add_cancel,← mul_smul,mul_comm, ← show (t) i ^ (-↑j - 1 + (1 : ℤ)) =
      (t) i ^ (-↑j - 1 : ℤ) * (t) i from by rw [zpow_add₀ (twist_nz h i),zpow_one],
      sub_add_cancel,ih]

include n in
theorem shift_character (i : L) (a x : G) (m : ℤ) :
    (t) i ^ m * fluxCharacter i.rep a x =
      ((factor ω a m * θ a (a^m) x : ℂˣ) : ℂ) * fluxCharacter i.rep a (a^m*x) := by
  unfold fluxCharacter
  have c := Commute.self_zpow a m
  by_cases p : a*x=x*a
  · have q := (c.mul_right (show Commute a x from p)).eq
    rw [dite_eq_left p,dite_eq_left q,← smul_eq_mul,← map_smul,← smul_eq_mul,← map_smul]
    apply congrArg (LinearMap.trace ℂ _)
    apply LinearMap.ext
    intro v
    change (t) i ^ m • centralTransport i.rep x p v =
      ((factor ω a m * θ a (a^m) x : ℂˣ) : ℂ) • centralTransport i.rep _ q v
    rw [← map_smul, twist_power h n, map_smul,centralTransport_comp i.rep _ _ _ _ v q,
      smul_smul,Units.val_mul]
  · have q : a*(a^m*x) ≠ a^m*x*a := by
      rw [← mul_assoc,c.eq,mul_assoc,mul_assoc]
      exact fun e => p (mul_left_cancel e)
    rw [dite_eq_right p,dite_eq_right q,mul_zero,mul_zero]

variable [Fintype (SimpleClass (Center (TwistedGradedVec ω h)))]

include n in
/-- Inserting the twist selects a unique group element in the weighted
character sum, with no restriction on the cocycle beyond normalization. -/
theorem twisted_regular_sum (a x : G) (m : ℤ) :
    ∑ i : L, (d) i * ((t) i ^ m * fluxCharacter i.rep a x) =
      if x = a^(-m) then (Fintype.card G : ℂ) * ((factor ω a (-m) : ℂˣ) : ℂ)⁻¹ else 0 := by
  simp_rw [shift_character h n, mul_left_comm ((d) _) ((factor ω a m * θ a (a^m) x : ℂˣ) : ℂ)]
  rw [← Finset.mul_sum,regular_sum h n]
  by_cases e : x = a^(-m)
  · subst x
    have eq := factor_add h n a m (-m)
    rw [add_neg_cancel, factor_zero,mul_right_comm] at eq
    have he := eq_inv_of_mul_eq_one_left eq.symm
    rw [← zpow_add, add_neg_cancel,zpow_zero,ite_eq_left rfl,ite_eq_left rfl,he,
      Units.val_inv_eq_inv_val,mul_comm]
  · have ne : a^m*x ≠ 1 := fun q => e (by rw [zpow_neg,← inv_mul_cancel_left (a^m) x,q,mul_one])
    rw [ite_eq_right ne, ite_eq_right e, mul_zero]

omit [Fintype G] [Fintype (SimpleClass (Center (TwistedGradedVec ω h)))] in
include n in
theorem inverse_character (X : Z) (a x : G) :
    inverseFluxCharacter X a x = (θ a x⁻¹ x : ℂ)⁻¹ * fluxCharacter X a x⁻¹ := by
  unfold inverseFluxCharacter fluxCharacter
  by_cases p : Commute a x
  · rw [dite_eq_left p.eq,dite_eq_left p.inv_right.eq,← smul_eq_mul,← map_smul]
    apply congrArg (LinearMap.trace ℂ _)
    apply LinearMap.ext
    intro v
    apply (centralTransport X x p.eq).injective
    change centralTransport X x p.eq ((centralTransport X x p.eq).symm v) =
      centralTransport X x p.eq ((θ a x⁻¹ x : ℂ)⁻¹ • centralTransport X x⁻¹ p.inv_right.eq v)
    rw [LinearEquiv.apply_symm_apply,map_smul,centralTransport_comp X _ _ _ _ v
      (by simp : a*(x⁻¹*x)=x⁻¹*x*a),inv_smul_smul₀ (θ a x⁻¹ x).ne_zero]
    simp only [inv_mul_cancel]
    exact ((conjugationAction X).transport_one n a v).symm
  · have q : a*x⁻¹ ≠ x⁻¹*a := fun he => p (by
      simpa only [inv_inv] using (show Commute a x⁻¹ from he).inv_right)
    rw [dite_eq_right (show a*x≠x*a from p),dite_eq_right q,mul_zero]

include n in
theorem inverse_regular_sum (a x : G) (m : ℤ) :
    ∑ i : L, (d) i * ((t) i ^ m * inverseFluxCharacter i.rep a x) =
      if x = a^m then (Fintype.card G : ℂ) * ((factor ω a m : ℂˣ) : ℂ) else 0 := by
  simp_rw [inverse_character h n, mul_left_comm ((t) _ ^ m) (θ a x⁻¹ x : ℂ)⁻¹,
    mul_left_comm ((d) _) (θ a x⁻¹ x : ℂ)⁻¹]
  rw [← Finset.mul_sum, twisted_regular_sum h n, zpow_neg, inv_inj]
  split
  · rename_i e
    subst x
    have eq := factor_add h n a (-m) m
    rw [neg_add_cancel,factor_zero,mul_comm (factor ω a (-m)),mul_assoc] at eq
    have he := eq_inv_of_mul_eq_one_left eq.symm
    rw [he,Units.val_inv_eq_inv_val,Units.val_mul,zpow_neg a,mul_inv, mul_left_comm,mul_comm
      ((θ a (a^m)⁻¹ (a^m) : ℂ)⁻¹)]
  · rw [mul_zero]

end CatLib.GroupIndicator
