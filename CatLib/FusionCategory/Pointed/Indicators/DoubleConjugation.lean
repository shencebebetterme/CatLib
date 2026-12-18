/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 19:57:57 +08:00
-/
module

public import CatLib.GroupTheory.IndicatorConjugation
public import CatLib.FusionCategory.Pointed.Indicators.DoubleSum

/-! # Conjugation invariance and the centralizer sum for the twisted double -/

@[expose] public section
noncomputable section
namespace CatLib.GroupIndicator
open CategoryTheory MonoidalCategory Limits GradedVec TwistedGradedVec FusionCenter
open scoped Classical
attribute [local instance] centerRigid fusionCategory_center Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

theorem trace_inverse_transport {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (e : V ≃ₗ[ℂ] W) (f : V ≃ₗ[ℂ] V) (g : W ≃ₗ[ℂ] W)
    (a b : ℂˣ) (u : V → W) (p : ∀ v, e (f v) = (a : ℂ) • u v)
    (q : ∀ v, g (e v) = (b : ℂ) • u v) :
    LinearMap.trace ℂ _ g.symm.toLinearMap =
      ((a/b : ℂˣ) : ℂ) * LinearMap.trace ℂ _ f.symm.toLinearMap := by
  rw [← smul_eq_mul,← map_smul]
  symm
  refine trace_of_intertwiner e _ _ fun v => ?_
  apply g.injective
  change g (e (((a/b : ℂˣ) : ℂ) • f.symm v)) = g (g.symm (e v))
  rw [LinearEquiv.apply_symm_apply,map_smul,map_smul,q,smul_smul,← Units.val_mul,div_mul_cancel]
  exact (p (f.symm v)).symm.trans (congrArg e (f.apply_symm_apply v))

variable {G : Type} [Group G] [Fintype G] {ω : G → G → G → ℂˣ}
    (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
local notation "T" => TwistedGradedVec ω h
local notation "Z" => Center (T)
local notation "L" => SimpleClass (Z)
set_option quotPrecheck false in
local notation "d" => fun i : L => ribbonTrace ℂ (centerRibbon h) i.rep (𝟙 _)
local notation "t" => twistScalar ℂ (centerRibbon h)
local notation "θ" => doubleTheta ω

local notation "c" => rightConjugation
local notation "γ" => conjugationCochain ω

omit [Fintype G] in
theorem inverse_conjugate (W : Z) {g s : G} (p : g*s=s*g) (y : G) :
    inverseFluxCharacter W (c y g) (c y s) =
      ((ratio ω g s y : ℂˣ) : ℂ) * inverseFluxCharacter W g s := by
  have q : c y g * c y s = c y s * c y g := by rw [← map_mul, p,map_mul]
  have u : g*(s*y) = (s*y)*c y g := by rw [← mul_assoc,p,mul_assoc,slide g y,mul_assoc]
  rw [inverseFluxCharacter,inverseFluxCharacter,dite_eq_left p,dite_eq_left q]
  apply trace_inverse_transport (centralTransport W y (slide g y)) _ _
    (θ g s y) (θ g y (c y s)) (centralTransport W (s*y) u)
  · intro v
    exact centralTransport_comp W s y _ _ v u
  · intro v
    have e : g*(y*c y s)=(y*c y s)*c y g := by rw [← slide]; exact u
    rw [centralTransport_comp W y (c y s) _ _ v e]
    simp only [← slide s y]

omit [Fintype G] in
include n in
theorem term_conjugate (W : Z) (m : ℤ) (g x y : G) :
    doubleTerm h W m (c y g) (c y x) = doubleTerm h W m g x := by
  unfold doubleTerm
  rw [← map_mul,← map_zpow,← map_zpow,(c y).injective.eq_iff]
  split
  · rename_i p
    rw [inverse_conjugate h W (comm_of_power_eq p),← mul_assoc]
    have e := congrArg Units.val (weight_conjugate h n g x y m p)
    simp only [div_eq_mul_inv, Units.val_mul,Units.val_inv_eq_inv_val] at e ⊢
    rw [map_zpow,map_mul,e]
  · rfl

include n in
theorem flux_conjugate (W : Z) (m : ℤ) {g a : G} (p : IsConj g a) :
    ∑ x : G, doubleTerm h W m a x = ∑ x : G, doubleTerm h W m g x := by
  obtain ⟨y,e⟩ := isConj_iff_rightArrow.mp p
  rw [← rightConjugation_target e,← Equiv.sum_comp (c y).toEquiv]
  exact Finset.sum_congr rfl fun x _ => term_conjugate h n W m g x y

theorem orbit_sum (g : G) (f : G → ℂ)
    (eq : ∀ a, IsConj g a → f a = f g) (off : ∀ a, ¬IsConj g a → f a = 0) :
    (∑ a, f a) / Fintype.card G =
      f g / Nat.card (Subgroup.centralizer ({g} : Set G)) := by
  let H := Subgroup.centralizer ({g} : Set G)
  have rank : (∑ a, f a) = (H.index : ℂ) * f g := by
    rw [Subgroup.index_centralizer_eq_ncard,← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    change _ = (Fintype.card {a // IsConj g a} : ℂ) * f g
    have e (a : G) : f a = if IsConj g a then f g else 0 := by
      split
      · exact eq a ‹_›
      · exact off a ‹_›
    rw [Finset.sum_congr rfl (fun a _ => e a),← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul,Fintype.card_subtype]
  have nz : (H.index : ℂ) ≠ 0 := by exact_mod_cast H.index_ne_zero_of_finite
  rw [rank, ← Nat.card_eq_fintype_card,← H.index_mul_card,Nat.cast_mul,
    mul_div_mul_left _ _ nz]

end CatLib.GroupIndicator
