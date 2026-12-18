/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 01:08:47 +08:00
-/
module

public import CatLib.Modular.LinearGalois
public import CatLib.FusionCategory.Signature.Intrinsic
public import CatLib.FusionCategory.Dimension.Casimir

/-! # Higher central charges from the categorical signature -/

@[expose] public section
noncomputable section
namespace CatLib.Signature
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false

def phase (x : ℂ) := x / (‖x‖ : ℂ)

theorem phase_mul (x y : ℂ) : phase (x*y) = phase x * phase y := by
  rw [phase,phase,phase,norm_mul,Complex.ofReal_mul,div_mul_div_comm]

theorem phase_torsion {x : ℂ} (h : IsOfFinOrder x) : phase x = x := by
  rw [phase,Complex.norm_eq_one_of_pow_eq_one (pow_orderOf_eq_one x) h.orderOf_pos.ne',
    Complex.ofReal_one,div_one]

theorem phase_pos {a : ℝ} (h : 0 < a) : phase a = 1 := by
  rw [phase,Complex.norm_real,Real.norm_of_nonneg h.le,div_self (Complex.ofReal_ne_zero.mpr h.ne')]

theorem phase_action {x : ℂ} (h : Positive x) (σ : ℂ ≃+* ℂ) :
    phase (σ (root x)) = ((sign σ x : ℤ) : ℂ) := by
  rw [h.action,phase_mul]
  have hr : phase (root (σ x)) = 1 := by
    obtain ⟨a,ha,e⟩ := h σ
    rw [e,root,Complex.ofReal_re]
    exact phase_pos (Real.sqrt_pos.mpr ha)
  rw [hr,mul_one]
  rcases Int.units_eq_one_or (sign σ x) with e|e <;> simp [phase,e]

theorem phase_ratio {x : ℂ} (h : Positive x) (σ : ℂ ≃+* ℂ) :
    phase (x / σ x) = 1 := by
  obtain ⟨a,ha,ea⟩ := h.real
  obtain ⟨b,hb,eb⟩ := h σ
  rw [eb,ea,← Complex.ofReal_div]
  exact phase_pos (div_pos ha hb)

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    [Fintype (SimpleClass C)] (r : RibbonStructure C) (hm : r.IsModular ℂ)
local notation "L" => SimpleClass C
local notation "d" => ribbonSimpleDimension r
local notation "D" => ∑ i : L, d i ^ 2
local notation "δ" => (‖ribbonGaussSum r‖ : ℂ)
local notation "t" => twistScalar ℂ r
local notation "ξ" => multiplicativeCentralCharge r
local notation "N" => ribbonTwistLevel r
local notation "u" => fusionUnitClass (C := C) ℂ

def higher (n : ℕ) : ℂ := phase (higherGaussSum r n)

theorem dim_eq : intrinsic C = D := intrinsic_eq_spherical
  (fun i => drinfeldIso i.rep) r.toBraidingTwist.toPivotal r.isSpherical

include hm

theorem root_eq : root (intrinsic C) = δ := by
  have e : δ^2 = D := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      gaussSum_mul_conj r hm]
  rw [dim_eq r,← e,root,← Complex.ofReal_pow,Complex.ofReal_re,Real.sqrt_sq (norm_nonneg _)]

theorem phase_gauss (σ : ℂ ≃+* ℂ) :
    phase (σ (ribbonGaussSum r)) = ((sign σ (intrinsic C) : ℤ) : ℂ) * σ ξ := by
  have e : ribbonGaussSum r = root (intrinsic C) * ξ := by
    rw [root_eq r hm,multiplicativeCentralCharge,mul_div_cancel₀ _
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (gaussSum_ne_zero r hm)))]
  have fin : IsOfFinOrder (σ ξ) := by
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨_,(centralCharge_torsion r hm).orderOf_pos,
      by rw [← map_pow,pow_orderOf_eq_one,map_one]⟩
  rw [e,map_mul,phase_mul,phase_torsion fin,phase_action (positive C)]

theorem vacuum {γ : ℂ} (hc : γ^3 = ξ) (σ : ℂ ≃+* ℂ) (π : Equiv.Perm L)
    (move : ∀ i j, σ (r.sMatrix ℂ i j / d i) = r.sMatrix ℂ (π i) j / d (π i)) :
    t (π u) = γ / σ (σ γ) := by
  have h := ribbon_galois_normalized_twists r hm hc σ π move u
  have gn : γ ≠ 0 := by
    intro e
    have ne := multiplicativeCentralCharge_norm r hm
    rw [← hc,e] at ne
    norm_num at ne
  rw [twistScalar_vacuum_over,one_div,map_inv₀,map_inv₀,eq_div_iff gn] at h
  rw [← h,mul_comm,div_eq_mul_inv]

/-- Ng–Rowell–Wang–Zhang, Theorem 4.1. The condition on the action
only needs to be tested on the twists. -/
theorem higher_formula {γ : ℂ} (hc : γ^3 = ξ) (σ : ℂ ≃+* ℂ) (n : ℕ)
    (inv : ∀ i : L, σ (t i) ^ n = t i) :
    higher r n = ((sign σ (intrinsic C) : ℤ) : ℂ) * σ ξ * (γ^n / σ (σ (γ^n))) := by
  obtain ⟨π,move,eq⟩ := higherGaussSum_galois r hm σ n inv
  have e := eq 1
  rw [one_mul,higherGaussSum_one,← dim_eq r] at e
  have fin := twistScalar_isOfFinOrder ℂ r (π u) (Vafa.simpleTwist_isOfFinOrder ℂ r _)
  rw [higher,e,phase_mul,phase_mul,phase_gauss r hm,phase_ratio (positive C),mul_one,
    phase_torsion (show IsOfFinOrder (t (π u)^n) from fin.pow),vacuum r hm hc σ π move,div_pow,map_pow,map_pow]

/-- Theorem 4.4, expressed using the direct cyclotomic action. -/
theorem higher_direct {γ : ℂ} (hc : γ^3 = ξ) (σ : ℂ ≃+* ℂ) (n : ℕ)
    (act : ∀ i : L, σ (t i) = t i ^ n) :
    higher r n = ((sign σ.symm (intrinsic C) : ℤ) : ℂ) * σ.symm ξ * (σ γ / σ.symm γ) := by
  have inv (i : L) : σ.symm (t i) ^ n = t i := by
    rw [← map_pow,← act,σ.symm_apply_apply]
  obtain ⟨π,move,_⟩ := ribbon_galois_twist_ratios r hm σ.symm
  have e := act (π u)
  rw [vacuum r hm hc σ.symm π move,map_div₀,σ.apply_symm_apply,div_pow] at e
  rw [higher_formula r hm hc σ.symm n inv,map_pow,map_pow,← e]

end CatLib.Signature
