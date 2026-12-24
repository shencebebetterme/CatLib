/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 11:37:42 +08:00
-/
module

public import CatLib.Modular.HigherIndicatorGalois
public import CatLib.Modular.LinearGalois
public import CatLib.FusionCategory.Center.NonzeroDimension
public import CatLib.FusionCategory.Dimension.GaloisConjugate
public import CatLib.FusionCategory.Dimension.IntrinsicEquivalence
public import CatLib.FusionCategory.Center.SphericalModularity

/-! # Higher Gauss sums and indicators of spherical centers

Ng–Schopieray–Wang, Proposition 3.4 and Theorem 4.4. The normalized
Galois symmetry with cube root one fixes the twist at the image of
the vacuum. Total positivity of the dimension handles the phase.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory
open scoped Classical ComplexConjugate
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "D" => ∑ i : SimpleClass C, pivotalDimension ℂ p (SimpleClass.rep i) ^ 2
local notation "r" => ribbonCenterOfSpherical ℂ p hs
local notation "g" => integerGaussSum (r)
local notation "ν" => signedRegularIndicator p

include hs in
theorem conjugate_spherical_dimension_positive (σ : ℂ ≃+* ℂ) :
    ∃ x : ℝ, 0 < x ∧ σ D = (x : ℂ) := by
  rw [← spherical_dimension_sum ℂ p hs,← conjugate_categoricalDim σ]
  let := FusionCategory.conjugate (C := C) σ
  exact (categoricalDimOfIso_totallyPositive ℂ
    (fun i : SimpleClass C => p.iso.app i.rep)).choose_spec (algebraicClosure ℚ ℂ).val

local instance centerStructure : FusionCategory ℂ (Center C) := FusionCategory.center ℂ C
variable [Fintype (SimpleClass (Center C))]

/-- Proposition 3.4 in all integer degrees. -/
theorem integerGaussSum_center (a : ℤ) : g a = D * ν a := by
  match a with
  | .ofNat 0 =>
    change g 0 = D * D
    simp only [integerGaussSum,zpow_zero,mul_one,← pow_two]
    simp_rw [← ribbonTrace_id_eq_ribbonSimpleDimension]
    exact center_ribbon_globalDimension_square p (r) (centerBraidingTwist_induced p)
      (fun i => congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (hs i.rep).symm)
  | .ofNat (m+1) =>
    change g (↑(m+1 : ℕ)) = D * regularIndicator p m
    rw [integerGaussSum_natCast,higherGaussSum_center]
  | .negSucc m =>
    change g (-↑(m+1 : ℕ)) = D * conj (regularIndicator p m)
    rw [integerGaussSum_neg,integerGaussSum_natCast,higherGaussSum_center,map_mul,map_sum]
    simp_rw [map_pow,sphericalDimension_real p hs]

variable (σ : ℂ ≃+* ℂ) (n : ℤ)
    (inv : ∀ i : SimpleClass (Center C),
      σ (twistScalar ℂ (ribbonCenterOfSpherical ℂ p hs) i) ^ n =
        twistScalar ℂ (ribbonCenterOfSpherical ℂ p hs) i)

include hs inv

/-- Equation (4.16). -/
theorem center_integerGaussSum_galois (a : ℤ) :
    g (a*n) = σ (g a) * (D ^ 2 / σ D ^ 2) := by
  have hm := centerRibbon_isModular p hs
  obtain ⟨π,move,h⟩ := integerGaussSum_galois (r) hm σ n inv
  have root : (1 : ℂ)^3 = multiplicativeCentralCharge (r) := by
    rw [one_pow,center_centralCharge p hs _ (centerBraidingTwist_induced p)]
  have eq := ribbon_galois_normalized_twists (r) hm root σ π move (fusionUnitClass ℂ)
  rw [twistScalar_vacuum_over,div_one,div_one,map_one,map_one] at eq
  have dim : (∑ i : SimpleClass (Center C), ribbonSimpleDimension (r) i ^ 2) = D ^ 2 := by
    simp_rw [← ribbonTrace_id_eq_ribbonSimpleDimension]
    exact center_ribbon_globalDimension_square p (r) (centerBraidingTwist_induced p)
      (fun i => congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (hs i.rep).symm)
  rw [h,dim,map_pow,← eq,one_zpow,mul_one]

/-- Equation (4.17) for the regular indicator of an arbitrary spherical category. -/
theorem signedRegularIndicator_galois (a : ℤ) :
    ν (a*n) = σ (ν a) * (D / σ D) := by
  have nz := sphericalGlobalDimension_ne_zero p hs
  have nz' := (map_ne_zero σ).mpr nz
  apply mul_left_cancel₀ nz
  rw [← integerGaussSum_center p hs,center_integerGaussSum_galois p hs σ n inv,
    integerGaussSum_center,map_mul]
  field_simp


/-- Equation (4.18). The identity of ratios also holds under the convention
that division by zero is zero. The phase interpretation uses nonvanishing. -/
theorem higherCentralCharge_center_mul (a : ℤ) :
    higherCentralCharge (r) (a*n) = σ (ν a) / (‖σ (ν a)‖ : ℂ) := by
  have h : g (a*n) = σ (ν a) * (D^2 / σ D) := by
    rw [integerGaussSum_center,signedRegularIndicator_galois p hs σ n inv]
    ring
  obtain ⟨x,hx,ex⟩ := conjugate_spherical_dimension_positive p hs (RingEquiv.refl ℂ)
  change D = (x : ℂ) at ex
  obtain ⟨y,hy,ey⟩ := conjugate_spherical_dimension_positive p hs σ
  have pos := div_pos (pow_pos hx 2) hy
  unfold higherCentralCharge
  rw [h,ey,ex,← Complex.ofReal_pow,← Complex.ofReal_div,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg pos.le,Complex.ofReal_mul,
    mul_div_mul_right _ _ (Complex.ofReal_ne_zero.mpr pos.ne')]

/-- Equation (4.19), including the value of the negative moment. -/
theorem higherGaussSum_center_coprime :
    g n = D ^ 2 / σ D ∧ g (-n) = g n ∧ higherCentralCharge (r) n = 1 := by
  have nz := sphericalGlobalDimension_ne_zero p hs
  have snz := (map_ne_zero σ).mpr nz
  have h := center_integerGaussSum_galois p hs σ n inv 1
  rw [one_mul,integerGaussSum_one,centerGaussSum_eq_dimension p hs _ (centerBraidingTwist_induced p)] at h
  have eq : g n = D ^ 2 / σ D := h.trans (by field_simp)
  refine ⟨eq,?_⟩
  obtain ⟨x,hx,ex⟩ := conjugate_spherical_dimension_positive p hs (RingEquiv.refl ℂ)
  change D = (x : ℂ) at ex
  obtain ⟨y,hy,ey⟩ := conjugate_spherical_dimension_positive p hs σ
  have pos := div_pos (pow_pos hx 2) hy
  unfold higherCentralCharge
  rw [integerGaussSum_neg,eq,ey,ex,← Complex.ofReal_pow,← Complex.ofReal_div,
    Complex.conj_ofReal,Complex.norm_real,Real.norm_of_nonneg pos.le,
    div_self (Complex.ofReal_ne_zero.mpr pos.ne')]
  exact ⟨rfl,rfl⟩


omit inv in
/-- No Galois automorphism or positivity witness is required as input. -/
theorem higherCentralCharge_center (cop : n.natAbs.Coprime (ribbonTwistLevel (r))) :
    higherCentralCharge (r) n = 1 := by
  obtain ⟨τ,hτ⟩ := inverse_power_automorphism (ribbonTwistLevel_pos (r)) n cop
  exact (higherGaussSum_center_coprime p hs τ n
    (fun i => hτ _ ((ribbonTwistLevel_dvd_iff (r) _).mp (dvd_refl _) i))).2.2

end CatLib.FusionCenter
