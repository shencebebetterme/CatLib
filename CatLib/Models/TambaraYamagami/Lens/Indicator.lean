/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 07:20:20 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Lens.Comparison
public import CatLib.Models.TambaraYamagami.Lens.Zeta
public import CatLib.FusionCategory.Indicators.HigherIndicator
public import CatLib.FusionCategory.Center.RestrictionSpectrum

/-! # The higher indicators of the duality object in the lens-space convention -/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami.Lens
open CategoryTheory Bicharacter FusionCenter
open scoped Classical
attribute [local instance] centerRigid FusionCategory.center
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
variable {A : Type} [AddCommGroup A] [LinearOrder A] [Fintype A]
    (χ : A → A → ℂˣ) (τ : ℂ) [IsParameterPair χ τ]
local notation "TY" => Category χ τ
local notation "Z" => Center (Category χ τ)
local instance indicatorBraiding : BraidedFusionCategory ℂ Z := BraidedFusionCategory.ofExisting ℂ _
local instance indicatorLabels : Fintype (SimpleClass (TY)) := SimpleClass.fintype ℂ _
local instance indicatorCenterLabels : Fintype (SimpleClass (Z)) := SimpleClass.fintype ℂ _


open MonoidalCategory Label Double
attribute [local instance] Bicharacter.refinementCount
local notation "d" => (Real.sqrt (Fintype.card A) : ℂ)
local notation "X" => SimpleClass.rep (simpleEquiv χ τ duality)
local notation "N" => (Fintype.card A : ℂ)

theorem duality_support (l : Labels χ) :
    Module.finrank ℂ ((label χ τ l).rep ⟶ centralInductionObj ℂ (X)) =
      if duality ∈ (crossing χ τ l).support then 1 else 0 := by
  rw [Restriction.induction_coeff]
  change Module.finrank ℂ ((X) ⟶ (Center.forget (TY)).obj (label χ τ l).rep) = _
  rw [label,(Linear.homCongr ℂ (Iso.refl (X)) ((Center.forget (TY)).mapIso
    (SimpleClass.repOfIso (obj χ τ l)))).finrank_eq,simple_multiplicity]
  exact GradedVec.supportedLines_finrank ℂ _ (Set.toFinite _) _

section
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
theorem inverse_trace (r : RibbonStructure C) (Y : C) (p : ℕ) :
    ribbonTrace ℂ r Y (End.of (r.θ.inv.app Y) ^ p).asHom = ∑ i : SimpleClass C,
      (Module.finrank ℂ (i.rep ⟶ Y) : ℂ) * ((twistScalar ℂ r i)⁻¹ ^ p) *
      ribbonSimpleDimension r i := by
  have components (U : C) : ((End.of r.θ.inv ^ p).asHom).app U =
      (End.of (r.θ.inv.app U) ^ p).asHom := by induction p <;> simp_all [pow_succ]
  have h := ribbonTrace_sum_simples ℂ r ((End.of r.θ.inv ^ p).asHom) Y
  simp_rw [components] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  have s : (twistScalar ℂ r i)⁻¹ • 𝟙 i.rep = r.θ.inv.app i.rep :=
    balancedTwistScalar_inv_smul_id ℂ r.toBraidingTwist i
  rw [← s]
  change _ * ribbonTrace ℂ r i.rep ((((twistScalar ℂ r i)⁻¹ • (1 : End i.rep)) ^ p).asHom) = _
  rw [smul_pow,one_pow]
  change _ * ribbonTrace ℂ r i.rep (_ • 𝟙 i.rep) = _
  rw [map_smul, smul_eq_mul, mul_assoc,ribbonTrace_id_eq_ribbonSimpleDimension]
end

variable {χ τ} {r : RibbonStructure (Center (Category χ τ))} (hr : PositiveRibbon r)
include hr in
theorem duality_sum (n : ℕ) :
    ribbonTrace ℂ r (centralInductionObj ℂ (X))
      (End.of (r.θ.inv.app (centralInductionObj ℂ (X))) ^ n).asHom =
      ∑ q : Refinements χ, ((-delta χ τ q)^n + delta χ τ q ^ n) * (d) := by
  rw [inverse_trace,← (labels χ τ).sum_comp]
  change (∑ l : Labels χ,
    (Module.finrank ℂ ((label χ τ l).rep ⟶ centralInductionObj ℂ (X)) : ℂ) *
    ((twistScalar ℂ r (label χ τ l))⁻¹ ^ n) * ribbonSimpleDimension r (label χ τ l)) = _
  simp_rw [duality_support]
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [support_single,support_pair,support_defect,Fintype.sum_prod_type,other_twist hr,
    Double.dimension hr,weight,add_mul,add_comm]

variable (p : PivotalStructure (Category χ τ)) (hs : p.IsSpherical)
    (hd : ∀ i : SimpleClass (Category χ τ),
      pivotalDimension ℂ p i.rep = (fusionFPDim ℂ i.rep : ℂ))

include hs hd

theorem duality_trace (n : ℕ) :
    2 * (N) * inverseRotationIndicator p ((X)ᘁ : TY) n =
      ∑ q : Refinements χ, ((-delta χ τ q)^(n+1) + delta χ τ q ^ (n+1)) * (d) := by
  let r := ribbonCenterOfSpherical ℂ p hs
  have ht : CenterTwistInducedBy p r.toBraidingTwist := centerBraidingTwist_induced p
  have hpos : PositiveRibbon r := by
    intro i
    rw [← ribbonTrace_id_eq_ribbonSimpleDimension,centerDimension_eq_pivotalDimension p r ht,
      ← fpDim_center_underlying,pivotalDimension_sum_simples,fusionFPDim_sum_simples,Complex.ofReal_sum]
    simp only [hd,Complex.ofReal_mul,Complex.ofReal_natCast]
  have vol : (∑ i : SimpleClass (TY), pivotalDimension ℂ p i.rep ^ 2) = 2 * (N) := by
    have e := fusionGlobalFPDim_numbering ℂ (Equiv.refl (SimpleClass (TY)))
    rw [globalFPDim] at e
    simp only [hd,← Complex.ofReal_pow,← Complex.ofReal_sum]
    simpa using congrArg Complex.ofReal e.symm
  exact (congrArg (· * inverseRotationIndicator p ((X)ᘁ : TY) n) vol.symm).trans
    ((induction_inverseTwist_trace_higher p hs r ht (X) n).symm.trans (duality_sum hpos (n+1)))

theorem duality_odd (k : ℕ) : inverseRotationIndicator p ((X)ᘁ : TY) (2*k) = 0 := by
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α:=A))))
  rw [duality_trace p hs hd,mul_zero]
  exact Finset.sum_eq_zero fun q _ => by rw [Odd.neg_pow (show Odd (2*k+1) from ⟨k,rfl⟩),
    neg_add_cancel,zero_mul]

theorem duality_even {k n : ℕ} (e : n+1 = 2*k) :
    (d) * inverseRotationIndicator p ((X)ᘁ : TY) n = spectrum χ τ k := by
  have eq := duality_trace p hs hd n
  have t (q : Refinements χ) :
      ((-delta χ τ q)^(n+1) + delta χ τ q ^ (n+1)) * (d) =
        2 * (d) * square χ τ q ^ k := by
    rw [e,pow_mul,pow_mul,neg_sq,delta_sq]
    ring
  simp_rw [t,← Finset.mul_sum] at eq
  have dn : (d) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by positivity :
    (0 : ℝ) < Fintype.card A)).ne'
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) dn)
  rw [spectrum,← eq,← mul_assoc, mul_assoc (2:ℂ),← sq,root_card_sq]

local notation "sgn" => τ * (Real.sqrt (Fintype.card A) : ℂ)
local notation "rootT" => fun k => (Real.sqrt (torsion A k) : ℂ)
local notation "I" => inverseRotationIndicator p ((X)ᘁ : TY)

omit hs hd [LinearOrder A] in
theorem sign_sq (χ : A → A → ℂˣ) (τ : ℂ) [IsParameterPair χ τ] :
    (τ * (Real.sqrt (Fintype.card A) : ℂ))^2 = 1 := by
  rw [mul_pow,root_card_sq,mul_comm]
  exact IsParameterPair.card_mul_sq (χ:=χ)

theorem indicator_zeta {k n : ℕ} (e : n+1 = 2*k) :
    I n = (sgn)^k * rootT k * zeta χ k := by
  have dn : (d) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by positivity :
    (0 : ℝ) < Fintype.card A)).ne'
  apply mul_left_cancel₀ dn
  rw [duality_even p hs hd e,spectrum_zeta,scale_eq,scale_eq,torsion_one,Nat.cast_one,
    Real.sqrt_one,mul_one,Complex.ofReal_mul]
  ring

theorem indicator_zero_iff (q : Refinements χ) {k n : ℕ} (e : n+1 = 2*k) :
    I n = 0 ↔ ∃ a, k • a = 0 ∧ q.val a ^ k ≠ 1 := by
  have s : (sgn) ≠ 0 := fun h => by
    have w := sign_sq χ τ
    rw [h,zero_pow (by decide : 2 ≠ 0)] at w
    exact zero_ne_one w
  have ht : rootT k ≠ 0 := by
    dsimp only
    exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast (torsion_pos (A:=A) k) :
      (0:ℝ) < torsion A k)).ne'
  rw [indicator_zeta p hs hd e,mul_eq_zero,or_iff_right (mul_ne_zero (pow_ne_zero _ s) ht),
    zeta_zero_iff χ q]

theorem indicator_eight {k n : ℕ} (e : n+1 = 2*k) :
    I n = 0 ∨ (I n / rootT k)^8 = 1 := by
  rw [indicator_zeta p hs hd e]
  rcases zeta_eight χ k with z|z
  · left;rw [z,mul_zero]
  right
  have ht : rootT k ≠ 0 := by
    dsimp only
    exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast (torsion_pos (A:=A) k) :
      (0:ℝ) < torsion A k)).ne'
  rw [mul_right_comm,mul_div_cancel_right₀ _ ht,mul_pow,z,mul_one,← pow_mul,
    show k*8 = 2*(k*4) by ring,pow_mul,sign_sq χ τ,one_pow]

/-- The equality sign in Remark 2.2(iii) would give zero already at k = 1. -/
theorem printed_failure (q : Refinements χ) :
    I 1 ≠ 0 ∧ ∃ a, (1:ℕ) • a = 0 ∧ q.val a ^ 1 = 1 := by
  refine ⟨?_,0,smul_zero _,by rw [q.property.zero,one_pow]⟩
  rw [Ne,indicator_zero_iff p hs hd q (k:=1) (by decide)]
  rintro ⟨a,ha,hq⟩
  rw [one_smul] at ha
  exact hq (by rw [ha,q.property.zero,one_pow])

end CatLib.TambaraYamagami.Lens
