/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:13:31 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.SimpleInductionMeasure
public import CatLib.FusionCategory.Center.InductionGram
public import CatLib.FusionCategory.Frobenius.FaithfulOrbit

/-! # Small twist spectra of induced simple objects

The first two Frobenius–Schur moments constrain the number of different
twists over a simple whose dimension is not a unit. No sign or positivity
condition on the dimensions is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- The discrete measure of central constituents, with the common global
factor left in the moments. Its weights may have either sign. -/
structure TwistMoments {J : Type*} [Fintype J] (w z : J → ℂ) (D d ν : ℂ) : Prop where
  nz : D ≠ 0
  torsion : ∀ j, IsOfFinOrder (z j)
  realWeight : ∀ j, conj (w j) = w j
  mass : ∑ j, w j = D * d
  first : ∑ j, w j * z j = 0
  second : ∑ j, w j * z j ^ 2 = D * ν

namespace TwistMoments
variable {J : Type*} [Fintype J] {w z : J → ℂ} {D d ν : ℂ} (h : TwistMoments w z D d ν)
include h

theorem integral (a : J) : IsIntegral ℤ (z a) := by
  obtain ⟨n,hn,e⟩ := (h.torsion a).exists_pow_eq_one
  exact IsIntegral.of_pow hn (by rw [e]; exact isIntegral_one)

/-- A quadratic vanishing on the support forces the second indicator to
be a root of unity times the simple dimension. -/
theorem two (a b : J) (cover : ∀ j, w j ≠ 0 → z j = z a ∨ z j = z b) :
    ν = -(z a * z b) * d := by
  have eq : ∑ j, w j * z j ^ 2 =
      (z a + z b) * ∑ j, w j * z j - (z a * z b) * ∑ j, w j := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases zero : w j = 0
    · simp [zero]
    rcases cover j zero with e | e <;> rw [e] <;> ring
  rw [h.second,h.first,h.mass] at eq
  apply mul_left_cancel₀ h.nz
  rw [eq]
  ring

/-- Dividing the cubic by the twist introduces the conjugate first
moment, which also vanishes. -/
theorem three (a b c : J)
    (cover : ∀ j, w j ≠ 0 → z j = z a ∨ z j = z b ∨ z j = z c) :
    ν = -(z a * z b + z b * z c + z c * z a) * d := by
  have inv : ∑ j, w j * conj (z j) = 0 := by
    simpa only [map_sum,map_mul,h.realWeight,map_zero] using congrArg (starRingEnd ℂ) h.first
  have eq : ∑ j, w j * z j ^ 2 =
      (z a + z b + z c) * ∑ j, w j * z j -
      (z a * z b + z b * z c + z c * z a) * ∑ j, w j +
      z a * z b * z c * ∑ j, w j * conj (z j) := by
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases zero : w j = 0
    · simp [zero]
    obtain ⟨n,hn,e⟩ := (h.torsion j).exists_pow_eq_one
    have u : z j * conj (z j) = 1 := by
      rw [Complex.mul_conj',Complex.norm_eq_one_of_pow_eq_one e hn.ne',Complex.ofReal_one,one_pow]
    rcases cover j zero with t | t | t
    · rw [← t]; linear_combination -w j * z b * z c * u
    · rw [← t]; linear_combination -w j * z a * z c * u
    · rw [← t]; linear_combination -w j * z a * z b * u
  rw [h.second,h.first,h.mass,inv] at eq
  apply mul_left_cancel₀ h.nz
  rw [eq]
  ring


theorem exists_other (a b : J) (nonunit : ¬ IsIntegral ℤ (1 / d))
    (sign : ν = 0 ∨ ν = 1 ∨ ν = -1) :
    ∃ j, w j ≠ 0 ∧ z j ≠ z a ∧ z j ≠ z b := by
  by_contra! all
  have eq := h.two a b fun j hj => or_iff_not_imp_left.mpr (all j hj)
  have nz : d ≠ 0 := fun e => nonunit (by rw [e,div_zero]; exact isIntegral_zero)
  have torsion (j) : z j ≠ 0 := by
    obtain ⟨n,hn,e⟩ := (h.torsion j).exists_pow_eq_one
    exact fun hz => zero_ne_one ((zero_pow hn.ne').symm.trans ((congrArg (· ^ n) hz.symm).trans e))
  have integ := ((h.integral a).mul (h.integral b)).neg
  rcases sign with e | e | e
  · exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (torsion a) (torsion b))) nz (eq.symm.trans e)
  · apply nonunit
    rw [← e,eq,mul_div_cancel_right₀ _ nz]
    exact integ
  · apply nonunit
    rw [← neg_neg (1 : ℂ),← e,eq,← neg_mul,mul_div_cancel_right₀ _ nz]
    exact integ.neg

theorem exists_fourth (a b c : J) (nonunit : ¬ IsIntegral ℤ (1 / d))
    (sign : ν = 1 ∨ ν = -1) :
    ∃ j, w j ≠ 0 ∧ z j ≠ z a ∧ z j ≠ z b ∧ z j ≠ z c := by
  by_contra! all
  have eq := h.three a b c fun j hj =>
    or_iff_not_imp_left.mpr fun ha => or_iff_not_imp_left.mpr (all j hj ha)
  have nz : d ≠ 0 := fun e => nonunit (by rw [e,div_zero]; exact isIntegral_zero)
  have integ := ((((h.integral a).mul (h.integral b)).add
    ((h.integral b).mul (h.integral c))).add ((h.integral c).mul (h.integral a))).neg
  apply nonunit
  rcases sign with e | e
  · rw [← e,eq,mul_div_cancel_right₀ _ nz]
    exact integ
  · rw [← neg_neg (1 : ℂ),← e,eq,← neg_mul,mul_div_cancel_right₀ _ nz]
    exact integ.neg

end TwistMoments

attribute [local instance] centerRigid
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

/-- The measure on the actual simple constituents of central induction. -/
theorem induction_moments (p : PivotalStructure C) (hs : p.IsSpherical)
    (i : SimpleClass C) (unit : i ≠ fusionUnitClass ℂ) :
    TwistMoments
      (fun b : SimpleClass (Center C) =>
        (restrictionCoeff ℂ (Center.forget C) i b : ℂ) * pivotalDimension ℂ p b.rep.1)
      (twistScalar ℂ (ribbonCenterOfSpherical ℂ p hs))
      (∑ j : SimpleClass C, pivotalDimension ℂ p j.rep ^ 2)
      (pivotalDimension ℂ p i.rep) (secondIndicator p i.rep) := by
  let r := ribbonCenterOfSpherical ℂ p hs
  have ht := centerBraidingTwist_induced p
  let I := (inductionAdjunction (C := C) ℂ).1
  have spec (n : ℕ) :
      ∑ b : SimpleClass (Center C), ((restrictionCoeff ℂ (Center.forget C) i b : ℂ) *
        pivotalDimension ℂ p b.rep.1) * twistScalar ℂ r b ^ n =
        ribbonTrace ℂ r (I.obj i.rep) ((End.of (r.θ.hom.app (I.obj i.rep)) ^ n).asHom) := by
    rw [ribbonTrace_twist_pow]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [centerDimension_eq_pivotalDimension p r ht,
      show Module.finrank ℂ (b.rep ⟶ I.obj i.rep) = restrictionCoeff ℂ (Center.forget C) i b from
        adjoint_multiplicity ℂ (inductionAdjunction (C := C) ℂ).2 i b]
    ring
  refine ⟨sphericalGlobalDimension_ne_zero p hs,fun b =>
    twistScalar_isOfFinOrder ℂ r b (Vafa.simpleTwist_isOfFinOrder ℂ r b),
    fun b => by simp only [map_mul,map_natCast,sphericalDimension_real p hs],?_,?_,
    (spec 2).trans (induction_twistSquare_trace p hs r ht i.rep)⟩
  · have e := spec 0
    simp only [pow_zero,mul_one,End.one_asHom] at e
    rw [e]
    change ribbonTrace ℂ r (I.obj i.rep) (𝟙 (I.obj i.rep)) = _
    rw [centerDimension_eq_pivotalDimension p r ht]
    change pivotalDimension ℂ p (inductionEnd i.rep) = _
    rw [inductionEnd,pivotalDimension_biproduct,Finset.sum_mul]
    have hd (j : SimpleClass C) : pivotalDimension ℂ p (j.repᘁ : C) = pivotalDimension ℂ p j.rep :=
      congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (hs j.rep).symm
    simp_rw [pivotalDimension_tensor,hd]
    exact Finset.sum_congr rfl fun j _ => by ring
  · have e := induction_twistTrace_zero_of_hom_zero p hs r ht i.rep (by
      intro f
      by_contra hf
      let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
      have : IsIso f := (isIso_iff_nonzero f).mpr hf
      exact unit (by simpa [fusionUnitClass] using SimpleClass.of_eq_iff.mpr ⟨(asIso f).symm⟩))
    have one := spec 1
    simp only [pow_one] at one
    exact one.trans ((congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := Center C)).symm e).trans
      (map_zero _))

end CatLib.Frobenius.Tower
