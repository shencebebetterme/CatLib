/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 23:38:50 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.NumberTheory.ShortTwistPolynomials
public import CatLib.FusionCategory.Indicators.RotationTraceBound
public import CatLib.FusionCategory.Indicators.SquaredTwistMeasure

/-! # The second and third short twist inequalities

The Fejér polynomials in Dong–Palcoux–Plessis §4.2 apply at every
embedding of a spherical category. The weights are the squares of the
central dimensions, so they remain positive at every embedding. -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory CategoryTheory.MonoidalCategory CatLib CatLib.CharacterProjector
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

/-- The central twist-one mass obeys the first two DPP short polynomial
bounds. The second indicator is bounded by one, while the third is bounded
by the number of cubic invariant tensors. -/
theorem spherical_short_indicator_bounds (p : PivotalStructure C) (hs : p.IsSpherical)
    (σ : ℂ ≃ₐ[ℚ] ℂ) :
    let D := (σ (∑ i : SimpleClass C,pivotalDimension ℂ p i.rep^2)).re
    let r := ribbonCenterOfSpherical ℂ p hs
    let a := ∑ b : SimpleClass (Center C),
      if twistScalar ℂ r b=1 then (σ (centerWeight p b)).re else 0
    let S := ∑ i : SimpleClass C, ‖σ (pivotalDimension ℂ p i.rep)‖
    let A := ∑ i : SimpleClass C, ‖σ (pivotalDimension ℂ p i.rep)‖ *
      Module.finrank ℂ (𝟙_ C ⟶ tensorPowerObject (i.repᘁ : C) 3)
    9*D*a≤3*D+4+2*S ∧ 36*D*a≤10*D+16+8*S+2*A := by
  classical
  intro D r a S A
  let G := ∑ i : SimpleClass C,pivotalDimension ℂ p i.rep^2
  let d (i : SimpleClass C) := pivotalDimension ℂ p i.rep
  let w (b : SimpleClass (Center C)) := (σ (centerWeight p b)).re
  let z (b : SimpleClass (Center C)) := σ (twistScalar ℂ r b)
  let moment (k : ℕ) := ∑ b, w b*((z b)^k).re
  have ht := centerBraidingTwist_induced p
  have hg := InducedUnit.codegree_galois_positive (pivotalCharacter p) (fun i => by
    simp only [pivotalCharacter_of]
    exact congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (hs i.rep).symm) σ.toRingEquiv
  have value : CharacterProjector.codegree (pivotalCharacter p)=G := by simp [G,CharacterProjector.codegree]
  change 0 < (σ (CharacterProjector.codegree (pivotalCharacter p))).re ∧ _ at hg
  rw [value] at hg
  have gpos : 0<D := hg.1
  have realD : (D:ℂ)=σ G := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hg.2)
  obtain ⟨total,nonneg,_⟩ := centerMeasure_properties p hs
  have normalized (k : ℕ) :
      (∑ b,centerWeight p b*(twistScalar ℂ r b)^k) =
        (∑ b : SimpleClass (Center C),(pivotalDimension ℂ p b.rep.1)^2*(twistScalar ℂ r b)^k)/G^2 := by
    simp [centerWeight,G,div_pow,div_mul_eq_mul_div,Finset.sum_div]
  have scale (k : ℕ) (y : ℂ)
      (h : (∑ b : SimpleClass (Center C), (ribbonTrace ℂ r b.rep (𝟙 b.rep))^2*
        (twistScalar ℂ r b)^k)=G*y) : D*moment k=(σ y).re := by
    simp_rw [centerDimension_eq_pivotalDimension p r ht] at h
    have eq : (∑ b, centerWeight p b*(twistScalar ℂ r b)^k)=y/G := by
      rw [normalized,h]
      field_simp [sphericalGlobalDimension_ne_zero p hs]
    have mapped := congrArg (fun x : ℂ => (σ x).re) eq
    simp only [map_sum,map_mul,map_pow,map_div₀,Complex.re_sum,Complex.mul_re,
      (nonneg σ _).2,zero_mul,sub_zero,←realD,Complex.div_ofReal_re] at mapped
    exact (mul_comm ..).trans ((eq_div_iff gpos.ne').mp mapped)
  have totalW : (∑ b,w b)=1 := by simp [w,←Complex.re_sum,←map_sum,total]
  have torsion (b) : ‖z b‖=1 := by
    obtain ⟨n,hn,pow⟩ := isOfFinOrder_iff_pow_eq_one.mp
      (twistScalar_isOfFinOrder ℂ r b (Vafa.simpleTwist_isOfFinOrder ℂ r b))
    exact Complex.norm_eq_one_of_pow_eq_one (show (z b)^n=1 by
      change (σ _)^_=1; rw [←map_pow,pow,map_one]) hn.ne'
  have inequalities := short_indicator_atom_bounds w z (fun b => (nonneg σ b).1) torsion
  change 9*(∑ b, if z b=1 then w b else 0)≤3*(∑ b,w b)+4*moment 1+2*moment 2 ∧
      36*(∑ b, if z b=1 then w b else 0)≤10*(∑ b,w b)+16*moment 1+8*moment 2+2*moment 3 at inequalities
  have atom : (∑ b,if z b=1 then w b else 0)=a := by simp [z,w,a]
  rw [totalW,atom] at inequalities
  have one : D*moment 1=1 := by
    have h := scale 1 1 (by simpa using FusionCenter.center_gaussSum p hs r ht)
    simpa using h
  have two : D*moment 2≤S := by
    let y := ∑ i : SimpleClass C,d i*secondIndicator p i.rep
    have h := scale 2 y (by
      rw [FusionCenter.center_gaussSum_pow p r ht]
      have tr (i : SimpleClass C) : FusionCenter.inductionTwistTrace r i 2=G*secondIndicator p i.rep :=
        induction_twistSquare_trace p hs r ht i.rep
      simp only [tr,y,d,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)
    rw [h]
    simp only [y,map_sum,Complex.re_sum,map_mul]
    exact Finset.sum_le_sum (fun i _ => (Complex.re_le_norm _).trans (by
      rw [norm_mul]; rcases secondIndicator_simple p i.rep with h | h | h <;> simp [h,d]))
  have three : D*moment 3≤A := by
    let T (i : SimpleClass C) := cyclicRotationLinear ℂ p (i.repᘁ : C) 2
    let y := ∑ i : SimpleClass C,d i*LinearMap.trace ℂ _ (T i)
    have h := scale 3 y (by
      rw [FusionCenter.center_gaussSum_pow p r ht]
      have tr (i : SimpleClass C) : FusionCenter.inductionTwistTrace r i 3=G*LinearMap.trace ℂ _ (T i) :=
        induction_twist_trace_rotation p hs r ht i.rep 2
      simp only [tr,y,d,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)
    rw [h]
    simp only [y,map_sum,Complex.re_sum,map_mul]
    apply Finset.sum_le_sum
    intro i _
    apply (Complex.re_le_norm _).trans
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (finiteOrderTrace_norm_le_finrank (T i) (by decide : 0<2+1)
      (cyclicRotationLinear_pow ℂ p (Iso.ext (pivotal_unit_component p)) _ 2) σ) (norm_nonneg _)
  constructor
  · linarith only [mul_le_mul_of_nonneg_left inequalities.1 gpos.le,one,two]
  · linarith only [mul_le_mul_of_nonneg_left inequalities.2 gpos.le,one,two,three]

end CatLib.FusionCenter
