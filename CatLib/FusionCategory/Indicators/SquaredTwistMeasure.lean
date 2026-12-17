/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:37:59 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Center.GaussSums
public import CatLib.FusionCategory.Center.InducedUnitCharacters
public import CatLib.FusionCategory.Center.TwistMeasure
public import CatLib.FusionCategory.Indicators.SecondIndicator

/-! # A second-indicator bound on any squared-twist-one sector -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory CategoryTheory.MonoidalCategory CatLib CatLib.FusionCenter CatLib.CharacterProjector
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

/-- The first moment of the squared-twist probability measure is the
dimension-weighted sum of second indicators divided by the global dimension. -/
theorem center_squared_twist_moment (p : PivotalStructure C) (hs : p.IsSpherical) :
    ∑ b, centerWeight p b * centerTwistSquare p hs b =
      (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep * secondIndicator p i.rep) /
      (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2) := by
  let r := ribbonCenterOfSpherical ℂ p hs
  let D := ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep^2
  have nz : D ≠ 0 := sphericalGlobalDimension_ne_zero p hs
  have ht := centerBraidingTwist_induced p
  have raw := center_gaussSum_pow p r ht 2
  have tr (i : SimpleClass C) : inductionTwistTrace r i 2 =
      D * secondIndicator p i.rep := induction_twistSquare_trace p hs r ht i.rep
  simp_rw [centerDimension_eq_pivotalDimension p r ht, tr] at raw
  have eq : ∑ b : SimpleClass (Center C), pivotalDimension ℂ p b.rep.1^2 * twistScalar ℂ r b^2 =
      D*(∑ i : SimpleClass C, pivotalDimension ℂ p i.rep*secondIndicator p i.rep) := by
    rw [raw,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  change (∑ b : SimpleClass (Center C), (pivotalDimension ℂ p b.rep.1 / D)^2 * twistScalar ℂ r b^2) = _
  simp_rw [div_pow,div_mul_eq_mul_div]
  rw [← Finset.sum_div,eq]
  change D*_ / D^2 = _ / D
  field_simp [nz]

/-- At every Galois embedding, the mass of any forced sector with squared
twist one is bounded by the actual spherical dimensions and second indicators. -/
theorem square_sector_bound (p : PivotalStructure C) (hs : p.IsSpherical)
    (σ : ℂ ≃ₐ[ℚ] ℂ) (T : Finset (SimpleClass (Center C)))
    (tw : ∀ b ∈ T, centerTwistSquare p hs b = 1) :
    (σ (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep^2)).re *
      (2*(σ (∑ b ∈ T, centerWeight p b)).re-1) ≤
      ∑ i : SimpleClass C, ‖σ (pivotalDimension ℂ p i.rep)‖ := by
  let w (b : SimpleClass (Center C)) := (σ (centerWeight p b)).re
  let x (b : SimpleClass (Center C)) := (σ (centerTwistSquare p hs b)).re
  let D := ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep^2
  have ⟨mass,pos,torsion⟩ := centerMeasure_properties p hs
  have wsum : ∑ b, w b = 1 := by dsimp only [w]; rw [← Complex.re_sum,← map_sum,mass,map_one,Complex.one_re]
  have left (b) : -1 ≤ x b := by
    obtain ⟨n,hn,pow⟩ := torsion b
    have norm := Complex.norm_eq_one_of_pow_eq_one (show (σ (centerTwistSquare p hs b))^n = 1 by
      rw [← map_pow,pow,map_one]) hn.ne'
    have h := (abs_le.mp (Complex.abs_re_le_norm (σ (centerTwistSquare p hs b)))).1
    rwa [norm] at h
  have element (b) : 0 ≤ w b + w b*x b := by nlinarith only [mul_nonneg (pos σ b).1 (show 0 ≤ 1+x b by linarith only [left b])]
  have atom : 2*(∑ b ∈ T, w b)-1 ≤ ∑ b, w b*x b := by
    have sum := Finset.sum_le_univ_sum_of_nonneg element (s := T)
    have on : ∑ b ∈ T, (w b+w b*x b) = 2*∑ b ∈ T, w b := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      simp [x,tw b hb,two_mul]
    rw [on,Finset.sum_add_distrib,wsum] at sum
    linarith only [sum]
  have eq := congrArg (fun z : ℂ => (σ z).re) (center_squared_twist_moment p hs)
  have cg := InducedUnit.codegree_galois_positive (pivotalCharacter p) (fun i => by
    simp only [pivotalCharacter_of]
    exact congrArg (TensorCategory.unitEndEquiv (C := C) (k := ℂ)).symm (hs i.rep).symm) σ.toRingEquiv
  change 0 < (σ (codegree (pivotalCharacter p))).re ∧ _ at cg
  have dEq : codegree (pivotalCharacter p) = D := by simp [D,codegree]
  rw [dEq] at cg
  have realD : ((σ D).re : ℂ) = σ D := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr cg.2)
  let S := ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep*secondIndicator p i.rep
  have product (b) : (σ (centerWeight p b * centerTwistSquare p hs b)).re = w b*x b := by
    simp [map_mul,Complex.mul_re,(pos σ b).2,w,x]
  change (σ (∑ b, centerWeight p b * centerTwistSquare p hs b)).re = (σ (S/D)).re at eq
  rw [map_sum,Complex.re_sum,map_div₀,← realD] at eq
  simp only [product,Complex.div_ofReal_re] at eq
  have bound : (σ S).re ≤ ∑ i : SimpleClass C, ‖σ (pivotalDimension ℂ p i.rep)‖ := by
    simp only [S,map_sum,Complex.re_sum,map_mul]
    apply Finset.sum_le_sum
    intro i _
    apply (Complex.re_le_norm _).trans
    rcases secondIndicator_simple p i.rep with h | h | h <;> simp [h]
  change (σ D).re*(2*(σ (∑ b ∈ T, centerWeight p b)).re-1) ≤ _
  have wt : (σ (∑ b ∈ T, centerWeight p b)).re = ∑ b ∈ T, w b := by rw [map_sum,Complex.re_sum]
  rw [wt]
  rw [eq] at atom
  exact (le_of_eq (mul_comm ..)).trans (((le_div_iff₀ cg.1).mp atom).trans bound)

end CatLib.FusionCenter
