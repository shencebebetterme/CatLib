/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 02:28:46 +08:00
-/
module

public import CatLib.Modular.LevelReduction
public import CatLib.FusionCategory.Center.CongruenceTheorem
public import CatLib.FusionCategory.Dimension.CodegreeDNumber

/-! # Prime divisors of the Frobenius–Schur exponent

We use `FSexp(C) = ord(θ_{Z(C)})`. The scaled braid relation detects bad
reduction at every prime of this order. Compare Bruillard, Ng, Rowell and
Wang, *Rank-finiteness for modular categories*, Theorem 3.9.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical Matrix
attribute [local instance] FusionCenter.centerRigid
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (p : PivotalStructure C) (hs : p.IsSpherical)

/-- The spherical dimension `∑ᵢ dim(Xᵢ)²` as an algebraic integer. -/
def sphericalDimensionInteger : integralClosure ℤ ℂ :=
  ⟨∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2,
    IsIntegral.sum _ fun _ _ => (pivotalDimension_isIntegral ℂ p _).pow 2⟩

section Ribbon
variable [BraidedCategory C] (r : RibbonStructure C)

/-- The Hopf link `Sᵢⱼ = dᵢ χᵢ(Xⱼ)` is an algebraic integer. -/
theorem sMatrix_isIntegral (i j : SimpleClass C) : IsIntegral ℤ (r.sMatrix ℂ i j) := by
  have h := grothendieck_character_isIntegral (hopfLinkCharacter r i) (GrothendieckRing.of j.rep)
  rw [hopfLinkCharacter_simple] at h
  have d : IsIntegral ℤ (ribbonTrace ℂ r i.rep (𝟙 _)) := by
    rw [ribbonTrace_id_eq_pivotalDimension]
    exact pivotalDimension_isIntegral ℂ _ _
  simpa only [div_mul_cancel₀ _ (ribbonDimension_ne_zero r i)] using h.mul d

omit [Fintype (SimpleClass C)] in
/-- The tensor unit has twist eigenvalue `θ₀ = 1`. -/
theorem twistScalar_vacuum : twistScalar ℂ r (fusionUnitClass ℂ) = 1 := by
  let v := fusionUnitClass (C := C) ℂ
  exact twistScalar_eq_one_of_occurs ℂ r (𝟙_ C) (twist_tensorUnit r.toBraidingTwist) v (by
    rw [(Linear.homCongr ℂ (Iso.refl v.rep) (fusionUnitClassRepIso (C:=C) ℂ).symm).finrank_eq,
      finrank_endomorphism_simple_eq_one]; decide)

end Ribbon

variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    {q : ℕ} {K : Type*} [CommRing K] [IsDomain K] [CharP K q]

/-- The Frobenius–Schur exponent is the exact common twist order in `Z(C)`. -/
def frobeniusSchurExponent : ℕ := ribbonTwistLevel (ribbonCenterOfSpherical ℂ p hs)

include hs in
/-- Cauchy divisibility for every induced center ribbon structure.
If `q ∣ ord(θ)`, the reduction of `dim(C)` in characteristic `q` vanishes. -/
theorem sphericalDimension_eq_zero_of_dvd_level
    (r : RibbonStructure (Center C)) (ht : CenterTwistInducedBy p r.toBraidingTwist)
    (f : integralClosure ℤ ℂ →+* K) (hq : q.Prime) (dvd : q ∣ ribbonTwistLevel r) :
    f (sphericalDimensionInteger p) = 0 := by
  let := FusionCategory.ofExisting ℂ (Center C)
  have dn := sphericalGlobalDimension_ne_zero p hs
  refine (centerCongruenceMatrices p hs r ht).scale_eq_zero hq dvd f
    (sphericalDimensionInteger p) dn ?_ ?_ (fusionUnitClass ℂ) ?_ ?_ ?_
  · intro i j
    simp only [centerNormalizedS, Matrix.of_apply, sphericalDimensionInteger, mul_div_cancel₀ _ dn]
    exact sMatrix_isIntegral r i j
  · change (centerNormalizedS p r)ᵀ ^ 4 = 1
    rw [← Matrix.transpose_pow, centerNormalizedS_pow_four p hs r ht, Matrix.transpose_one]
  · rw [twistScalar_vacuum, inv_one]
  · intro i
    simp only [centerNormalizedS, Matrix.of_apply, ModularDimension.sMatrix_vacuum]
    exact div_ne_zero (ribbonDimension_ne_zero r i) dn
  · intro m hm
    exact (ribbonTwistLevel_dvd_iff r m).mpr fun i => inv_eq_one.mp (by rw [← inv_pow]; exact hm i)

/-- For any reduction `φ` of the algebraic integers, `q ∣ FSexp(C)` implies
`φ(dim(C)) = 0`. -/
theorem sphericalDimension_eq_zero_of_dvd_exponent (f : integralClosure ℤ ℂ →+* K)
    (hq : q.Prime) (dvd : q ∣ frobeniusSchurExponent p hs) :
    f (sphericalDimensionInteger p) = 0 :=
  sphericalDimension_eq_zero_of_dvd_level p hs _ (centerBraidingTwist_induced p) f hq dvd

end CatLib
