/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:38:18 +08:00
-/
module

public import CatLib.FusionCategory.Center.GaussSums
public import CatLib.FusionCategory.Center.TwistMeasure
public import CatLib.FusionCategory.Indicators.HigherIndicator

/-! # Even twist moments and normalized induction traces -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory CategoryTheory.MonoidalCategory
attribute [local instance] centerRigid
section Spherical

variable {E : Type*} [Category* E] [FusionCategory ℂ E] [Fintype (SimpleClass E)]
  [IsFusionCategory ℂ (Center E)] [Fintype (SimpleClass (Center E))]
  (p : PivotalStructure E) (h : p.IsSpherical)

/-- Normalize the trace of the even twist power on induction by the
spherical global dimension of the base. -/
def normalizedInductionTrace (n : ℕ) (i : SimpleClass E) : ℂ :=
  inductionTwistTrace (FusionCenter.ribbonCenterOfSpherical ℂ p h) i (2*n) /
    ∑ j : SimpleClass E, pivotalDimension ℂ p j.rep ^ 2

omit [Fintype (SimpleClass (Center E))] in
theorem normalizedInductionTrace_unit (n : ℕ) :
    normalizedInductionTrace p h n (fusionUnitClass (C := E) ℂ) = 1 := by
  rw [normalizedInductionTrace, inductionTwistTrace_unit p h _ (centerBraidingTwist_induced p),
    div_self (sphericalGlobalDimension_ne_zero p h)]

/-- All even center moments equal the dimension-weighted sums of the
normalized even induction traces. -/
theorem centerWeight_twistPower (n : ℕ) :
    let D := ∑ i : SimpleClass E, pivotalDimension ℂ p i.rep ^ 2
    ∑ b, centerWeight p b * centerTwistSquare p h b ^ n =
      ∑ i, (pivotalDimension ℂ p i.rep / D) * normalizedInductionTrace p h n i := by
  intro D
  let r := FusionCenter.ribbonCenterOfSpherical ℂ p h
  have ht : CenterTwistInducedBy p r.toBraidingTwist := centerBraidingTwist_induced p
  have gs := center_gaussSum_pow p r ht (2*n)
  simp_rw [centerDimension_eq_pivotalDimension p r ht] at gs
  change (∑ b : SimpleClass (Center E), (pivotalDimension ℂ p b.rep.1 / D)^2 *
      (twistScalar ℂ r b ^ 2)^n) =
    ∑ i : SimpleClass E, (pivotalDimension ℂ p i.rep / D) * (inductionTwistTrace r i (2*n) / D)
  conv_lhs => simp only [div_pow, ← pow_mul, div_mul_eq_mul_div, ← Finset.sum_div]
  conv_rhs => simp only [div_mul_div_comm, ← pow_two, ← Finset.sum_div]
  rw [gs]

end Spherical

variable {E : Type*} [Category* E] [FusionCategory ℂ E] [Fintype (SimpleClass E)]
    [IsFusionCategory ℂ (Center E)]

/-- Every normalized even induction trace belongs
to the cyclotomic field of the actual twist degree. -/
theorem normalizedInductionTrace_mem_indicatorField (p : PivotalStructure E) (h : p.IsSpherical)
    (m : ℕ) (i : SimpleClass E) : normalizedInductionTrace p h m i ∈ indicatorValueField ℂ (2*m) :=
  normalized_inductionTwist_mem p h (FusionCenter.ribbonCenterOfSpherical ℂ p h) (centerBraidingTwist_induced p) i.rep (2*m)

section Restriction

variable {E : Type*} [Category* E] [FusionCategory ℂ E] [Fintype (SimpleClass E)]
  [IsFusionCategory ℂ (Center E)] [Fintype (SimpleClass (Center E))]

/-- Expanding an even induction trace at a single simple of the base gives
the signed first power of the central dimensions. -/
theorem normalizedInductionTrace_restriction (p : PivotalStructure E) (h : p.IsSpherical)
    (i : SimpleClass E) (n : ℕ) :
    normalizedInductionTrace p h n i =
      ∑ b : SimpleClass (Center E), (restrictionCoeff ℂ (Center.forget E) i b:ℂ) *
        (pivotalDimension ℂ p b.rep.1 / ∑ j : SimpleClass E,pivotalDimension ℂ p j.rep^2) *
        centerTwistSquare p h b^n := by
  let r := ribbonCenterOfSpherical ℂ p h
  let I := (inductionAdjunction (C:=E) ℂ).1
  let D := ∑ j : SimpleClass E,pivotalDimension ℂ p j.rep^2
  rw [normalizedInductionTrace,inductionTwistTrace,ribbonTrace_twist_pow,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro b _
  rw [adjoint_multiplicity ℂ (inductionAdjunction (C:=E) ℂ).2,
    centerDimension_eq_pivotalDimension p r (centerBraidingTwist_induced p)]
  change _ * twistScalar ℂ r b^(2*n)*_/D = _*(_/D)*(twistScalar ℂ r b^2)^n
  rw [pow_mul]
  ring

end Restriction
end CatLib.FusionCenter
