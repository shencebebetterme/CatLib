/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionCategory.Center.RibbonCenter
public import CatLib.FusionCategory.Indicators.HigherIndicatorFormula
public import CatLib.FusionCategory.Indicators.HigherRotationCoordinates
public import CatLib.FusionCategory.Indicators.IndicatorTraceConjugation
public import CatLib.FusionCategory.Center.InductionMarkovTraceAll
public import CatLib.FusionCategory.Indicators.SecondIndicatorAdditivity
public import CatLib.FusionCategory.Sphericalization.TwistPowers
public import CatLib.FusionCategory.Dimension.GaloisDimension

/-! # Higher Frobenius–Schur indicators from the ribbon center

The normalized induction trace is a cyclotomic number in its tensor
degree. Every positive twist trace equals the global dimension times the trace
of cyclic rotation on the invariant tensors of the dual inducing object.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CatLib
open CatLib.FusionCenter
open scoped ComplexConjugate
namespace CatLib
set_option backward.isDefEq.respectTransparency false

/-- Complex conjugation preserves the field of indicator values in each degree. -/
theorem conj_mem_indicatorValueField {n : ℕ} {z : ℂ} (hz : z ∈ indicatorValueField ℂ n) :
    conj z ∈ indicatorValueField ℂ n := by
  let K := indicatorValueField ℂ n
  let σ := (Complex.conjAe.restrictScalars ℚ).toAlgHom
  have h : K ≤ K.comap σ := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    apply IntermediateField.subset_adjoin (F := ℚ)
    change σ x ^ n = 1
    exact (map_pow σ x n).symm.trans ((congrArg σ hx).trans (map_one σ))
  exact h hz

section ExplicitCenter

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    [RigidCategory (Center C)] [IsFusionCategory ℂ (Center C)]

/-- The negative twist trace on induction computes the inverse rotation
of the dual invariant tensors in every positive degree. -/
theorem induction_inverseTwist_trace_higher (p : PivotalStructure C) (hs : p.IsSpherical)
    (r : RibbonStructure (Center C)) (ht : CenterTwistInducedBy p r.toBraidingTwist) (V : C) (n : ℕ) :
    let Z := centralInductionObj ℂ V
    ribbonTrace ℂ r Z (End.of (r.θ.inv.app Z)^(n+1)).asHom =
      (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2) * inverseRotationIndicator p (Vᘁ : C) n := by
  intro Z
  obtain ⟨e, tail, head, test, htail, hhead⟩ := iterated_rotation_coordinates V n
  rw [ribbonMarkovTrace_all p hs r ht]
  exact congrArg (_ * ·) (inverseTwist_cut_of_word_coordinates p hs r.toBraidingTwist ht V n
    e tail head test htail hhead)

/-- For the positive twist the normalized invariant-tensor trace is
complex conjugated. -/
theorem induction_twist_trace_higher (p : PivotalStructure C) (hs : p.IsSpherical)
    (r : RibbonStructure (Center C)) (ht : CenterTwistInducedBy p r.toBraidingTwist) (V : C) (n : ℕ) :
    let Z := centralInductionObj ℂ V
    ribbonTrace ℂ r Z (End.of (r.θ.hom.app Z)^(n+1)).asHom =
      (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2) * conj (inverseRotationIndicator p (Vᘁ : C) n) := by
  intro Z
  apply (starRingEnd ℂ).injective
  rw [conj_center_twist_pow p hs r ht, induction_inverseTwist_trace_higher p hs r ht]
  simp [CatLib.sphericalDimension_real p hs]

/-- The normalized positive twist uses the forward cyclic rotation on the
invariant tensors of the dual object in the chosen duality convention. -/
theorem induction_twist_trace_rotation (p : PivotalStructure C) (hs : p.IsSpherical)
    (r : RibbonStructure (Center C)) (ht : CenterTwistInducedBy p r.toBraidingTwist) (V : C) (n : ℕ) :
    let Z := centralInductionObj ℂ V
    ribbonTrace ℂ r Z (End.of (r.θ.hom.app Z)^(n+1)).asHom =
      (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2) *
        LinearMap.trace ℂ _ (cyclicRotationLinear ℂ p (Vᘁ : C) n) := by
  intro Z
  rw [induction_twist_trace_higher p hs r ht V n]
  exact congrArg (_ * ·) (conj_trace_reverse _ n (cyclicRotationLinear_pow ℂ p
    (Iso.ext (pivotal_unit_component p)) _ n))

/-- The normalized positive twist trace on induction of every object
belongs to the cyclotomic field of the corresponding order. -/
theorem normalized_inductionTwist_mem (p : PivotalStructure C) (hs : p.IsSpherical)
    (r : RibbonStructure (Center C)) (ht : CenterTwistInducedBy p r.toBraidingTwist) (V : C) (n : ℕ) :
    let Z := centralInductionObj ℂ V
    ribbonTrace ℂ r Z (End.of (r.θ.hom.app Z)^n).asHom /
      (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2) ∈ indicatorValueField ℂ n := by
  intro Z
  cases n with
  | zero => apply IntermediateField.subset_adjoin; simp
  | succ n =>
    rw [induction_twist_trace_rotation p hs r ht, mul_div_cancel_left₀ _ (sphericalGlobalDimension_ne_zero p hs)]
    exact cyclicRotationTrace_mem p _ n

end ExplicitCenter

namespace SphericalFusionCategory

attribute [local instance] FusionCenter.centerRigid

variable {C : Type*} [Category* C] [S : SphericalFusionCategory ℂ C] [Fintype (SimpleClass C)]

local instance : IsFusionCategory ℂ (Center C) := fusionCategory_center ℂ C

/-- On the canonical ribbon center the positive induction twist in degree `n+1`
computes the forward cyclic rotation for the chosen spherical pivot. -/
theorem induction_twist_trace_rotation (V : C) (n : ℕ) :
    let r := centerRibbon ℂ C
    let Z := centralInductionObj ℂ V
    ribbonTrace ℂ r Z (End.of (r.θ.hom.app Z) ^ (n+1)).asHom =
      (∑ i : SimpleClass C, pivotalDimension ℂ S.pivotal i.rep ^ 2) *
        LinearMap.trace ℂ _ (cyclicRotationLinear ℂ S.pivotal (Vᘁ : C) n) :=
  CatLib.induction_twist_trace_rotation S.pivotal S.traceSpherical.isSpherical
    (centerRibbon ℂ C) (centerBraidingTwist_induced _) V n

/-- The normalized induction twist in the canonical ribbon center takes values
in the cyclotomic field of its tensor degree. -/
theorem normalized_inductionTwist_mem (V : C) (n : ℕ) :
    let r := centerRibbon ℂ C
    let Z := centralInductionObj ℂ V
    ribbonTrace ℂ r Z (End.of (r.θ.hom.app Z) ^ n).asHom /
        (∑ i : SimpleClass C, pivotalDimension ℂ S.pivotal i.rep ^ 2) ∈ indicatorValueField ℂ n :=
  CatLib.normalized_inductionTwist_mem S.pivotal S.traceSpherical.isSpherical
    (centerRibbon ℂ C) (centerBraidingTwist_induced _) V n

end SphericalFusionCategory
end CatLib
