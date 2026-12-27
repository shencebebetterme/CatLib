/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:24:26 +08:00
-/
module
public import CatLib.FusionCategory.Indicators.RotationTransport
public import CatLib.Modular.RibbonIndicator

public import CatLib.FusionCategory.Center.BraidedPairLevel
public import CatLib.FusionCategory.Center.GaussSums
public import CatLib.FusionCategory.Indicators.HigherIndicator
public import CatLib.FusionCategory.Indicators.SecondIndicator
public import CatLib.Modular.HopfSeparation

/-! # Computing indicators by pairs of simple objects

Bantay, *The Frobenius–Schur indicator in conformal field theory*, and
Ng–Schauenburg, *Frobenius–Schur indicators and exponents of spherical
categories*, §7. For a modular category the two braided lifts enumerate
the simple objects in the center. The twist on a pair is the ratio of its
twists and the multiplicity in central induction is a fusion multiplicity.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory
open scoped Classical
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
  [Fintype (SimpleClass C)] (r : RibbonStructure C) (hm : r.IsModular ℂ)
local notation "L" => SimpleClass C
local notation "P" => r.toBraidingTwist.toPivotal
local notation "d" => ribbonSimpleDimension r
local notation "t" => twistScalar ℂ r
local notation "D" => ∑ a : L, pivotalDimension ℂ P (SimpleClass.rep a) ^ 2

include hm

/-- Write `N i j a` for the multiplicity of `a` in `i ⊗ j`. The trace of
`θ^m` on the induction of `a` is `∑ i, ∑ j, N i j a * (t i / t j)^m * d i * d j`. -/
theorem modular_inductionTwistTrace [IsFusionCategory ℂ (Center C)]
    [Fintype (SimpleClass (Center C))] (u : RibbonStructure (Center C))
    (hu : CenterTwistInducedBy P u.toBraidingTwist) (a : L) (m : ℕ) :
    inductionTwistTrace u a m = ribbonIndicatorNumerator ℂ r m a := by
  let sep := hopfLinkCharacter_injective_of_isModular r hm
  let e := braidedPairEquiv r P r.isSpherical sep u hu
  unfold inductionTwistTrace ribbonIndicatorNumerator ModularData.bantaySum
  rw [ribbonTrace_twist_pow, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  let b := braidedPairLabel r sep (i,j)
  let f : b.rep.1 ≅ i.rep ⊗ j.rep := (Center.forget C).mapIso (braidedPairLabelRepIso r sep i j)
  have mult : restrictionCoeff ℂ (Center.forget C) a b = fusionMultiplicity ℂ i.rep j.rep a.rep :=
    (Linear.homCongr ℂ (Iso.refl a.rep) f).finrank_eq
  have dim : ribbonTrace ℂ u b.rep (𝟙 _) = d i * d j := by
    rw [centerDimension_eq_pivotalDimension P u hu]
    have h : pivotalDimension ℂ P b.rep.1 = pivotalDimension ℂ P (i.rep ⊗ j.rep) :=
      congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (pivotalDimension_iso P f)
    rw [h, pivotalDimension_tensor]
  rw [adjoint_multiplicity ℂ (inductionAdjunction (C := C) ℂ).2, show e (i,j) = b from rfl,
    mult, dim, div_eq_mul_inv,
    braidedPairLabel_twist r P (fun _ => rfl) sep u hu]

/-- Bantay's formula. With `D = dim(C)` and `d i = dim(i)`,
`D * ν₂(a) = ∑ i, ∑ j, N i j a * (t i / t j)^2 * d i * d j`. -/
theorem modular_secondIndicator (a : L) :
    D * secondIndicator P a.rep = ribbonIndicatorNumerator ℂ r 2 a := by
  let := fusionCategory_center ℂ C
  let : Finite (SimpleClass (Center C)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Center C))
  let u := ribbonCenterOfSpherical ℂ P r.isSpherical
  have hu : CenterTwistInducedBy P u.toBraidingTwist := centerBraidingTwist_induced P
  exact (induction_twistSquare_trace P r.isSpherical u hu a.rep).symm.trans
    (modular_inductionTwistTrace r hm u hu a 2)

/-- For `m = n+1`, the same sum with `(t i / t j)^m` computes `D * νₘ(aᘁ)`.
CatLib takes forward rotation on the dual's invariant tensors. -/
theorem modular_rotationIndicator (a : L) (n : ℕ) :
    D * LinearMap.trace ℂ _ (cyclicRotationLinear ℂ P (a.repᘁ : C) n) =
      ribbonIndicatorNumerator ℂ r (n+1) a := by
  let := fusionCategory_center ℂ C
  let : Finite (SimpleClass (Center C)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Center C))
  let u := ribbonCenterOfSpherical ℂ P r.isSpherical
  have hu : CenterTwistInducedBy P u.toBraidingTwist := centerBraidingTwist_induced P
  exact (induction_twist_trace_rotation P r.isSpherical u hu a.rep n).symm.trans
    (modular_inductionTwistTrace r hm u hu a (n+1))

/-- It is enough to test rotation on one representative of every simple
class. The dual in the trace convention disappears by reindexing. -/
theorem ribbonTwistLevel_dvd_iff_simple_rotation (n : ℕ) :
    ribbonTwistLevel r ∣ n+1 ↔ ∀ a : L,
      LinearMap.trace ℂ _ (cyclicRotationLinear ℂ P a.rep n) = d a := by
  rw [ribbonTwistLevel, ribbonTwistLevelOver_dvd_iff_bantay]
  refine Iff.trans (b := ∀ a : L,
    LinearMap.trace ℂ _ (cyclicRotationLinear ℂ P (fusionDualClass ℂ a).rep n) =
      d (fusionDualClass ℂ a)) ?_ ?_
  · refine forall_congr' fun a => ?_
    rw [← modular_rotationIndicator r hm a n, cyclicRotationTrace_iso ℂ P (fusionDualClassRepIso ℂ a),
      ribbonSimpleDimension, ribbonSimpleDimension_dual_over]
    exact mul_right_inj' (ribbonGlobalDimension_ne_zero_over ℂ r hm)
  · refine ⟨fun h a => ?_, fun h a => h _⟩
    obtain ⟨b, rfl⟩ := (fusionDualClass_involutive ℂ).surjective a
    exact h b

end CatLib.FusionCenter
