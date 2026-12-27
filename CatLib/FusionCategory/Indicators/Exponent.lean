/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:27:12 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.HigherIndicator
public import CatLib.FusionCategory.Indicators.Regular
public import CatLib.FusionCategory.Indicators.RotationTransport
public import CatLib.Modular.HigherGaussSum
public import CatLib.Modular.HopfSeparation

/-! # Detecting the Frobenius–Schur exponent by rotations

Ng–Schauenburg, *Frobenius–Schur indicators and exponents of spherical
categories*, Theorems 5.5 and 7.7. The order of the canonical central twist
is exactly the least positive degree at which the rotation traces on every
object are the dimensions. The trace of the regular character suffices.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] FusionCenter.centerRigid
set_option backward.isDefEq.respectTransparency false

section Induction

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] (p : PivotalStructure C) (hs : p.IsSpherical)

include hs in
/-- The underlying induction end `I(V) = ⨁ i, i ⊗ V ⊗ iᘁ` satisfies
`dim(I(V)) = dim(C) * dim(V)` for a spherical pivot. -/
theorem pivotalDimension_inductionEnd (V : C) :
    pivotalDimension k p (inductionEnd V) =
      (∑ i : SimpleClass C, pivotalDimension k p i.rep ^ 2) * pivotalDimension k p V := by
  rw [inductionEnd, pivotalDimension_biproduct, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have dual : pivotalDimension k p (i.repᘁ : C) = pivotalDimension k p i.rep :=
    congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm (hs i.rep).symm
  rw [pivotalDimension_tensor, pivotalDimension_tensor, dual]
  ring

end Induction

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "D" => ∑ i : SimpleClass C, pivotalDimension ℂ p (SimpleClass.rep i) ^ 2
local notation "ν" => fun (V : C) (n : ℕ) => LinearMap.trace ℂ _ (cyclicRotationLinear ℂ p V n)

section Center
variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
local notation "r" => ribbonCenterOfSpherical ℂ p hs
local notation "N" => frobeniusSchurExponent p hs

/-- The central Gauss sum is a regular indicator, `τₙ(Z(C)) = dim(C) * νₙ(C)`,
where `νₙ(C)` weights rotation traces by simple spherical dimensions. -/
theorem higherGaussSum_center (n : ℕ) :
    higherGaussSum r (n+1) = D * regularIndicator p n := by
  unfold higherGaussSum regularIndicator
  simp_rw [← ribbonTrace_id_eq_ribbonSimpleDimension]
  rw [center_gaussSum_pow p r (centerBraidingTwist_induced p), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have tr : inductionTwistTrace r i (n+1) = D * (ν) (i.repᘁ : C) n :=
    induction_twist_trace_rotation p hs r (centerBraidingTwist_induced p) i.rep n
  rw [tr, mul_left_comm]

/-- A single trace test detects the exponent,
`νₙ(C) = dim(C) ↔ FSexp(C) ∣ n`, without pseudo-unitarity. -/
theorem regularIndicator_eq_dimension_iff (n : ℕ) :
    regularIndicator p n = D ↔ N ∣ n+1 := by
  have square := center_ribbon_globalDimension_square p r (centerBraidingTwist_induced p)
    (fun i => congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (hs i.rep).symm)
  simp_rw [ribbonTrace_id_eq_ribbonSimpleDimension] at square
  rw [frobeniusSchurExponent, ← higherGaussSum_eq_dimension_iff, higherGaussSum_center, square,
    sq, mul_right_inj' (sphericalGlobalDimension_ne_zero p hs)]

/-- Ng–Schauenburg, Theorem 5.5. In every positive degree,
`FSexp(C) ∣ n ↔ ∀ V, νₙ(V) = dim(V)` for actual objects of `C`. -/
theorem frobeniusSchurExponent_dvd_iff (n : ℕ) :
    N ∣ n+1 ↔ ∀ V : C, (ν) V n = pivotalDimension ℂ p V := by
  constructor
  · intro dvd V
    have period := (ribbonTwistLevel_dvd_iff r (n+1)).mp dvd
    let W := (Vᘁ : C)
    let Z := centralInductionObj ℂ W
    have periodic : ribbonTrace ℂ r Z ((End.of ((r).θ.hom.app Z) ^ (n+1)).asHom) =
        ribbonTrace ℂ r Z (𝟙 Z) := by
      rw [ribbonTrace_twist_pow]
      simpa [period] using (ribbonTrace_twist_pow ℂ r Z 0).symm
    rw [induction_twist_trace_rotation p hs r (centerBraidingTwist_induced p) W n,
      centerDimension_eq_pivotalDimension p r (centerBraidingTwist_induced p)] at periodic
    have dual : pivotalDimension ℂ p V = pivotalDimension ℂ p W :=
      congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (hs V)
    change LinearMap.trace ℂ _ (cyclicRotationLinear ℂ p V n) = _
    let e : V ≅ (Wᘁ : C) := p.iso.app V
    rw [cyclicRotationTrace_iso ℂ p e, dual]
    apply mul_left_cancel₀ (sphericalGlobalDimension_ne_zero p hs)
    exact periodic.trans (pivotalDimension_inductionEnd ℂ p hs W)
  · intro all
    apply (regularIndicator_eq_dimension_iff p hs n).mp
    unfold regularIndicator
    apply Finset.sum_congr rfl
    intro i _
    have dual : pivotalDimension ℂ p (i.repᘁ : C) = pivotalDimension ℂ p i.rep :=
      congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (hs i.rep).symm
    exact (congrArg (_ * ·) ((all _).trans dual)).trans (sq _).symm

/-- For a modular category the Frobenius–Schur exponent is the order of
the diagonal matrix of its twists, in the given simple basis. -/
theorem frobeniusSchurExponent_eq_orderOf_twists [BraidedCategory C] (s : RibbonStructure C)
    (hm : s.IsModular ℂ) :
    frobeniusSchurExponent s.toBraidingTwist.toPivotal s.isSpherical =
      orderOf (Matrix.diagonal (twistScalar ℂ s)) := by
  rw [orderOf_twistMatrix_over]
  exact braidedPairTwistLevel s s.toBraidingTwist.toPivotal (fun _ => rfl)
    (hopfLinkCharacter_injective_of_isModular s hm) _ (centerBraidingTwist_induced _) s.isSpherical

end Center

/-- Ng–Schauenburg, Theorem 7.7. In a modular category, the least simultaneous
degree with `νₙ(V) = dim(V)` is the order of its own ribbon twist. -/
theorem ribbonTwistLevel_dvd_iff_rotation [BraidedCategory C] (s : RibbonStructure C)
    (hm : s.IsModular ℂ) (n : ℕ) :
    ribbonTwistLevel s ∣ n+1 ↔ ∀ V : C,
      LinearMap.trace ℂ _ (cyclicRotationLinear ℂ s.toBraidingTwist.toPivotal V n) =
        pivotalDimension ℂ s.toBraidingTwist.toPivotal V := by
  let := fusionCategory_center ℂ C
  let : Finite (SimpleClass (Center C)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Center C))
  let q := s.toBraidingTwist.toPivotal
  rw [ribbonTwistLevel, ← orderOf_twistMatrix_over,
    ← frobeniusSchurExponent_eq_orderOf_twists s hm]
  exact frobeniusSchurExponent_dvd_iff q s.isSpherical n

end CatLib
