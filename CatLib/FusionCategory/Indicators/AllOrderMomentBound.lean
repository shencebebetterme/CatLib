/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:44:45 +08:00
-/
module

public import CatLib.FusionCategory.Center.GaussSums
public import CatLib.FusionCategory.Center.TwistMeasure
public import CatLib.FusionCategory.Indicators.RotationTraceBound
public import CatLib.NumberTheory.PositiveTwistMoments

/-! # All-order bounds and Toeplitz positivity for the spherical twist measure -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory CategoryTheory.MonoidalCategory CatLib
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical) (σ : ℂ ≃ₐ[ℚ] ℂ)

/-- In every positive order, the absolute value of a Galois-conjugated twist
moment is bounded by the dimension-weighted sizes of the invariant spaces
in the corresponding tensor powers. -/
theorem center_twist_moment_norm_bound (n : ℕ) :
    let r := ribbonCenterOfSpherical ℂ p hs
    let D := ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2
    ‖σ D‖ * ‖σ (∑ b, centerWeight p b * twistScalar ℂ r b^(n+1))‖ ≤
      ∑ i : SimpleClass C, ‖σ (pivotalDimension ℂ p i.rep)‖ *
        (Module.finrank ℂ (𝟙_ C ⟶ tensorPowerObject (i.repᘁ : C) (n+1)) : ℝ) := by
  intro r D
  let R (i : SimpleClass C) := cyclicRotationLinear ℂ p (i.repᘁ : C) n
  let d (i : SimpleClass C) := pivotalDimension ℂ p i.rep
  have weight : D*(∑ b, centerWeight p b * twistScalar ℂ r b^(n+1)) =
      ∑ i, d i * LinearMap.trace ℂ _ (R i) := by
    have raw := center_gaussSum_pow p r (centerBraidingTwist_induced p) (n+1)
    have tr (i : SimpleClass C) : inductionTwistTrace r i (n+1) = D * LinearMap.trace ℂ _ (R i) :=
      induction_twist_trace_rotation p hs r (centerBraidingTwist_induced p) i.rep n
    simp_rw [centerDimension_eq_pivotalDimension p r (centerBraidingTwist_induced p),tr] at raw
    have scale : (∑ b : SimpleClass (Center C),pivotalDimension ℂ p b.rep.1^2*twistScalar ℂ r b^(n+1)) =
        D*(∑ i, d i * LinearMap.trace ℂ _ (R i)) := by
      rw [raw,Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by dsimp only [d]; ring
    unfold centerWeight
    simp_rw [div_pow,div_mul_eq_mul_div]
    rw [←Finset.sum_div,scale]
    change D*(D*_ / D^2)=_
    field_simp [show D≠0 from sphericalGlobalDimension_ne_zero p hs]
  rw [←norm_mul,←map_mul,weight,map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (finiteOrderTrace_norm_le_finrank (R i) (Nat.succ_pos n)
    (cyclicRotationLinear_pow ℂ p (Iso.ext (pivotal_unit_component p)) _ n) σ) (norm_nonneg _)

/-- Every Laurent-polynomial test on every Galois conjugate of the actual
spherical twist measure bounds any subset of central simples with a
prescribed twist. -/
theorem center_fourier_atom_bound {J : Type*} [Fintype J] (c : J → ℂ) (k : J → ℤ)
    (s : Finset (SimpleClass (Center C))) (v : ℂ)
    (atom : ∀ b ∈ s, σ (twistScalar ℂ (ribbonCenterOfSpherical ℂ p hs) b) = v) :
    let w (b : SimpleClass (Center C)) := (σ (centerWeight p b)).re
    let z (b : SimpleClass (Center C)) := σ (twistScalar ℂ (ribbonCenterOfSpherical ℂ p hs) b)
    (∑ b ∈ s, w b) * ‖∑ a, c a * v ^ k a‖^2 ≤
      (∑ a, ∑ b, c a * conj (c b) * TwistMoments.fourierMoment w z (k a - k b)).re := by
  intro w z
  apply TwistMoments.fourier_atom_bound w z (fun b => ((centerMeasure_properties p hs).2.1 σ b).1) _ c k s v atom
  intro b
  let r := ribbonCenterOfSpherical ℂ p hs
  obtain ⟨n,hn,eq⟩ := isOfFinOrder_iff_pow_eq_one.mp
    (twistScalar_isOfFinOrder ℂ r b (Vafa.simpleTwist_isOfFinOrder ℂ r b))
  exact Complex.norm_eq_one_of_pow_eq_one (show z b ^ n=1 by
    change (σ (twistScalar ℂ r b))^n=1; rw [←map_pow,eq,map_one]) hn.ne'

end CatLib.FusionCenter
