/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 02:34:18 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.Regular
public import CatLib.FusionCategory.Center.CyclotomicDiagonals
public import CatLib.FusionCategory.Dimension.SphericalGlobalDNumber
public import CatLib.Modular.VacuumMoment

/-! # The regular indicator is a unit at coprime orders

The center Gauss sum gives `ν_q(C) = D (S T^q S)₀₀` for `D = dim(C)`.
The diagonal word and Galois symmetry identify this with `D / σ(D)`.
Ostrik's d-number property then supplies the integral inverse.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter CongruenceProjection
open scoped Classical
attribute [local instance] FusionCenter.centerRigid
set_option backward.isDefEq.respectTransparency false

/-- Every algebraic integer equal to a conjugate ratio `D / σ(D)` of a
nonzero d-number is a unit in the algebraic integers. -/
theorem IsDNumber.isUnit_of_ratio {D : ℂ} (h : IsDNumber D) (hn : D ≠ 0)
    (σ : ℂ ≃ₐ[ℚ] ℂ) {z : integralClosure ℤ ℂ} (e : (z : ℂ) = D / σ D) : IsUnit z := by
  have hv : IsIntegral ℤ (σ D / D) := by
    have k := ((isDNumber_iff_integral_ratios h.choose).mp h σ.symm).map
      σ.toRingEquiv.toRingHom.toIntAlgHom
    change IsIntegral ℤ (σ (D / σ.symm D)) at k
    simpa only [map_div₀, AlgEquiv.apply_symm_apply] using k
  refine isUnit_iff_exists_inv.mpr ⟨⟨_,hv⟩, Subtype.ext ?_⟩
  change (z : ℂ) * (σ D / D) = 1
  rw [e, div_mul_div_cancel₀ ((map_ne_zero σ).mpr hn), div_self hn]

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  (p : PivotalStructure C) (hs : p.IsSpherical)
  [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
  (r : RibbonStructure (Center C)) (ht : CenterTwistInducedBy p r.toBraidingTwist)
local notation "D" => ∑ i : SimpleClass C, pivotalDimension ℂ p (SimpleClass.rep i) ^ 2
local notation "S" => centerNormalizedS p r
local notation "v" => fusionUnitClass (C := Center C) ℂ
local notation "N" => ribbonTwistLevel r

include hs ht in
/-- The weighted rotation trace is the vacuum moment `D (S T^(n+1) S)₀₀`. -/
theorem regularIndicator_vacuum (n : ℕ) :
    regularIndicator p n = D * ∑ i, S i v * twistScalar ℂ r i ^ (n+1) * S v i := by
  let d (i : SimpleClass (Center C)) := ribbonTrace ℂ r i.rep (𝟙 _)
  have tr (i : SimpleClass C) : inductionTwistTrace r i (n+1) =
      D * LinearMap.trace ℂ _ (cyclicRotationLinear ℂ p (i.repᘁ : C) n) :=
    induction_twist_trace_rotation p hs r ht i.rep n
  have h : ∑ i, d i ^ 2 * twistScalar ℂ r i ^ (n+1) = D * regularIndicator p n := by
    rw [show (∑ i, d i ^ 2 * twistScalar ℂ r i ^ (n+1)) = _ from center_gaussSum_pow p r ht (n+1)]
    simp only [tr, regularIndicator, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have dn := sphericalGlobalDimension_ne_zero p hs
  apply mul_left_cancel₀ dn
  rw [← h, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change d i ^ 2 * _ = D * (D * (r.sMatrix ℂ i v / D * _ * (r.sMatrix ℂ v i / D)))
  rw [sMatrix_swap r i v, ModularDimension.sMatrix_vacuum]
  unfold d
  field_simp

include hs ht in
/-- If `gcd(q,N) = 1`, then `ν_q = D / σ(D)` for a cyclotomic automorphism. -/
theorem regularIndicator_galois_ratio (n : ℕ) (co : (n+1).Coprime N) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, regularIndicator p n = D / σ D := by
  let M := centerCongruenceMatrices p hs r ht
  obtain ⟨γ,_,diag⟩ := centerCyclotomicDiagonals p hs r ht M
  let u := (-(ZMod.unitOfCoprime (n+1) co))⁻¹
  have hu : (↑u⁻¹ : ZMod N) = -((↑(n+1) : ZMod N)) := by simp [u]
  let := FusionCategory.ofExisting ℂ (Center C)
  have a := M.vacuum_moment v (by rw [twistScalar_vacuum, inv_one]) (n+1) u hu
  rw [diag u v v] at a
  have one : r.sMatrix ℂ v v = 1 := by
    rw [ModularDimension.sMatrix_vacuum, ribbonTrace_id_eq_pivotalDimension]
    exact (congrArg _ (pivotalDimension_iso _ (fusionUnitClassRepIso ℂ))).trans (pivotalDimension_unit _)
  refine ⟨(γ u).toRatAlgEquiv, ?_⟩
  simp only [inv_inv] at a
  rw [regularIndicator_vacuum p hs r ht, a]
  change D * γ u (r.sMatrix ℂ v v / D) = D / γ u D
  rw [one, map_div₀, map_one, one_div, div_eq_mul_inv]

/-- Every integral representative of the order-`q` regular indicator is
a unit if `q` is coprime to the Frobenius–Schur exponent. -/
theorem regularIndicator_isUnit (n : ℕ) (co : (n+1).Coprime (frobeniusSchurExponent p hs))
    {z : integralClosure ℤ ℂ} (e : (z : ℂ) = regularIndicator p n) : IsUnit z := by
  obtain ⟨σ,h⟩ := regularIndicator_galois_ratio p hs (ribbonCenterOfSpherical ℂ p hs)
    (centerBraidingTwist_induced p) n co
  exact (sphericalGlobalDimension_isDNumber p hs).isUnit_of_ratio
    (sphericalGlobalDimension_ne_zero p hs) σ (e.trans h)

end CatLib
