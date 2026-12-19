/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 19:50:00 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.RepeatedTransfer
public import CatLib.FusionRing.Grading.PrimePower
public import CatLib.Modular.CategoricalVerlinde
public import CatLib.FusionCategory.Center.SphericalModularity

/-! # Individual divisibility for repeated summands of induction -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory MonoidalCategory FusionCenter FusionCenter.Restriction
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
open InducedUnit CharacterProjector SelfDualSphericalization
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {ρ : SimpleClass C} (h : IsNearIntegralAt ℂ ρ)
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "κ" => fusionMultiplicity ℂ ρ.rep ρ.rep ρ.rep
local notation "n" => (fun i : I => (fusionMultiplicity ℂ (SimpleClass.rep i) ρ.rep ρ.rep : ℤ))
local notation "N" => (∑ i ∈ univ.erase ρ, n i ^ 2 : ℤ)
variable (p : PivotalStructure C)
local notation "x" => pivotalDimension ℂ p ρ.rep

attribute [local instance] FusionCategory.center BraidedFusionCategory.ofExisting
variable [Fintype (SimpleClass (Center C))]

set_option quotPrecheck false
local notation "G" => (∑ i : I, pivotalDimension ℂ p i.rep ^ 2)
include h


theorem repeated_dimension (hs : p.IsSpherical) (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ)
    (b : L) (v : 1 < vacuum b) :
    (κ : ℂ) * pivotalDimension ℂ p b.rep.1 = (coeff b ρ : ℂ) * G := by
  obtain ⟨σ,ne,swap⟩ := h.swap_roots p irr
  have z := h.repeated_fixed p hs irr σ ne swap b v
  obtain ⟨a,e⟩ := h.object_dimension p b.rep.1
  change pivotalDimension ℂ p b.rep.1 = (a : ℂ) + (coeff b ρ : ℂ) * x at e
  have f : G = 2 * (N : ℂ) + κ * x := by
    rw [h.pivotal_global,h.pivotal_quadratic]
    ring
  rw [e,f] at z ⊢
  simp only [map_add,map_mul,map_intCast,map_natCast,map_ofNat] at z
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  linear_combination z

omit h in
theorem quotient_integral (hs : p.IsSpherical) (b : L) :
    IsIntegral ℤ (G / pivotalDimension ℂ p b.rep.1) := by
  let r := ribbonCenterOfSpherical ℂ p hs
  have ht : CenterTwistInducedBy p r.toBraidingTwist := centerBraidingTwist_induced p
  have q := ribbonCodegree_isIntegral r (centerRibbon_isModular p hs) b
  have w : (∑ i : L, ribbonSimpleDimension r i ^ 2) = G ^ 2 := by
    simpa only [ribbonTrace_id_eq_ribbonSimpleDimension] using center_ribbon_globalDimension_square p r ht
      (fun i => congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (hs i.rep).symm)
  rw [w,← ribbonTrace_id_eq_ribbonSimpleDimension,centerDimension_eq_pivotalDimension p r ht,
    ← div_pow] at q
  exact IsIntegral.of_pow (by decide : 0 < 2) q

/-- A repeated summand has nonzero exceptional multiplicity dividing κ.
The ratio is its formal codegree. -/
theorem repeated_dvd (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ)
    (b : L) (v : 1 < vacuum b) : coeff b ρ ∣ κ := by
  obtain ⟨p,hs⟩ := h.spherical_and_pseudoUnitary_conjugate.1
  have nz := (h.repeated_contains irr b v).ne'
  have eq := h.repeated_dimension p hs irr b v
  have nd : pivotalDimension ℂ p b.rep.1 ≠ 0 := by
    intro z
    rw [z,mul_zero] at eq
    exact (mul_ne_zero (Nat.cast_ne_zero.mpr nz) (sphericalGlobalDimension_ne_zero p hs)) eq.symm
  apply dvd_of_integral_natCast_div (K := ℂ) nz
  rw [(div_eq_div_iff (Nat.cast_ne_zero.mpr nz) nd).mpr (eq.trans (mul_comm _ _))]
  exact quotient_integral p hs b

end CatLib.IsNearIntegralAt
