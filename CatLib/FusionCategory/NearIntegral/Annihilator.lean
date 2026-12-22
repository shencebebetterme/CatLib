/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 04:30:58 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.RepeatedProfile

/-! # The ordinary dimension and codegree at every constituent killing the exceptional class -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory Limits MonoidalCategory FusionCenter FusionCenter.Restriction
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option synthInstance.maxHeartbeats 125000
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
open InducedUnit CharacterProjector SelfDualSphericalization
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {ρ : SimpleClass C} (h : IsNearIntegralAt ℂ ρ)
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "κ" => fusionMultiplicity ℂ ρ.rep ρ.rep ρ.rep
local notation "n" => (fun i : I => (fusionMultiplicity ℂ (SimpleClass.rep i) ρ.rep ρ.rep : ℤ))
local notation "N" => (∑ i ∈ univ.erase ρ, n i ^ 2 : ℤ)
variable (p : PivotalStructure C)
local notation "x" => pivotalDimension ℂ p ρ.rep

attribute [local instance] FusionCategory.center BraidedFusionCategory.ofExisting
variable [Fintype (SimpleClass (Center C))]

set_option quotPrecheck false
local notation "G" => (∑ i : I, pivotalDimension ℂ p i.rep ^ 2)

local notation "U" => centralInductionObj ℂ (𝟙_ C)


include h

theorem annihilated_dimension (hs : p.IsSpherical) (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ)
    (b : L) (v : 0 < vacuum b) (z : ∀ t : b.rep ⟶ U, t ≫ transferEnd ℂ p ρ.rep = 0) :
    (κ : ℂ) * pivotalDimension ℂ p b.rep.1 = (coeff b ρ : ℂ) * G := by
  obtain ⟨σ,ne,swap⟩ := h.swap_roots p irr
  obtain ⟨s,ns⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank ℂ (b.rep ⟶ U) by rw [vacuum_induction]; exact v)
  obtain ⟨a,d,tr,_⟩ := exists_galois_dualCodegree_column_dimension p hs σ.toRingEquiv
  have va : vacuum a.val ≠ 0 := by
    rw [← vacuum_induction]
    exact (mem_filter.mp a.property).2
  obtain ⟨f,_⟩ := h.galois_restriction p hs irr σ ne swap a.val va d
  obtain ⟨y,e,q⟩ := transfer_conjugate p σ.toRingEquiv a.val.rep b.rep tr s ns
  rw [f,map_add,map_one,map_zsmul,LinearMap.add_apply,Module.End.one_apply,
    LinearMap.smul_apply,transferRepresentation_of,z,smul_zero,add_zero] at e
  have one := smul_left_injective ℂ ns (e.symm.trans (one_smul ℂ s).symm)
  rw [d] at q
  change y * _ = σ (pivotalDimension ℂ p b.rep.1) * (G / σ G) at q
  rw [one,one_mul,← mul_div_assoc] at q
  have t := (eq_div_iff ((_root_.map_ne_zero σ).mpr (sphericalGlobalDimension_ne_zero p hs))).mp q
  obtain ⟨r,w⟩ := h.object_dimension p b.rep.1
  change pivotalDimension ℂ p b.rep.1 = (r : ℂ) + (coeff b ρ : ℂ) * x at w
  have aG : G = 2 * (N : ℂ) + κ * x := by
    rw [h.pivotal_global,h.pivotal_quadratic]
    ring
  rw [w,aG] at t ⊢
  simp only [map_add,map_mul,map_intCast,map_natCast,map_ofNat] at t
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  linear_combination t

/-- A simple constituent whose transfer representation kills ρ has dimension
t times the global dimension divided by N. Its mass t is a positive integer
dividing N. This holds for multiplicity one as well. -/
theorem annihilated_mass (hs : p.IsSpherical) (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ)
    (b : L) (v : 0 < vacuum b) (z : ∀ t : b.rep ⟶ U, t ≫ transferEnd ℂ p ρ.rep = 0) :
    ∃ t : ℤ, 0 < t ∧ t ∣ N ∧ (N : ℂ) * pivotalDimension ℂ p b.rep.1 = (t : ℂ) * G ∧
      ∃ Y : C, ordinaryMass ρ Y = t ∧
        (∀ i : I, i ≠ ρ → Nonempty (Y ⊗ i.rep ≅ i.rep ⊗ Y)) ∧
        (∀ i : I, i ≠ ρ → vacuum b * Module.finrank ℂ (i.rep ⟶ Y) ≤
          fusionMultiplicity ℂ i.rep ρ.rep ρ.rep) := by
  have dim := h.annihilated_dimension p hs irr b v z
  have k : 0 < κ := by
    by_contra! hn
    apply irr
    refine ⟨2*N,?_⟩
    rw [h.global_real,h.fp_square,Nat.eq_zero_of_le_zero hn,Nat.cast_zero,zero_mul,
      add_zero,Int.cast_mul,Int.cast_ofNat,two_mul]
  let r := ribbonCenterOfSpherical ℂ p hs
  have ht : CenterTwistInducedBy p r.toBraidingTwist := centerBraidingTwist_induced p
  have nd := ribbonSimpleDimension_ne_zero r b
  rw [← ribbonTrace_id_eq_ribbonSimpleDimension,centerDimension_eq_pivotalDimension p r ht] at nd
  have nz : coeff b ρ ≠ 0 := by
    intro u
    rw [u,Nat.cast_zero,zero_mul] at dim
    exact (mul_ne_zero (Nat.cast_ne_zero.mpr k.ne') nd) dim
  have dv : coeff b ρ ∣ κ := by
    apply dvd_of_integral_natCast_div (K := ℂ) nz
    rw [(div_eq_div_iff (Nat.cast_ne_zero.mpr nz) nd).mpr (dim.trans (mul_comm _ _))]
    exact quotient_integral p hs b
  obtain ⟨Y,c,w,m,t,pos,_⟩ := h.annihilated_profile p hs irr b v z dim (by omega) dv
  refine ⟨_,pos,t,?_,Y,rfl,c,w⟩
  have e : (κ : ℂ) * ordinaryMass ρ Y = coeff b ρ * (N : ℂ) := by exact_mod_cast m
  apply mul_left_cancel₀ (show (κ : ℂ) ≠ 0 by exact_mod_cast k.ne')
  linear_combination (N : ℂ) * dim - G * e

end CatLib.IsNearIntegralAt
