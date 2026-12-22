/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 02:17:58 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.CutBound
public import CatLib.FusionCategory.NearIntegral.CutCrossing
public import CatLib.FusionCategory.NearIntegral.RepeatedDivisibility

/-! # The ordinary part of a repeated constituent in the exceptional block -/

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

omit [Fintype (SimpleClass (Center C))] in
theorem vacuum_retract (b : L) (v : 0 < vacuum b) : ∃ (s : b.rep ⟶ U) (r : U ⟶ b.rep), s ≫ r = 𝟙 b.rep := by
  rw [← vacuum_induction] at v
  let j : Fin (Module.finrank ℂ (b.rep ⟶ U)) := ⟨0,v⟩
  obtain ⟨f,g,pair⟩ := orthogonal_summands b U
  exact ⟨f j,g j,(pair j j).trans (ite_eq_left rfl)⟩

include h

theorem repeated_zero (hs : p.IsSpherical) (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ)
    (b : L) (v : 1 < vacuum b) (t : b.rep ⟶ U) :
    t ≫ transferEnd ℂ p ρ.rep = 0 := by
  by_cases z : t = 0
  · rw [z,zero_comp]
  obtain ⟨σ,ne,swap⟩ := h.swap_roots p irr
  rw [← transferRepresentation_of]
  exact (h.repeated_action p hs irr σ ne swap b v t z).1

omit [Fintype (SimpleClass (Center C))] in
theorem block_count (i : I) (hi : i ≠ ρ) :
    Module.finrank ℂ (i.rep ⟶ (ρ.rep ⊗ 𝟙_ C) ⊗ (ρ.repᘁ : C)) =
      fusionMultiplicity ℂ i.rep ρ.rep ρ.rep := by
  have sd : fusionDualClass ℂ ρ = ρ := h.basedRing.selfDual
  let e : (ρ.repᘁ : C) ≅ ρ.rep :=
    (@SimpleClass.repOfIso _ _ _ (ρ.repᘁ) (simple_rightDual ℂ ρ.rep)).symm ≪≫
      eqToIso (congrArg SimpleClass.rep sd)
  rw [(Linear.homCongr ℂ (Iso.refl i.rep) (tensorIso (ρ_ ρ.rep) e)).finrank_eq]
  exact_mod_cast (h.square_multiplicity hi).trans (h.fusion_natural hi)

omit [Fintype (SimpleClass (Center C))] in
theorem annihilated_piece (hs : p.IsSpherical)
    (b : L) (v : 0 < vacuum b)
    (z : ∀ t : b.rep ⟶ U, t ≫ transferEnd ℂ p ρ.rep = 0)
    (dim : (κ : ℂ) * pivotalDimension ℂ p b.rep.1 = (coeff b ρ : ℂ) * G) :
    ∃ Y : C, (∀ i : I, i ≠ ρ → Nonempty (Y ⊗ i.rep ≅ i.rep ⊗ Y)) ∧
      (∀ i : I, i ≠ ρ → vacuum b * Module.finrank ℂ (i.rep ⟶ Y) ≤ fusionMultiplicity ℂ i.rep ρ.rep ρ.rep) ∧
      (κ : ℂ) * pivotalDimension ℂ p Y = (coeff b ρ : ℂ) * x ^ 2 := by
  obtain ⟨s,r,sr⟩ := vacuum_retract b v
  have e := h.cut_comm p hs (r ≫ s) (by rw [Category.assoc,z,comp_zero])
  obtain ⟨Y,u,w,uw,wu⟩ := IsIdempotentComplete.idempotents_split _ _ (piece_idem s r sr e)
  refine ⟨Y,fun i hi => ⟨h.pieceCrossing s r u w uw wu hi⟩,?_,?_⟩
  · intro i hi
    rw [← vacuum_induction,← h.block_count i hi]
    exact h.piece_bound p hs b s r sr z u w uw wu i.rep
  · have d : pivotalScalarTrace ℂ p b.rep.1 (piece ρ s r) = pivotalDimension ℂ p Y := by
      rw [← wu,pivotalScalarTrace_cyclic,uw]
      change quantumDimension ℂ (𝟙 _ ≫ p.iso.hom.app Y) = _
      rw [Category.id_comp]
      rfl
    have t := piece_trace (ρ:=ρ) p hs s r sr
    rw [d] at t
    apply mul_right_cancel₀ (sphericalGlobalDimension_ne_zero p hs)
    linear_combination (κ : ℂ) * t + x ^ 2 * dim

theorem repeated_piece (hs : p.IsSpherical) (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ)
    (b : L) (v : 1 < vacuum b) :
    ∃ Y : C, (∀ i : I, i ≠ ρ → Nonempty (Y ⊗ i.rep ≅ i.rep ⊗ Y)) ∧
      (∀ i : I, i ≠ ρ → vacuum b * Module.finrank ℂ (i.rep ⟶ Y) ≤ fusionMultiplicity ℂ i.rep ρ.rep ρ.rep) ∧
      (κ : ℂ) * pivotalDimension ℂ p Y = (coeff b ρ : ℂ) * x ^ 2 := by
  exact h.annihilated_piece p hs b (by omega) (h.repeated_zero p hs irr b v)
    (h.repeated_dimension p hs irr b v)

def ordinaryMass (ρ : SimpleClass C) (Y : C) : ℤ :=
  ∑ i ∈ univ.erase ρ, (Module.finrank ℂ (i.rep ⟶ Y) : ℤ) *
    (fusionMultiplicity ℂ i.rep ρ.rep ρ.rep : ℤ)

omit [Fintype (SimpleClass (Center C))] in
theorem dimension_mass (Y : C) :
    pivotalDimension ℂ p Y =
      (ordinaryMass ρ Y : ℂ) + (Module.finrank ℂ (ρ.rep ⟶ Y) : ℂ) * x := by
  rw [pivotalDimension_sum_simples,← sum_erase_add _ _ (mem_univ ρ),ordinaryMass,Int.cast_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  have ne := (mem_erase.mp hi).1
  simp only [h.pivotal_dimension p ne,h.fusion_natural ne,Complex.ofReal_natCast,Int.cast_mul,
    Int.cast_natCast,Int.cast_natCast]

omit [Fintype (SimpleClass (Center C))] in
theorem annihilated_profile (hs : p.IsSpherical) (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ)
    (b : L) (v : 0 < vacuum b)
    (z : ∀ t : b.rep ⟶ U, t ≫ transferEnd ℂ p ρ.rep = 0)
    (dim : (κ : ℂ) * pivotalDimension ℂ p b.rep.1 = (coeff b ρ : ℂ) * G)
    (pos : (0 : ℤ) < coeff b ρ) (dv : coeff b ρ ∣ κ) :
    ∃ Y : C, (∀ i : I, i ≠ ρ → Nonempty (Y ⊗ i.rep ≅ i.rep ⊗ Y)) ∧
      (∀ i : I, i ≠ ρ → vacuum b * Module.finrank ℂ (i.rep ⟶ Y) ≤ fusionMultiplicity ℂ i.rep ρ.rep ρ.rep) ∧
      (κ : ℤ) * ordinaryMass ρ Y = coeff b ρ * N ∧ ordinaryMass ρ Y ∣ N ∧
      0 < ordinaryMass ρ Y ∧ Module.finrank ℂ (ρ.rep ⟶ Y) = coeff b ρ := by
  obtain ⟨Y,c,m,d⟩ := h.annihilated_piece p hs b v z dim
  obtain ⟨σ,ne,_⟩ := h.swap_roots p irr
  have k : 0 < κ := by
    by_contra! hn
    apply irr
    refine ⟨2*N,?_⟩
    rw [h.global_real,h.fp_square,Nat.eq_zero_of_le_zero hn,Nat.cast_zero,zero_mul,
      add_zero,Int.cast_mul,Int.cast_ofNat,two_mul]
  rw [h.dimension_mass p Y,h.pivotal_quadratic p] at d
  have t := congrArg σ d
  simp only [map_mul,map_add,map_natCast,map_intCast] at t
  have f : (Module.finrank ℂ (ρ.rep ⟶ Y) : ℂ) = coeff b ρ := by
    apply mul_left_cancel₀ (mul_ne_zero (Nat.cast_ne_zero (R:=ℂ) |>.mpr k.ne') (sub_ne_zero.mpr ne))
    linear_combination t - d
  rw [f] at d
  have eq : (κ : ℤ) * ordinaryMass ρ Y = coeff b ρ * N := by
    have e : (κ : ℂ) * ordinaryMass ρ Y = (coeff b ρ : ℂ) * N := by linear_combination d
    exact_mod_cast e
  refine ⟨Y,c,m,eq,?_,?_,by exact_mod_cast f⟩
  · obtain ⟨l,hl⟩ := dv
    refine ⟨l,?_⟩
    apply mul_left_cancel₀ pos.ne'
    rw [← eq,hl,Nat.cast_mul]
    ring
  · have z := mul_pos pos h.mass_positive
    rw [← eq] at z
    exact pos_of_mul_pos_right z (Int.natCast_nonneg _)

theorem repeated_profile (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ)
    (b : L) (v : 1 < vacuum b) :
    ∃ Y : C, (∀ i : I, i ≠ ρ → Nonempty (Y ⊗ i.rep ≅ i.rep ⊗ Y)) ∧
      (∀ i : I, i ≠ ρ → vacuum b * Module.finrank ℂ (i.rep ⟶ Y) ≤ fusionMultiplicity ℂ i.rep ρ.rep ρ.rep) ∧
      (κ : ℤ) * ordinaryMass ρ Y = coeff b ρ * N ∧ ordinaryMass ρ Y ∣ N ∧
      0 < ordinaryMass ρ Y ∧ Module.finrank ℂ (ρ.rep ⟶ Y) = coeff b ρ := by
  obtain ⟨p,hs⟩ := h.spherical_and_pseudoUnitary_conjugate.1
  exact h.annihilated_profile p hs irr b (by omega) (h.repeated_zero p hs irr b v)
    (h.repeated_dimension p hs irr b v) (by exact_mod_cast h.repeated_contains irr b v)
    (h.repeated_dvd irr b v)

end CatLib.IsNearIntegralAt
