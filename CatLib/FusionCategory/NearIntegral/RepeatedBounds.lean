/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 19:51:11 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.RepeatedDivisibility

/-! # Size restrictions on repetition in the induced unit -/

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
local notation "S" => inducedUnitSupport (C := C)
local notation "z" => fusionUnitClass (C := Center C) ℂ
include h


omit [Fintype (SimpleClass (Center C))] in
theorem mass_rank : (Nat.card (I) : ℤ) ≤ N + 1 := by
  have q : (∑ _i ∈ univ.erase ρ, (1 : ℤ)) ≤ N := by
    apply sum_le_sum
    intro i hi
    have t := fusionFPDim_rep_pos ℂ i
    rw [h.fusion_natural (mem_erase.mp hi).1] at t
    have w : 0 < n i := by dsimp only; exact_mod_cast t
    nlinarith
  rw [sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem (mem_univ _),card_univ] at q
  rw [Nat.card_eq_fintype_card]
  have pos := Fintype.card_pos_iff.mpr (show Nonempty (I) from ⟨ρ⟩)
  omega

theorem special_pair (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ) :
    vacuum (z) = 1 ∧ coeff (z) ρ = 0 ∧
      ∃ a : L, vacuum a = 1 ∧ coeff a ρ ≠ 0 ∧ N * (coeff a ρ : ℤ) = κ := by
  have hu : (u) ≠ ρ := by
    obtain ⟨P,mem⟩ := h
    exact (mem _).mp P.unit
  refine ⟨vacuum_unit,?_,?_⟩
  · let i : (z).rep.1 ≅ (u).rep :=
      (Center.forget C).mapIso (fusionUnitClassRepIso ℂ) ≪≫ (fusionUnitClassRepIso ℂ).symm
    exact (Linear.homCongr ℂ (Iso.refl ρ.rep) i).finrank_eq.trans
      (by simp [simpleClass_hom_finrank,Ne.symm hu])
  obtain ⟨p,hs⟩ := h.spherical_and_pseudoUnitary_conjugate.1
  obtain ⟨σ,ne,swap⟩ := h.swap_roots p irr
  obtain ⟨a,d,tr,_⟩ := exists_galois_dualCodegree_column_dimension p hs σ.toRingEquiv
  have va : vacuum a.val ≠ 0 := by
    rw [← vacuum_induction]
    exact (mem_filter.mp a.property).2
  exact ⟨a.val,multiplicity_of_transfer p hs a.val _ tr,
    (h.galois_restriction_mass p hs irr σ ne swap a.val va d).2⟩

omit h in
theorem support_norm : ∑ b ∈ S, vacuum b * vacuum b = Nat.card (I) := by
  rw [← vacuum_norm]
  apply sum_subset (subset_univ _)
  intro i hi hn
  have t : vacuum i = 0 := by
    by_contra nv
    rw [← vacuum_induction] at nv
    exact hn (mem_filter.mpr ⟨hi,nv⟩)
  rw [t,zero_mul]


/-- A repeated summand forces a further constituent outside the unit,
the Galois constituent and itself. -/
theorem repetition_bound (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ)
    (b : L) (v : 1 < vacuum b) :
    vacuum b * vacuum b + 3 ≤ Nat.card (I) ∧
    ∃ a c : L, vacuum a = 1 ∧ coeff a ρ ≠ 0 ∧ N * (coeff a ρ : ℤ) = κ ∧
      c ≠ a ∧ c ≠ b ∧ 0 < vacuum c ∧ 0 < coeff c ρ := by
  obtain ⟨uz,rz,a,ua,ra,w⟩ := h.special_pair irr
  have vz : (z) ∈ S := mem_filter.mpr ⟨mem_univ _,by rw [vacuum_induction,uz]; decide⟩
  have va : a ∈ (S).erase (z) := mem_erase.mpr ⟨by rintro rfl; contradiction,
    mem_filter.mpr ⟨mem_univ _,by rw [vacuum_induction,ua]; decide⟩⟩
  have vb : b ∈ ((S).erase (z)).erase a := mem_erase.mpr ⟨by rintro rfl; omega,
    mem_erase.mpr ⟨by rintro rfl; omega,mem_filter.mpr ⟨mem_univ _,by rw [vacuum_induction]; omega⟩⟩⟩
  let R := (((S).erase (z)).erase a).erase b
  have q := support_norm (C := C)
  have e := h.weighted_count
  rw [← sum_erase_add _ _ vz,← sum_erase_add _ _ va,← sum_erase_add _ _ vb,
    uz,ua,one_mul] at q
  rw [← sum_erase_add _ _ vz,← sum_erase_add _ _ va,← sum_erase_add _ _ vb,
    rz,ua,mul_zero,add_zero,one_mul] at e
  have pos : 0 < ∑ c ∈ R, vacuum c * coeff c ρ := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,zero_add] at e
    have dv : coeff b ρ ∣ coeff a ρ :=
      (Nat.dvd_add_right (dvd_mul_left _ (vacuum b))).mp (e.symm ▸ h.repeated_dvd irr b v)
    have le := Nat.le_of_dvd (Nat.pos_of_ne_zero ra) dv
    have small : κ ≤ (vacuum b + 1) * coeff a ρ := by
      rw [← e,add_mul,one_mul]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _
    have l : N ≤ (vacuum b : ℤ) + 1 := by
      apply le_of_mul_le_mul_right _ (show (0 : ℤ) < coeff a ρ by omega)
      rw [w]
      exact_mod_cast small
    have m := h.mass_rank
    have t : vacuum b * vacuum b + 2 ≤ Nat.card (I) := by omega
    have : vacuum b < vacuum b * vacuum b := by nlinarith
    omega
  obtain ⟨c,hc,wt⟩ := (sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp pos
  have vc : 0 < vacuum c := Nat.pos_of_ne_zero (left_ne_zero_of_mul wt.ne')
  have rc : 0 < coeff c ρ := Nat.pos_of_ne_zero (right_ne_zero_of_mul wt.ne')
  have t : 0 < ∑ c ∈ R, vacuum c * vacuum c := sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨c,hc,Nat.mul_pos vc vc⟩
  change (∑ c ∈ R, vacuum c * vacuum c) + vacuum b * vacuum b + 1 + 1 = Nat.card (I) at q
  exact ⟨by omega,a,c,ua,ra,w,(mem_erase.mp (mem_erase.mp hc).2).1,(mem_erase.mp hc).1,vc,rc⟩

theorem commutative_of_rank_le_six (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ)
    (small : Nat.card (I) ≤ 6) : IsMulCommutative (GrothendieckRing C) := by
  obtain ⟨p,_⟩ := h.spherical_and_pseudoUnitary_conjugate.1
  apply (commutative_iff_multiplicity_free p).mpr
  intro b
  rw [vacuum_induction]
  by_contra! big
  have q := (h.repetition_bound irr b big).1
  nlinarith

end CatLib.IsNearIntegralAt
