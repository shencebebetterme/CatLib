/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 09:22:38 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.RepeatedRatio

/-! # Repetition with four distinct summands in the induced unit -/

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

open ModularDimension in
theorem support_dimension (hs : p.IsSpherical) :
    ∑ b ∈ S, (vacuum b : ℂ) * pivotalDimension ℂ p b.rep.1 = G := by
  have q : averageUnit (C := C) = ∑ j : L, (vacuum j : ℤ) • of j.rep.1 := by
    rw [averageUnit,← forgetRingHom_of,of_eq_sum_simples ℂ]
    simp only [map_sum,map_zsmul,forgetRingHom_of,vacuum_induction]
  have e := congrArg (pivotalCharacter p) q
  rw [averageUnit_eq_sum,map_sum,map_sum] at e
  have dual (i : I) : pivotalDimension ℂ p (i.repᘁ : C) = pivotalDimension ℂ p i.rep :=
    congrArg (TensorCategory.unitEndEquiv (k:=ℂ) (C:=C)).symm (hs i.rep).symm
  simp only [map_mul,pivotalCharacter_of,dual,← sq,zsmul_eq_mul,Int.cast_natCast,map_natCast] at e
  rw [e]
  apply sum_subset (subset_univ _)
  intro i hi hn
  have t : vacuum i = 0 := by
    by_contra nv
    rw [← vacuum_induction] at nv
    exact hn (mem_filter.mpr ⟨hi,nv⟩)
  rw [t,Nat.cast_zero,zero_mul]

private theorem ratios {k m b c : ℕ} (hm : 0 < m) (hb : b ∣ k) (hc : c ∣ k)
    (e : c + 2 * b + m = k) : k ≤ 12 * m := by
  obtain ⟨g,eg⟩ := hb
  obtain ⟨f,ef⟩ := hc
  have l (i : ℕ) (h : i ≤ g) : b * i ≤ k := eg ▸ Nat.mul_le_mul_left _ h
  have t (i : ℕ) (h : i ≤ f) : c * i ≤ k := ef ▸ Nat.mul_le_mul_left _ h
  have bg : 3 ≤ g := by
    by_contra! hg
    have := Nat.mul_le_mul_left b (show g ≤ 2 by omega)
    omega
  have cf : 2 ≤ f := by
    by_contra! hf
    have := Nat.mul_le_mul_left c (show f ≤ 1 by omega)
    omega
  rcases bg.eq_or_lt with rfl | hg
  · have f4 : 4 ≤ f := by
      by_contra! hf
      have := Nat.mul_le_mul_left c (show f ≤ 3 by omega)
      omega
    have := t 4 f4
    omega
  rcases (show 4 ≤ g by omega).eq_or_lt with rfl | hg
  · have f3 : 3 ≤ f := by
      by_contra! hf
      have := Nat.mul_le_mul_left c (show f ≤ 2 by omega)
      omega
    have := t 3 f3
    omega
  have := l 5 hg
  have := t 2 cf
  omega

include h in
theorem repetition_seven (hs : p.IsSpherical) (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ)
    (rank : Nat.card (I) = 7) (b : L) (v : 1 < vacuum b) : N ≤ 12 := by
  have bd := (h.repetition_bound irr b v).1
  have vb2 : vacuum b = 2 := by nlinarith
  obtain ⟨uz,rz,_⟩ := h.special_pair irr
  obtain ⟨σ,ne,swap⟩ := h.swap_roots p irr
  obtain ⟨A,d,tr,_⟩ := exists_galois_dualCodegree_column_dimension p hs σ.toRingEquiv
  let a := A.val
  have ua : vacuum a = 1 := multiplicity_of_transfer p hs a _ tr
  obtain ⟨f,ra,w⟩ := h.galois_restriction_mass p hs irr σ ne swap a (by omega) d
  obtain ⟨_,c,hc,ndv⟩ := h.repetition_separates irr b v a ua ra w
  have nc : coeff c ρ ≠ 0 := fun t => ndv (t.symm ▸ dvd_zero _)
  have vz : (z) ∈ S := mem_filter.mpr ⟨mem_univ _,by rw [vacuum_induction,uz]; decide⟩
  have va : a ∈ (S).erase (z) := mem_erase.mpr ⟨fun e => ra (e ▸ rz),
    mem_filter.mpr ⟨mem_univ _,by rw [vacuum_induction,ua]; decide⟩⟩
  have vb : b ∈ ((S).erase (z)).erase a := mem_erase.mpr ⟨by rintro rfl; omega,
    mem_erase.mpr ⟨by rintro rfl; omega,mem_filter.mpr ⟨mem_univ _,by rw [vacuum_induction]; omega⟩⟩⟩
  let R := (((S).erase (z)).erase a).erase b
  have vc : c ∈ R := mem_erase.mpr ⟨fun e => ndv (by rw [e]),mem_erase.mpr
    ⟨(mem_erase.mp hc).1,mem_erase.mpr ⟨fun e => nc (e ▸ rz),(mem_erase.mp hc).2⟩⟩⟩
  have pos (i : L) (hi : i ∈ R) : 0 < vacuum i := by
    rw [← vacuum_induction]
    exact Nat.pos_of_ne_zero (mem_filter.mp
      (mem_erase.mp (mem_erase.mp (mem_erase.mp hi).2).2).2).2
  have q := support_norm (C := C)
  rw [← sum_erase_add _ _ vz,← sum_erase_add _ _ va,← sum_erase_add _ _ vb,
    ← sum_erase_add _ _ vc,uz,ua,vb2,rank] at q
  have uc : vacuum c = 1 := by
    have t : vacuum c * vacuum c ≤ 1 := by omega
    have := pos c vc
    nlinarith
  have empty : R.erase c = ∅ := by
    rw [uc] at q
    by_contra hn
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hn
    have z1 := pos i (mem_erase.mp hi).2
    have z2 : 0 < ∑ j ∈ R.erase c, vacuum j * vacuum j :=
      sum_pos' (fun _ _ => Nat.zero_le _) ⟨i,hi,Nat.mul_pos z1 z1⟩
    omega
  have e := h.weighted_count
  have t := support_dimension p hs
  rw [← sum_erase_add _ _ vz,← sum_erase_add _ _ va,← sum_erase_add _ _ vb,
    ← sum_erase_add _ _ vc,empty,sum_empty,rz,ua,uc,vb2,mul_zero,add_zero,zero_add,one_mul,one_mul] at e
  have dz : pivotalDimension ℂ p (z).rep.1 = 1 := by
    have iz : (z).rep.1 ≅ 𝟙_ C := (Center.forget C).mapIso (fusionUnitClassRepIso ℂ)
    rw [← pivotalCharacter_of,of_iso iz]
    change pivotalCharacter p (of (𝟙_ C)) = _
    rw [of_unit,map_one]
  have da := congrArg (pivotalCharacter p) f
  rw [pivotalCharacter_of,map_add,map_one,map_zsmul,pivotalCharacter_of,natCast_zsmul,
    nsmul_eq_mul] at da
  rw [← sum_erase_add _ _ vz,← sum_erase_add _ _ va,← sum_erase_add _ _ vb,
    ← sum_erase_add _ _ vc,empty,sum_empty,dz,da,uz,ua,uc,vb2,Nat.cast_one,Nat.cast_ofNat,
    one_mul,one_mul,zero_add] at t
  have r : G = 2 * (N : ℂ) + κ * x := by
    rw [h.pivotal_global,h.pivotal_quadratic]
    ring
  have ma : (N : ℂ) * coeff a ρ = κ := by exact_mod_cast w
  have et : (coeff c ρ : ℂ) + 2 * coeff b ρ + coeff a ρ = κ := by exact_mod_cast e
  have eq : (κ : ℂ) * pivotalDimension ℂ p c.rep.1 = (coeff c ρ : ℂ) * G := by
    linear_combination (κ : ℂ) * t - 2 * h.repeated_dimension p hs irr b v -
      G * et + (coeff a ρ : ℂ) * r + 2 * ma
  have nd : pivotalDimension ℂ p c.rep.1 ≠ 0 := by
    intro hn
    rw [hn,mul_zero] at eq
    exact (mul_ne_zero (Nat.cast_ne_zero.mpr nc) (sphericalGlobalDimension_ne_zero p hs)) eq.symm
  have dv : coeff c ρ ∣ κ := by
    apply dvd_of_integral_natCast_div (K := ℂ) nc
    rw [(div_eq_div_iff (Nat.cast_ne_zero.mpr nc) nd).mpr (eq.trans (mul_comm _ _))]
    exact quotient_integral p hs c
  apply le_of_mul_le_mul_right _ (show (0 : ℤ) < coeff a ρ by omega)
  rw [w]
  exact_mod_cast ratios (Nat.pos_of_ne_zero ra) (h.repeated_dvd irr b v) dv e

end CatLib.IsNearIntegralAt
