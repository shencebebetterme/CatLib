/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 18:53:31 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.InducedMultiplicity
public import CatLib.FusionCategory.Center.MultiplicityFree

/-! # The weighted and unweighted counts in central induction -/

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
attribute [local instance] FusionCategory.center BraidedFusionCategory.ofExisting
variable [Fintype (SimpleClass (Center C))]
local notation "S" => inducedUnitSupport (C := C)

include h
theorem weighted_count : ∑ b ∈ S, vacuum b * coeff b ρ = κ := by
  have e := induction_gram_tensor u ρ
  change ∑ b : L, vacuum b * coeff b ρ = _ at e
  have all : ∑ b ∈ S, vacuum b * coeff b ρ = ∑ b : L, vacuum b * coeff b ρ := by
    apply sum_subset (subset_univ _)
    intro b hb no
    have v : vacuum b = 0 := by
      by_contra nv
      rw [← vacuum_induction] at nv
      exact no (mem_filter.mpr ⟨hb,nv⟩)
    rw [v,zero_mul]
  let t (l : I) : (u).rep ⊗ l.rep ≅ l.rep :=
    (fusionUnitClassRepIso ℂ ⊗ᵢ Iso.refl _) ≪≫ (λ_ _)
  rw [all,e,sum_eq_single ρ]
  · rw [(Linear.homCongr ℂ (t ρ) (Iso.refl _)).finrank_eq]
    rfl
  · intro j _ hj
    rw [(Linear.homCongr ℂ (t j) (Iso.refl _)).finrank_eq]
    exact h.no_other_constituent hj hj
  · exact fun hn => (hn (mem_univ ρ)).elim

theorem support_count_le : ∑ b ∈ S, coeff b ρ ≤ κ := by
  rw [← h.weighted_count]
  apply sum_le_sum
  intro b hb
  have nv : vacuum b ≠ 0 := by
    rw [← vacuum_induction]
    exact (mem_filter.mp hb).2
  exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero nv)

/-- Counting each distinct summand of I(1) once attains the weighted
count precisely when the fusion rules commute. -/
theorem support_count_eq_iff (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ) :
    ∑ b ∈ S, coeff b ρ = κ ↔ IsMulCommutative (GrothendieckRing C) := by
  obtain ⟨p,_⟩ := h.spherical_and_pseudoUnitary_conjugate.1
  have pos (b : L) (hb : b ∈ S) : 0 < vacuum b := by
    rw [← vacuum_induction]
    exact Nat.pos_of_ne_zero (mem_filter.mp hb).2
  rw [← h.weighted_count,commutative_iff_multiplicity_free p,
    sum_eq_sum_iff_of_le (fun b hb => Nat.le_mul_of_pos_left (coeff b ρ) (pos b hb))]
  simp_rw [vacuum_induction]
  constructor
  · intro eq b
    by_contra! v
    have hb : b ∈ S := mem_filter.mpr ⟨mem_univ _,by rw [vacuum_induction]; omega⟩
    exact (lt_mul_of_one_lt_left (h.repeated_contains irr b v) v).ne (eq b hb)
  · intro le b hb
    rw [Nat.le_antisymm (le b) (pos b hb),one_mul]
end CatLib.IsNearIntegralAt
