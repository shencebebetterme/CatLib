/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 16:05:42 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.PointedCodegree

/-! # The ordinary constituents of central induction for an irrational near-group rule -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory MonoidalCategory FusionCenter FusionCenter.Restriction
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {ρ : SimpleClass C} (h : IsNearIntegralAt ℂ ρ)
    (pt : ∀ i : SimpleClass C, i ≠ ρ → IsTensorInvertible i.rep)
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "V" => averageUnit (C := C)
local notation "κ" => fusionMultiplicity ℂ ρ.rep ρ.rep ρ.rep
local notation "n" => (fun i : I => (fusionMultiplicity ℂ (SimpleClass.rep i) ρ.rep ρ.rep : ℤ))
local notation "N" => (∑ i ∈ univ.erase ρ, n i ^ 2 : ℤ)
variable (p : PivotalStructure C)
local notation "x" => pivotalDimension ℂ p ρ.rep

attribute [local instance] FusionCategory.center BraidedFusionCategory.ofExisting
variable [Fintype (SimpleClass (Center C))]
set_option backward.isDefEq.respectTransparency false

include h pt

theorem pointed_induction (i : I) (hi : i ≠ ρ) (hu : i ≠ u) :
    ∃ b : L, coeff b i = 1 ∧ vacuum b = 1 := by
  have e := induction_gram_tensor i u
  change ∑ b : L, coeff b i * vacuum b = _ at e
  let t (l : I) : l.rep ⊗ (u).rep ≅ l.rep :=
    (Iso.refl _ ⊗ᵢ fusionUnitClassRepIso ℂ) ≪≫ (ρ_ _)
  have one : ∑ b : L, coeff b i * vacuum b = 1 := by
    rw [e,sum_eq_single_of_mem ρ (mem_univ _)]
    · rw [(Linear.homCongr ℂ (Iso.refl _) (t ρ)).finrank_eq,
        ← simple_hom_finrank_swap ℂ ρ.rep (i.rep ⊗ ρ.rep)]
      exact h.ordinary_one pt hi
    · intro j _ hj
      let := (pt j hj).isEquivalence_tensorRight
      let F := tensorRight j.rep
      let f := LinearEquiv.ofBijective (F.mapLinearMap ℂ (X := i.rep) (Y := (u).rep))
        ((Functor.FullyFaithful.ofFullyFaithful F).map_bijective i.rep (u).rep)
      let w : j.rep ⊗ (u).rep ≅ (u).rep ⊗ j.rep := t j ≪≫ (λ_ _).symm ≪≫
        ((fusionUnitClassRepIso ℂ).symm ⊗ᵢ Iso.refl _)
      rw [(Linear.homCongr ℂ (Iso.refl _) w).finrank_eq]
      exact f.finrank_eq.symm.trans (by simp [simpleClass_hom_finrank,hu])
  obtain ⟨b,_,hb⟩ := (sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp
    (show 0 < ∑ b : L, coeff b i * vacuum b by omega)
  have le : coeff b i * vacuum b ≤ 1 :=
    (single_le_sum (f := fun b => coeff b i * vacuum b) (fun _ _ => Nat.zero_le _) (mem_univ b)).trans one.le
  exact ⟨b,Nat.eq_one_of_dvd_one ⟨vacuum b,by omega⟩,
    Nat.eq_one_of_dvd_one ⟨coeff b i,by rw [mul_comm]; omega⟩⟩

theorem ordinary_bound (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ)
    (b : L) (v : vacuum b = 1) : ∑ i ∈ univ.erase ρ, coeff b i ≤ 2 := by
  obtain ⟨p,hs⟩ := h.spherical_and_pseudoUnitary_conjugate.1
  let r := ribbonCenterOfSpherical ℂ p hs
  have ht : CenterTwistInducedBy p r.toBraidingTwist := centerBraidingTwist_induced p
  obtain ⟨χ,row⟩ := row_exists p r ht b v
  have e := row_codegree p hs r ht χ b row
  rw [← ribbonTrace_id_eq_ribbonSimpleDimension,centerDimension_eq_pivotalDimension p r ht,
    h.pivotal_global p,pivotalDimension_sum_simples,← sum_erase_add _ _ (mem_univ ρ)] at e
  apply h.pointed_row_dimension pt p hs irr χ _ (coeff b ρ)
  rw [← e,Nat.cast_sum]
  congr 2
  apply sum_congr rfl
  intro i hi
  have ne := (mem_erase.mp hi).1
  simp only [h.pivotal_dimension p ne,fusionFPDim_rep_of_invertible ℂ i (pt i ne),Complex.ofReal_one,mul_one]
  rfl


theorem pointed_formula (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ)
    (i : I) (hi : i ≠ ρ) (hu : i ≠ u)
    (b : L) (ci : coeff b i = 1) (v : vacuum b = 1) :
    of b.rep.1 = 1 + of i.rep + (coeff b ρ : ℤ) • of ρ.rep := by
  have ne : (u) ≠ ρ := by
    obtain ⟨S,mem⟩ := h
    exact (mem _).mp S.unit
  have le := h.ordinary_bound pt irr b v
  have ui : (u) ∈ (univ.erase ρ).erase i :=
    mem_erase.mpr ⟨Ne.symm hu,mem_erase.mpr ⟨ne,mem_univ _⟩⟩
  have ii : i ∈ univ.erase ρ := mem_erase.mpr ⟨hi,mem_univ _⟩
  change coeff b (u) = 1 at v
  rw [← sum_erase_add _ _ ii,← sum_erase_add _ _ ui,v,ci] at le
  have z : ∑ j ∈ ((univ.erase ρ).erase i).erase (u), coeff b j = 0 := by omega
  rw [of_eq_sum_simples ℂ]
  change ∑ j : I, (coeff b j : ℤ) • of j.rep = _
  rw [← sum_erase_add _ _ (mem_univ ρ),← sum_erase_add _ _ ii,← sum_erase_add _ _ ui,v,ci,
    of_iso (fusionUnitClassRepIso ℂ),of_unit,sum_eq_zero]
  · simp
  intro j hj
  have w : coeff b j = 0 := (sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le _)).mp z j hj
  simp [w]

theorem pointed_lift (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ)
    (i : I) (hi : i ≠ ρ) (hu : i ≠ u) :
    ∃ (Z : Center C) (m : ℤ), of Z.1 = 1 + of i.rep + m • of ρ.rep := by
  obtain ⟨b,ci,v⟩ := h.pointed_induction pt i hi hu
  exact ⟨b.rep,coeff b ρ,h.pointed_formula pt irr i hi hu b ci v⟩

end CatLib.IsNearIntegralAt
