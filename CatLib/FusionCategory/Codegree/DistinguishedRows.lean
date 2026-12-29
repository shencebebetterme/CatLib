/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:16:38 +08:00
-/
module

public import CatLib.FusionCategory.Codegree.BraidedRows
public import CatLib.FusionCategory.Frobenius.FPCodegree
import Mathlib.Logic.Equiv.Fintype

/-!
# Identifying a complete character table from all but one codegree

A partial label matching extends to the full character table when at
most one weight remains. The last value is forced by the unit column.
-/

@[expose] public section
noncomputable section
namespace CatLib.Codegree
open CategoryTheory MonoidalCategory GrothendieckRing CharacterProjector
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 580000

/-- Complete rows evaluated on an object recover the tensor-unit multiplicity. -/
theorem full_unit_object {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (χ : SimpleClass C → GrothendieckRing C →+* ℂ)
    (inj : Function.Injective χ) (X : C) :
    ∑ i, χ i (of X) / dualCodegree (χ i) =
      (Module.finrank ℂ ((fusionUnitClass (C := C) ℂ).rep ⟶ X) : ℂ) := by
  rw [of_eq_sum_simples ℂ X]
  simp only [zsmul_eq_mul,map_sum,map_mul,map_natCast,Int.cast_natCast,Finset.sum_div,
    mul_div_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,full_unit_column χ inj rfl]
  simp


variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "R" => (GrothendieckRing C →+* ℂ)

/-- Matching distinct candidate weights on all but one label matches every label. -/
theorem rows_of_distinct_weights (w : SimpleClass C → ℂ) (inj : Function.Injective w)
    (total : ∑ i, w i = 1) (s : Finset (SimpleClass C)) (rem : (sᶜ : Finset I).card ≤ 1)
    (occurs : ∀ i ∈ s, ∃ χ : R, dualCodegree χ = (w i)⁻¹) :
    ∃ χ : I ≃ R, ∀ i, dualCodegree (χ i) = (w i)⁻¹ := by
  obtain ⟨f,b⟩ := braided_rows (C := C)
  choose g matchg using fun i : s => occurs i.val i.property
  have gi : Function.Injective g := by
    intro i j eq
    exact Subtype.ext (inj (inv_injective ((matchg i).symm.trans
      ((congrArg dualCodegree eq).trans (matchg j)))))
  let e := Equiv.ofBijective f b
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair (fun i : s => i.val) (e.symm ∘ g)
    Subtype.val_injective (e.symm.injective.comp gi)
  let χ := p.trans e
  refine ⟨χ,?_⟩

  let u (i : I) := (dualCodegree (χ i))⁻¹
  have sum : ∑ i, u i = 1 := by
    simpa [u,of_iso (fusionUnitClassRepIso ℂ)] using
      full_unit_column χ χ.injective rfl (fusionUnitClass ℂ)
  have agree (i : I) (hi : i ∈ s) : u i = w i := by
    have h : χ i = g ⟨i,hi⟩ := congrArg e (hp ⟨i,hi⟩) |>.trans (e.apply_symm_apply _)
    unfold u
    rw [h,matchg,inv_inv]
  have left : ∑ i ∈ sᶜ, u i = ∑ i ∈ sᶜ, w i := by
    have h := Finset.sum_compl_add_sum s u
    have t := Finset.sum_compl_add_sum s w
    have r : ∑ i ∈ s, u i = ∑ i ∈ s, w i := Finset.sum_congr rfl agree
    rw [r,sum] at h
    rw [total] at t
    exact add_right_cancel (h.trans t.symm)
  intro i
  apply inv_injective
  rw [inv_inv]
  by_cases hi : i ∈ s
  · exact agree i hi
  · have eq : sᶜ = {i} :=
      (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr
        (Finset.mem_compl.mpr hi)) (by rwa [Finset.card_singleton])).symm
    simpa only [eq,Finset.sum_singleton] using left

end CatLib.Codegree
