/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:22:51 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Diagonal

/-! # Reversing crossings preserves Property F -/

@[expose] public section
noncomputable section
namespace CatLib.ArtinBraid
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

theorem reverse_crossing (X V : C) (n i : ℕ) :
    @crossing C _ _ (reverseBraiding C) X V n i = (crossing X V n i).symm := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    cases i with
    | zero =>
      cases n with
      | zero => rfl
      | succ n =>
        apply Iso.ext
        simp only [crossing,lastCrossing,Iso.trans_hom,Iso.symm_hom,Iso.trans_inv,Iso.symm_inv,
          whiskerLeftIso_inv,whiskerLeftIso_hom,Category.assoc]
        rfl
    | succ i => simp only [crossing,ih]; rfl

theorem PropertyF.reverse (h : PropertyF C) : @PropertyF C _ _ (reverseBraiding C) := by
  intro X n
  let R := @rep C _ _ (reverseBraiding C) X n
  have sub : R.range ≤ (rep X n).range := by
    rintro _ ⟨b,rfl⟩
    have hb : b ∈ Subgroup.closure (Set.range (generator n)) := by
      rw [generator, PresentedGroup.closure_range_of]; trivial
    induction hb using Subgroup.closure_induction with
    | mem _ hi =>
      obtain ⟨i,rfl⟩ := hi
      refine ⟨(generator n i)⁻¹,?_⟩
      rw [map_inv]
      unfold R rep
      rw [action_generator,@action_generator C _ _ (reverseBraiding C),reverse_crossing]
      rfl
    | one => simp
    | mul _ _ _ _ ha hb => rw [map_mul]; exact Subgroup.mul_mem _ ha hb
    | inv _ _ ha => rw [map_inv]; exact Subgroup.inv_mem _ ha
  let := h X n
  exact Finite.of_injective (Subgroup.inclusion sub) (Subgroup.inclusion_injective sub)

end CatLib.ArtinBraid
