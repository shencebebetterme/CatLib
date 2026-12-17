/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 19:57:09 +08:00
-/
module

public import CatLib.FusionCategory.CommutingJoin

/-! # Products and joins of braided fusion subcategories

The simples in a join are the simple summands of products from its two
factors. Rigidity then gives the modular law for the subcategory lattice.
See EGNO, *Tensor Categories*, §8.21.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory
namespace CatLib.ClosedSimpleClasses
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [BraidedFusionCategory k C]
  [Fintype (SimpleClass C)]
local notation "Sub" => ClosedSimpleClasses k C

/-- A simple is in the join precisely when it is a summand of a product of
objects of the two subcategories. -/
theorem mem_sup_iff_product (S T : Sub) (i : SimpleClass C) :
    (S ⊔ T).mem i ↔ ∃ (A B : C), S.property A ∧ T.property B ∧ Nonempty (Retract i.rep (A ⊗ B)) :=
  S.mem_sup_iff_product_of_commute T (fun i j _ _ => ⟨β_ i.rep j.rep⟩) i

/-- Dedekind's modular law for braided fusion subcategories. -/
theorem inf_sup_of_le (S T H : Sub) (le : S ≤ H) :
    H ⊓ (S ⊔ T) = S ⊔ (H ⊓ T) := by
  apply le_antisymm _ (le_inf (sup_le le inf_le_left) (sup_le_sup_left inf_le_right S))
  intro i hi
  obtain ⟨A,B,ha,hb,⟨p⟩⟩ := (mem_sup_iff_product S T i).mp hi.2
  have nz : p.i ≠ 0 := fun h => id_nonzero i.rep (by simpa [h] using p.retract.symm)
  have dim := (Module.finrank_pos_iff_exists_ne_zero (R := k)).mpr ⟨p.i,nz⟩
  change 0 < Module.finrank k (i.rep ⟶ (tensorLeft A).obj B) at dim
  rw [hom_finrank_map_eq_sum_simples] at dim
  obtain ⟨j,_,pos⟩ := (Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp dim
  obtain ⟨g,hg⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_mul_pos_right pos)
  obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_mul_pos_left pos)
  let e := tensorLeftHomLinearEquiv k i.rep A (Aᘁ : C) j.rep
  have ne : e.symm f ≠ 0 := fun h => hf (e.symm.map_eq_zero_iff.mp h)
  let := epi_of_nonzero_to_simple ne
  have hj := H.property.prop_of_epi (e.symm f) (ObjectProperty.prop_tensor
    (H.rightDual_mem ((property_le_iff S H).mpr le _ ha)) ((H.simple_rep i).mpr hi.1))
  let := mono_of_nonzero_from_simple hf
  apply (mem_sup_iff_product S (H ⊓ T) i).mpr
  exact ⟨A,j.rep,ha,(by rw [property_inf]; exact ⟨hj,(T.simple_rep j).mpr (hb j ⟨g,hg⟩)⟩),⟨retractOfMono (k := k) f⟩⟩

end CatLib.ClosedSimpleClasses
