module

public import CatLib.FusionCategory.SubcategoryLattice
public import CatLib.TensorCategory.Braided.Fusion
public import Mathlib.CategoryTheory.Retract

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

private def retractOfMono {A B : C} (f : A ⟶ B) [Mono f] : Retract A B := by
  let := FusionCategory.projective k A
  let := injective_of_projective A
  exact ⟨f, Injective.factorThru (𝟙 A) f, Injective.comp_factorThru ..⟩

private def tensorRetract {A B X Y : C} (p : Retract A X) (q : Retract B Y) : Retract (A ⊗ B) (X ⊗ Y) :=
  ⟨p.i ⊗ₘ q.i, p.r ⊗ₘ q.r, by simp only [tensorHom_comp_tensorHom, Retract.retract, id_tensorHom_id]⟩

private def dualRetract {A B : C} (p : Retract A B) : Retract (Aᘁ : C) (Bᘁ : C) :=
  ⟨p.rᘁ, p.iᘁ, by rw [← comp_rightAdjointMate, p.retract, rightAdjointMate_id]⟩

private def productClasses (S T : Sub) : Sub where
  mem i := ∃ (A B : C), S.property A ∧ T.property B ∧ Nonempty (Retract i.rep (A ⊗ B))
  unit := ⟨_, _, S.property.prop_unit, T.property.prop_unit, ⟨.ofIso (fusionUnitClassRepIso k ≪≫ (λ_ _).symm)⟩⟩
  mul i j l hi hj nz := by
    obtain ⟨A,B,ha,hb,⟨p⟩⟩ := hi
    obtain ⟨E,F,he,hf,⟨q⟩⟩ := hj
    obtain ⟨f, hn⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero nz)
    let := mono_of_nonzero_from_simple hn
    let t : (A ⊗ B) ⊗ (E ⊗ F) ≅ (A ⊗ E) ⊗ (B ⊗ F) :=
      ⟨tensorμ .., tensorδ .., tensorμ_tensorδ .., tensorδ_tensorμ ..⟩
    exact ⟨_,_, ObjectProperty.prop_tensor ha he, ObjectProperty.prop_tensor hb hf,
      ⟨((retractOfMono (k := k) f).trans (tensorRetract p q)).trans (.ofIso t)⟩⟩
  dual i hi := by
    obtain ⟨A,B,ha,hb,⟨p⟩⟩ := hi
    let := simple_rightDual k i.rep
    let r := Retract.ofIso (SimpleClass.repOfIso (i.repᘁ : C))
    exact ⟨_,_,S.rightDual_mem ha,T.rightDual_mem hb,
      ⟨(r.trans (dualRetract p)).trans (.ofIso (rightDualTensorIso A B ≪≫ β_ _ _))⟩⟩

/-- A simple is in the join precisely when it is a summand of a product of
objects of the two subcategories. -/
theorem mem_sup_iff_product (S T : Sub) (i : SimpleClass C) :
    (S ⊔ T).mem i ↔ ∃ (A B : C), S.property A ∧ T.property B ∧ Nonempty (Retract i.rep (A ⊗ B)) := by
  have l : S ≤ productClasses S T := fun {j} hj =>
    ⟨_,_,(S.simple_rep j).mpr hj,T.property.prop_unit,⟨.ofIso (ρ_ _).symm⟩⟩
  have r : T ≤ productClasses S T := fun {j} hj =>
    ⟨_,_,S.property.prop_unit,(T.simple_rep j).mpr hj,⟨.ofIso (λ_ _).symm⟩⟩
  refine ⟨fun hi => sup_le l r hi, ?_⟩
  rintro ⟨A,B,ha,hb,⟨p⟩⟩
  apply ((S ⊔ T).simple_rep i).mp
  exact (S ⊔ T).property.prop_of_mono p.i (ObjectProperty.prop_tensor
    ((property_le_iff S (S ⊔ T)).mpr le_sup_left _ ha) ((property_le_iff T (S ⊔ T)).mpr le_sup_right _ hb))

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
