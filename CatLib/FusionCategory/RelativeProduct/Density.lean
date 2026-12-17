/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:40:14 +08:00
-/
module

public import CatLib.FusionCategory.SubcategoryJoin

/-! # Retract generators of a join of fusion subcategories

An object of `M ∨ N` is a summand of a single tensor product `m ⊗ n`
with `m ∈ M` and `n ∈ N`. For a direct sum of simple constituents, take
the direct sums of the left and right factors separately and retract
onto the diagonal pairs.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false

/-- Assemble retractions `Xᵢ ↪ Aᵢ ⊗ Bᵢ ↠ Xᵢ` into a retraction of `⨁ Xᵢ`
from `(⨁ Aᵢ) ⊗ (⨁ Bᵢ)`. -/
def biproductTensorRetract {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] {I : Type*} [Finite I] (X A B : I → C)
    [HasBiproduct X] [HasBiproduct A] [HasBiproduct B]
    (t : ∀ i, Retract (X i) (A i ⊗ B i)) : Retract (⨁ X) ((⨁ A) ⊗ (⨁ B)) where
  i := biproduct.desc (fun i => (t i).i ≫ (biproduct.ι A i ⊗ₘ biproduct.ι B i))
  r := biproduct.lift (fun i => (biproduct.π A i ⊗ₘ biproduct.π B i) ≫ (t i).r)
  retract := by
    apply biproduct.hom_ext'
    intro i
    apply biproduct.hom_ext
    intro j
    rw [biproduct.ι_desc_assoc, Category.assoc, Category.assoc, biproduct.lift_π,
      ← Category.assoc (biproduct.ι A i ⊗ₘ biproduct.ι B i), tensorHom_comp_tensorHom,
      Category.comp_id]
    by_cases e : i = j
    · subst j
      simp
    · simp [biproduct.ι_π_ne _ e]

namespace ClosedSimpleClasses
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]

/-- Finite direct sums stay in a given fusion subcategory. -/
theorem biproduct_mem [FusionCategory k C] (S : ClosedSimpleClasses k C)
    {I : Type*} [Finite I] (X : I → C) [HasBiproduct X] (h : ∀ i, S.property (X i)) :
    S.property (⨁ X) := by
  rintro i ⟨f,hf⟩
  by_contra ne
  apply hf
  apply biproduct.hom_ext
  intro j
  rw [zero_comp]
  exact by_contra fun nz => ne (h j i ⟨_,nz⟩)

attribute [local instance] Abelian.hasFiniteBiproducts
variable [BraidedFusionCategory k C] [Fintype (SimpleClass C)] (S T : ClosedSimpleClasses k C)

/-- Any object of the join is a summand of a single product of objects of
the two factors. Conversely each such summand belongs to the join. -/
theorem property_sup_iff_retract (X : C) :
    (S ⊔ T).property X ↔ ∃ A B : C, S.property A ∧ T.property B ∧ Nonempty (Retract X (A ⊗ B)) := by
  constructor
  · intro hx
    obtain ⟨n,v,⟨e⟩⟩ := exists_rep_decomposition k X
    let V (i : Fin n) := (v i).rep
    have h (i : Fin n) : ∃ A B : C, S.property A ∧ T.property B ∧ Nonempty (Retract (V i) (A ⊗ B)) := by
      apply (S.mem_sup_iff_product T (v i)).mp
      apply hx
      refine ⟨biproduct.ι V i ≫ e.inv, fun z => ?_⟩
      have w : biproduct.ι V i = 0 := (cancel_mono e.inv).mp (z.trans zero_comp.symm)
      exact id_nonzero _ (by simpa [w] using (biproduct.ι_π_self V i).symm)
    choose A B ha hb t using h
    exact ⟨⨁ A,⨁ B,S.biproduct_mem A ha,T.biproduct_mem B hb,
      ⟨(Retract.ofIso e).trans (biproductTensorRetract V A B (fun i => (t i).some))⟩⟩
  · rintro ⟨A,B,ha,hb,⟨t⟩⟩
    exact (S ⊔ T).property.prop_of_mono t.i (ObjectProperty.prop_tensor
      ((property_le_iff S (S ⊔ T)).mpr le_sup_left _ ha)
      ((property_le_iff T (S ⊔ T)).mpr le_sup_right _ hb))

end ClosedSimpleClasses
end CatLib
