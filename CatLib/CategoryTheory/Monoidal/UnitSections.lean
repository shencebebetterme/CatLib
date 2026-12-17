/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:33:25 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
public import CatLib.CategoryTheory.Monoidal.BraidedProduct

/-! # Tensor inclusions in a product of monoidal categories

The functors `X ↦ (X,𝟙)` and `Y ↦ (𝟙,Y)` are strong monoidal and preserve the
componentwise braiding. The extra tensorator is the unitor `𝟙 ⊗ 𝟙 ≅ 𝟙`.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory BraidedCategory
namespace CatLib
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
set_option backward.isDefEq.respectTransparency false

instance : (Prod.sectL C (𝟙_ D)).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := Iso.refl _
  μIso := fun _ _ => (Iso.refl _).prod (λ_ (𝟙_ D))
  μIso_hom_natural_left := fun f X => by
    apply Prod.ext <;> simp [Prod.sectL]
  μIso_hom_natural_right := fun X f => by
    apply Prod.ext <;> simp [Prod.sectL]
  associativity := fun X Y Z => by
    apply Prod.ext <;> simp [Prod.sectL, unitors_equal]
  left_unitality := fun X => by
    apply Prod.ext <;> simp [Prod.sectL]
  right_unitality := fun X => by
    apply Prod.ext <;> simp [Prod.sectL, unitors_equal] }

instance : (Prod.sectR (𝟙_ C) D).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := Iso.refl _
  μIso := fun _ _ => (λ_ (𝟙_ C)).prod (Iso.refl _)
  μIso_hom_natural_left := fun f X => by
    apply Prod.ext <;> simp [Prod.sectR]
  μIso_hom_natural_right := fun X f => by
    apply Prod.ext <;> simp [Prod.sectR]
  associativity := fun X Y Z => by
    apply Prod.ext <;> simp [Prod.sectR, unitors_equal]
  left_unitality := fun X => by
    apply Prod.ext <;> simp [Prod.sectR]
  right_unitality := fun X => by
    apply Prod.ext <;> simp [Prod.sectR, unitors_equal] }

variable [BraidedCategory C] [BraidedCategory D]
attribute [local instance] productBraiding

instance : (Prod.sectL C (𝟙_ D)).Braided where
  braided X Y := by
    apply Prod.ext
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
    · change (λ_ (𝟙_ D)).hom ≫ 𝟙 _ = (β_ (𝟙_ D) (𝟙_ D)).hom ≫ (λ_ (𝟙_ D)).hom
      rw [braiding_tensorUnit_right, Category.assoc, Iso.inv_hom_id, unitors_equal]

instance : (Prod.sectR (𝟙_ C) D).Braided where
  braided X Y := by
    apply Prod.ext
    · change (λ_ (𝟙_ C)).hom ≫ 𝟙 _ = (β_ (𝟙_ C) (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom
      rw [braiding_tensorUnit_right, Category.assoc, Iso.inv_hom_id, unitors_equal]
    · exact (Category.id_comp _).trans (Category.comp_id _).symm

end CatLib
