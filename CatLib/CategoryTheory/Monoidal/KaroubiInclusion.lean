/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:26:56 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.KaroubiFunctor

/-! # The canonical braided monoidal embedding in the Karoubi envelope -/

@[expose] public section
noncomputable section
namespace CatLib.KaroubiTensor
open CategoryTheory Idempotents MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C]

theorem inclusion_comm (X Y : C) :
    ((toKaroubi C).obj X ⊗ (toKaroubi C).obj Y).p ≫ 𝟙 (X ⊗ Y) =
      𝟙 (X ⊗ Y) ≫ ((toKaroubi C).obj (X ⊗ Y)).p := by
  change (𝟙 X ⊗ₘ 𝟙 Y) ≫ _ = _ ≫ 𝟙 (X ⊗ Y)
  rw [id_tensorHom_id]

def inclusionIso (X Y : C) :
    (toKaroubi C).obj X ⊗ (toKaroubi C).obj Y ≅ (toKaroubi C).obj (X ⊗ Y) :=
  restrictIso _ _ (Iso.refl _) (inclusion_comm X Y)

theorem inclusion_spec (X Y : C) : Restricts (inclusionIso X Y).hom (𝟙 (X ⊗ Y)) :=
  restrict_spec _ _ _ (inclusion_comm X Y)

omit [MonoidalCategory C] in
theorem inc {X Y : C} (f : X ⟶ Y) : Restricts ((toKaroubi C).map f) f :=
  ⟨Category.id_comp _, Category.comp_id _⟩

instance : (toKaroubi C).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := Iso.refl _
  μIso := inclusionIso
  μIso_hom_natural_left := fun f X =>
    (((inc f).tensor (identity _)).comp (inclusion_spec _ X)).eq
      ((inclusion_spec _ X).comp (inc (f ▷ X)))
      (by erw [Category.id_comp, Category.comp_id, tensorHom_id]; rfl)
  μIso_hom_natural_right := fun X f =>
    (((identity _).tensor (inc f)).comp (inclusion_spec X _)).eq
      ((inclusion_spec X _).comp (inc (X ◁ f)))
      (by erw [Category.id_comp, Category.comp_id, id_tensorHom]; rfl)
  associativity := fun X Y Z =>
    (((inclusion_spec X Y).tensor (identity _)).comp ((inclusion_spec (X ⊗ Y) Z).comp
      (inc (α_ X Y Z).hom))).eq
      ((assoc _ _ _).comp (((identity _).tensor (inclusion_spec Y Z)).comp
        (inclusion_spec X (Y ⊗ Z))))
      (by erw [id_tensorHom_id, id_tensorHom_id, Category.id_comp, Category.id_comp,
        Category.id_comp, Category.comp_id]; rfl)
  left_unitality := fun X =>
    (left _).eq (((identity _).tensor (identity _)).comp
      ((inclusion_spec _ X).comp (inc (λ_ X).hom)))
      (by erw [id_tensorHom_id, Category.id_comp, Category.id_comp]; rfl)
  right_unitality := fun X =>
    (right _).eq (((identity _).tensor (identity _)).comp
      ((inclusion_spec X _).comp (inc (ρ_ X).hom)))
      (by erw [id_tensorHom_id, Category.id_comp, Category.id_comp]; rfl) }

instance [BraidedCategory C] : (toKaroubi C).Braided where
  braided X Y := ((inclusion_spec X Y).comp (inc (β_ X Y).hom)).eq
    ((braid _ _).comp (inclusion_spec Y X)) (by erw [Category.id_comp, Category.comp_id]; rfl)

end CatLib.KaroubiTensor
