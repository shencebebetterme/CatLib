/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:11:38 +08:00
-/
module

public import CatLib.TwoCategory.Gray.External.Basic

/-! # Pseudofunctor equations for external actions

We check equality on the underlying prelax functors and on the two
comparison families. These equations let us restrict an action
associativity law to a fixed input.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray.External
open CategoryTheory Bicategory Bicategory.Prod
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
variable {A B C D E : Type*} [Bicategory A] [Bicategory B] [Bicategory C]
    [Bicategory D] [Bicategory E]

/-- Equality on the underlying maps and both comparison families suffices. -/
theorem ext {F H : A ⥤ᵖ B} (p : F.toPrelaxFunctor = H.toPrelaxFunctor)
    (i : HEq F.mapId H.mapId) (m : HEq (@F.mapComp) (@H.mapComp)) : F = H := by
  cases F
  cases H
  cases p
  cases i
  cases m
  rfl

theorem comp_assoc (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) (H : C ⥤ᵖ D) :
    (F.comp G).comp H = F.comp (G.comp H) := by
  apply ext
  · rfl
  · apply heq_of_eq
    funext X
    apply Iso.ext
    change H.map₂ (_ ≫ _) ≫ _ = _ ≫ _ ≫ _
    rw [H.map₂_comp, Category.assoc]
    rfl
  · apply heq_of_eq
    funext X Y Z f g
    apply Iso.ext
    change H.map₂ (_ ≫ _) ≫ _ = _ ≫ _ ≫ _
    rw [H.map₂_comp, Category.assoc]
    rfl

@[simp] theorem comp_id (F : A ⥤ᵖ B) : F.comp (Pseudofunctor.id B) = F := by
  apply ext
  · rfl
  · apply heq_of_eq
    funext
    exact Iso.ext (Category.comp_id _)
  · apply heq_of_eq
    funext
    exact Iso.ext (Category.comp_id _)

@[simp] theorem id_comp (F : A ⥤ᵖ B) : (Pseudofunctor.id A).comp F = F := by
  apply ext
  · rfl
  · apply heq_of_eq
    funext X
    apply Iso.ext
    change F.map₂ (𝟙 _) ≫ _ = _
    rw [F.map₂_id, Category.id_comp]
    rfl
  · apply heq_of_eq
    funext X Y Z f g
    apply Iso.ext
    change F.map₂ (𝟙 _) ≫ _ = _
    rw [F.map₂_id, Category.id_comp]
    rfl

/-- Act by `F` in the second variable. -/
def second (A : Type*) [Bicategory A] (F : B ⥤ᵖ C) : A × B ⥤ᵖ A × C :=
  pair (fst A B).toPseudofunctor ((snd A B).toPseudofunctor.comp F)

/-- Fixing the last variable commutes with performing the first operation. -/
theorem first_fixed (T : A × B ⥤ᵖ D) (x : C) :
    (sectL (A × B) x).toPseudofunctor.comp
      (pair ((fst (A × B) C).toPseudofunctor.comp T) (snd (A × B) C).toPseudofunctor) =
    T.comp (sectL D x).toPseudofunctor := by
  apply ext
  · rfl
  · apply heq_of_eq
    funext X
    apply Iso.ext
    apply Prod.ext
    · change T.map₂ (𝟙 _) ≫ T.map₂ (𝟙 _) ≫ _ = _ ≫ 𝟙 _
      rw [T.map₂_id, Category.id_comp, Category.id_comp, Category.comp_id]
      rfl
    · rfl
  · apply heq_of_eq
    funext X Y Z f g
    apply Iso.ext
    apply Prod.ext
    · change T.map₂ (𝟙 _) ≫ T.map₂ (𝟙 _) ≫ _ = _ ≫ 𝟙 _
      rw [T.map₂_id, Category.id_comp, Category.id_comp, Category.comp_id]
      rfl
    · change (λ_ (𝟙 x)).inv ≫ 𝟙 _ = 𝟙 _ ≫ (λ_ (𝟙 x)).inv
      rw [Category.comp_id, Category.id_comp]

/-- Fixing the last variable before performing the second operation. -/
theorem last_fixed (A : Type*) [Bicategory A] (T : B × C ⥤ᵖ D) (x : C) :
    let P := (fst (A × B) C).toPseudofunctor
    (sectL (A × B) x).toPseudofunctor.comp
      (pair (P.comp (fst A B).toPseudofunctor)
        ((pair (P.comp (snd A B).toPseudofunctor) (snd (A × B) C).toPseudofunctor).comp T)) =
      second A ((sectL B x).toPseudofunctor.comp T) := by
  apply ext
  · rfl
  · apply heq_of_eq
    funext X
    apply Iso.ext
    apply Prod.ext
    · exact (Category.id_comp _).trans (Category.id_comp _)
    · change T.map₂ (𝟙 _) ≫ T.map₂ ((𝟙 _ ≫ 𝟙 _) ×ₘ 𝟙 _) ≫ _ = _ ≫ _ ≫ _
      rw [Category.id_comp]
      rfl
  · apply heq_of_eq
    funext X Y Z f g
    apply Iso.ext
    apply Prod.ext
    · exact (Category.id_comp _).trans (Category.id_comp _)
    · change T.map₂ _ ≫ T.map₂ ((𝟙 _ ≫ 𝟙 _) ×ₘ 𝟙 _) ≫ _ =
        T.map₂ (𝟙 _) ≫ T.map₂ _ ≫ _
      rw [Category.id_comp, T.map₂_id, Category.id_comp]
      change _ ≫ T.map₂ (𝟙 _) ≫ _ = _
      rw [T.map₂_id, Category.id_comp]
      rfl

end CatLib.TwoCategory.Gray.External
