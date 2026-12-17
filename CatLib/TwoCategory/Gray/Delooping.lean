/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:02:32 +08:00
-/
module

public import CatLib.TwoCategory.Gray.EckmannHilton
public import Mathlib.CategoryTheory.Bicategory.SingleObj

/-! # Delooping a binary strong monoidal functor

A monoidal functor `F : C × D ⥤ E` produces a tensor pseudofunctor
`B C × B D ⥤ᵖ B E`. The action on 2-cells is that of the original
functor. The compositor is the inverse tensorator. In particular a
braiding on `C` gives such a pseudofunctor from `tensor C`.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory MonoidalCategory
open Functor.Monoidal Functor.LaxMonoidal
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]

/-- Deloop a binary functor, with `mapComp (f,g) (h,k) = (μIso F (f,g) (h,k)).symm`. -/
def deloop (F : C × D ⥤ E) [F.Monoidal] :
    Pseudofunctor (MonoidalSingleObj C × MonoidalSingleObj D) (MonoidalSingleObj E) where
  toPrelaxFunctor := PrelaxFunctor.mkOfHomFunctors (fun _ => MonoidalSingleObj.star E)
    (fun _ _ => F)
  mapId _ := (εIso F).symm
  mapComp f g := (μIso F f g).symm
  map₂_whisker_left f _ _ η := map_whiskerLeft F f η
  map₂_whisker_right η h := map_whiskerRight F η h
  map₂_associator f g h := map_associator F f g h
  map₂_left_unitor f := map_leftUnitor F f
  map₂_right_unitor f := map_rightUnitor F f

namespace Delooping

variable {F : C × C ⥤ C} [F.Monoidal]

/-- The tensor pseudofunctor with its two unit comparisons on `B C`. -/
def unitTensor (U : Unital F) : UnitTensor (MonoidalSingleObj C) (MonoidalSingleObj.star C) where
  tensor := deloop F
  compare := 𝟭 (EndMonoidal (MonoidalSingleObj.star C))
  unitors := by
    refine @Unital.mk ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact U.left
    · exact U.right
    · refine @NatTrans.IsMonoidal.mk ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · change ((𝟙 _ ≫ ε F) ≫ F.map _) ≫ U.left.hom.app _ = 𝟙 _
        rw [Category.id_comp]
        exact U.leftMonoidal.unit
      · intro X Y
        change ((𝟙 _ ≫ μ F _ _) ≫ F.map _) ≫ U.left.hom.app _ =
          (U.left.hom.app X ▷ _ ≫ _ ◁ U.left.hom.app Y) ≫ 𝟙 _
        rw [Category.id_comp, ← MonoidalCategory.tensorHom_def]
        exact U.leftMonoidal.tensor X Y
    · refine @NatTrans.IsMonoidal.mk ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · change ((𝟙 _ ≫ ε F) ≫ F.map _) ≫ U.right.hom.app _ = 𝟙 _
        rw [Category.id_comp]
        exact U.rightMonoidal.unit
      · intro X Y
        change ((𝟙 _ ≫ μ F _ _) ≫ F.map _) ≫ U.right.hom.app _ =
          (U.right.hom.app X ▷ _ ≫ _ ◁ U.right.hom.app Y) ≫ 𝟙 _
        rw [Category.id_comp, ← MonoidalCategory.tensorHom_def]
        exact U.rightMonoidal.tensor X Y

end Delooping

namespace Braided
variable (C : Type*) [Category* C] [MonoidalCategory C] [BraidedCategory C]

/-- At the two axes of the tensor functor the monoidal comparisons are
the ordinary left and right unitors. -/
def unitors : Unital (tensor C) where
  left := NatIso.ofComponents (fun X => λ_ X) (by
    intro X Y f
    change (𝟙 (𝟙_ C) ⊗ₘ f) ≫ (λ_ Y).hom = (λ_ X).hom ≫ f
    simp)
  right := NatIso.ofComponents (fun X => ρ_ X) (by
    intro X Y f
    change (f ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ Y).hom = (ρ_ X).hom ≫ f
    simp)
  leftMonoidal := {
    unit := by
      change ((λ_ (𝟙_ C)).inv ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ≫ (λ_ (𝟙_ C)).hom = 𝟙 _
      simp
    tensor := fun X Y => by
      change (tensorμ (𝟙_ C) X (𝟙_ C) Y ≫ ((λ_ (𝟙_ C)).hom ⊗ₘ 𝟙 _)) ≫ (λ_ (X ⊗ Y)).hom =
        ((λ_ X).hom ⊗ₘ (λ_ Y).hom) ≫ 𝟙 _
      rw [Category.assoc, Category.comp_id, tensorHom_id, leftUnitor_monoidal] }
  rightMonoidal := {
    unit := by
      change ((λ_ (𝟙_ C)).inv ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ≫ (ρ_ (𝟙_ C)).hom = 𝟙 _
      rw [← unitors_equal]
      simp
    tensor := fun X Y => by
      change (tensorμ X (𝟙_ C) Y (𝟙_ C) ≫ (𝟙 _ ⊗ₘ (λ_ (𝟙_ C)).hom)) ≫ (ρ_ (X ⊗ Y)).hom =
        ((ρ_ X).hom ⊗ₘ (ρ_ Y).hom) ≫ 𝟙 _
      rw [Category.assoc, Category.comp_id, id_tensorHom, rightUnitor_monoidal] }

/-- The tensor on the one-object bicategory associated to a braided category. -/
def unitTensor : UnitTensor (MonoidalSingleObj C) (MonoidalSingleObj.star C) :=
  Delooping.unitTensor (unitors C)

/-- Delooping followed by the endomorphism construction returns the
original braiding, with the same orientation. -/
theorem crossing_eq (X Y : C) : (unitTensor C).crossing X Y = β_ X Y := by
  apply Iso.ext
  change ((λ_ X).inv ▷ Y ≫ (𝟙_ C ⊗ X) ◁ (ρ_ Y).inv) ≫
    ((𝟙 _ ≫ tensorμ (𝟙_ C) X Y (𝟙_ C)) ≫
      (((λ_ Y).hom ≫ (ρ_ Y).inv) ⊗ₘ ((ρ_ X).hom ≫ (λ_ X).inv)) ≫
      (tensorδ Y (𝟙_ C) (𝟙_ C) X ≫ 𝟙 _)) ≫
    ((ρ_ Y).hom ▷ (𝟙_ C ⊗ X) ≫ Y ◁ (λ_ X).hom) = (β_ X Y).hom
  simp only [tensorμ, tensorδ, braiding_inv_tensorUnit_left, MonoidalCategory.tensorHom_def]
  monoidal

/-- The canonical comparison from endomorphisms back to `C` is braided
for the braiding computed by Eckmann–Hilton. -/
@[instance_reducible] def comparisonBraided :
    @Functor.Braided (EndMonoidal (MonoidalSingleObj.star C)) _
      (instMonoidalCategoryHom (MonoidalSingleObj.star C)) (unitTensor C).braided
      C _ _ _ (MonoidalSingleObj.endMonoidalStarFunctor C) := by
  refine @Functor.Braided.mk ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine @Functor.CoreMonoidal.toMonoidal ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    refine @Functor.CoreMonoidal.mk ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact Iso.refl _
    · exact fun _ _ => Iso.refl _
    · intro X Y f Z
      change f ▷ (Z : C) ≫ 𝟙 _ = 𝟙 _ ≫ f ▷ (Z : C)
      simp
    · intro X Y Z f
      change (Z : C) ◁ f ≫ 𝟙 _ = 𝟙 _ ≫ (Z : C) ◁ f
      simp
    · intro X Y Z
      change 𝟙 _ ▷ (Z : C) ≫ 𝟙 _ ≫ (α_ (X : C) (Y : C) (Z : C)).hom =
        (α_ (X : C) (Y : C) (Z : C)).hom ≫ (X : C) ◁ 𝟙 _ ≫ 𝟙 _
      simp
    · intro X
      change (λ_ (X : C)).hom = 𝟙 _ ▷ (X : C) ≫ 𝟙 _ ≫ (λ_ (X : C)).hom
      simp
    · intro X
      change (ρ_ (X : C)).hom = (X : C) ◁ 𝟙 _ ≫ 𝟙 _ ≫ (ρ_ (X : C)).hom
      simp
  · intro X Y
    change 𝟙 _ ≫ ((unitTensor C).crossing X Y).hom = (β_ (X : C) (Y : C)).hom ≫ 𝟙 _
    rw [crossing_eq, Category.id_comp, Category.comp_id]

end Braided
end CatLib.TwoCategory.Gray
