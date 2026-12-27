/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:21:17 +08:00
-/
module

public import CatLib.CategoryTheory.Bicategory.HomModule.Action
public import CatLib.CategoryTheory.Monoidal.OppositeLinear
public import Mathlib.CategoryTheory.Bicategory.End

/-! # Tensor order in the hom-module reconstruction

Precomposition is a right action of endomorphisms in reverse diagrammatic
order. Unwrapping the universe adjustment identifies this acting category
monoidally with the reversed loop category.
-/

@[expose] public section
noncomputable section
namespace CategoryTheory.Bicategory.EndCat

open MonoidalOpposite
variable {B : Type*} [Bicategory B] (a : B)

/-- The object wrapper in the reconstruction changes only the universe.
The tensor on the acting category reverses composition of loops. -/
def reverseEquivalence : EndCat a ≌ (EndMonoidal a)ᴹᵒᵖ where
  functor := HomCat.forget ⋙ mopFunctor _
  inverse := { obj := fun X => of X.unmop, map := fun f => f.unmop }
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp X := Category.id_comp (𝟙 _)

set_option backward.isDefEq.respectTransparency false in
instance : (reverseEquivalence a).functor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := Iso.refl _
    μIso _ _ := Iso.refl _
    μIso_hom_natural_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
    μIso_hom_natural_right := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
    associativity := by intros; simp; rfl
    left_unitality := by intros; simp; rfl
    right_unitality := by intros; simp; rfl }

variable [∀ X Y : B, Preadditive (X ⟶ Y)]

instance : (reverseEquivalence a).functor.Additive where
  map_add := by intros; rfl

instance {k : Type*} [Field k] [∀ X Y : B, Linear k (X ⟶ Y)] :
    (reverseEquivalence a).functor.Linear k where
  map_smul := by intros; rfl

end CategoryTheory.Bicategory.EndCat
