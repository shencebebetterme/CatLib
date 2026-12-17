/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:41:56 +08:00
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Pi.Basic

/-! # Products of bicategories with varying fibres

Flux blocks are module bicategories over different groups. This construction
takes their product, with strictly functorial projections on all three levels.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory
universe v w u t

/-- An object in each block, with the index allowed to change the bicategory. -/
@[ext] structure Blocks {I : Type t} (B : I → Type u) where
  obj : ∀ i, B i

namespace Blocks
variable {I : Type t} {B : I → Type u} [∀ i, Bicategory.{v,w} (B i)]

instance : Quiver (Blocks B) where
  Hom X Y := ∀ g, X.obj g ⟶ Y.obj g

/-- Pointwise bicategorical composition. -/
instance bicategory : Bicategory (Blocks B) where
  id X g := 𝟙 (X.obj g)
  comp F H g := F g ≫ H g
  homCategory X Y := inferInstanceAs (Category (∀ g, X.obj g ⟶ Y.obj g))
  whiskerLeft F _ _ t g := F g ◁ t g
  whiskerRight t F g := t g ▷ F g
  associator F H K := Pi.isoMk (fun g => α_ (F g) (H g) (K g))
  leftUnitor F := Pi.isoMk (fun g => λ_ (F g))
  rightUnitor F := Pi.isoMk (fun g => ρ_ (F g))
  whiskerLeft_id F H := funext fun g => Bicategory.whiskerLeft_id (F g) (H g)
  whiskerLeft_comp F _ _ _ t s := funext fun g => Bicategory.whiskerLeft_comp (F g) (t g) (s g)
  id_whiskerLeft t := funext fun g => Bicategory.id_whiskerLeft (t g)
  comp_whiskerLeft F H _ _ t := funext fun g => Bicategory.comp_whiskerLeft (F g) (H g) (t g)
  id_whiskerRight F H := funext fun g => Bicategory.id_whiskerRight (F g) (H g)
  comp_whiskerRight t s H := funext fun g => Bicategory.comp_whiskerRight (t g) (s g) (H g)
  whiskerRight_id t := funext fun g => Bicategory.whiskerRight_id (t g)
  whiskerRight_comp t F H := funext fun g => Bicategory.whiskerRight_comp (t g) (F g) (H g)
  whisker_assoc F _ _ t H := funext fun g => Bicategory.whisker_assoc (F g) (t g) (H g)
  whisker_exchange t s := funext fun g => Bicategory.whisker_exchange (t g) (s g)
  pentagon F H K L := funext fun g => Bicategory.pentagon (F g) (H g) (K g) (L g)
  triangle F H := funext fun g => Bicategory.triangle (F g) (H g)

variable {X Y : Blocks B}

/-- Assemble a family of equivalences into an equivalence in the product. -/
def equivalence (e : ∀ g, Bicategory.Equivalence (X.obj g) (Y.obj g)) :
    Bicategory.Equivalence X Y :=
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (f := (fun g => (e g).hom : X ⟶ Y)) (g := (fun g => (e g).inv : Y ⟶ X))
    (Pi.isoMk (fun g => (e g).unit)) (Pi.isoMk (fun g => (e g).counit))

/-- Taking a single fibre preserves the composition of 1-cells strictly. -/
def eval (g : I) :
    StrictPseudofunctor (Blocks B) (B g) :=
  StrictPseudofunctor.mk' {
    obj X := X.obj g
    map F := F g
    map₂ a := a g
    map₂_id := fun _ => rfl
    map₂_comp := fun _ _ => rfl
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
    map₂_whisker_left := by
      intros
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
    map₂_whisker_right := by
      intros
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
    map₂_left_unitor := by intros; erw [eqToHom_refl]; exact (Category.id_comp _).symm
    map₂_right_unitor := by intros; erw [eqToHom_refl]; exact (Category.id_comp _).symm
    map₂_associator := by
      intros
      erw [eqToHom_refl]
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm }

end Blocks
end CatLib.TwoCategory
