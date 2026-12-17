/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:36:12 +08:00
-/
module

public import CatLib.TwoCategory.TwoVect.Adjoints
public import CatLib.TwoCategory.TwoVect.Deligne
public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
public import Mathlib.CategoryTheory.Pi.Basic

/-! # Graded 2-vector spaces

An object is a family of finite semisimple linear categories. A 1-cell
is a grade-preserving family of linear functors and a 2-cell is a family
of natural transformations. All structure, including adjunction data,
is computed pointwise. This part works over any field and grading set.
See Décoppet, *The Morita Theory of Fusion 2-Categories*,
Example 1.3.5, for the finite group grading and its convolution.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory
universe u w v

/-- The fibre `X.obj g` is the 2-vector space of objects of grade `g`. -/
@[ext] structure GradedTwoVect (k : Type u) [Field k] (G : Type w) where
  obj : G → TwoVect.{u,u+1} k

namespace GradedTwoVect
variable {k : Type u} [Field k] {G : Type w}

instance : Quiver (GradedTwoVect k G) where
  Hom X Y := ∀ g, X.obj g ⟶ Y.obj g

/-- Vertical and horizontal composition of graded transformations are
computed in the corresponding hom category in each grade. -/
instance bicategory : Bicategory (GradedTwoVect k G) where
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

instance strict : Bicategory.Strict (GradedTwoVect k G) where
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

instance homPreadditive (X Y : GradedTwoVect k G) : Preadditive (X ⟶ Y) where
  homGroup F H := inferInstanceAs (AddCommGroup (∀ g, F g ⟶ H g))
  add_comp _ _ _ a b c := funext fun g => Preadditive.add_comp _ _ _ (a g) (b g) (c g)
  comp_add _ _ _ a b c := funext fun g => Preadditive.comp_add _ _ _ (a g) (b g) (c g)

instance homLinear (X Y : GradedTwoVect k G) : Linear k (X ⟶ Y) where
  homModule F H := inferInstanceAs (Module k (∀ g, F g ⟶ H g))
  comp_smul _ _ _ a r b := funext fun g => Linear.comp_smul _ _ _ (a g) r (b g)
  smul_comp _ _ _ r a b := funext fun g => Linear.smul_comp _ _ _ r (a g) (b g)

instance locallyLinear : LocallyLinear k (GradedTwoVect k G) where
  whiskerLeft_add F _ _ a b := funext fun g => LocallyAdditive.whiskerLeft_add (F g) (a g) (b g)
  add_whiskerRight a b F := funext fun g => LocallyAdditive.add_whiskerRight (a g) (b g) (F g)
  whiskerLeft_smul F _ _ r a := funext fun g => LocallyLinear.whiskerLeft_smul (F g) r (a g)
  smul_whiskerRight r a F := funext fun g => LocallyLinear.smul_whiskerRight r (a g) (F g)

variable {X Y : GradedTwoVect k G}

/-- The unit and counit of a graded adjunction are the families of units and counits. -/
def adjunction {F : X ⟶ Y} {H : Y ⟶ X} (a : ∀ g, Bicategory.Adjunction (F g) (H g)) :
    Bicategory.Adjunction F H where
  unit g := (a g).unit
  counit g := (a g).counit
  left_triangle := funext fun g => (a g).left_triangle
  right_triangle := funext fun g => (a g).right_triangle

instance hasAdjoints : HasAdjoints (GradedTwoVect k G) where
  isLeftAdjoint F := Bicategory.IsLeftAdjoint.mk
    (adjunction (F := F) (H := fun g => (TwoVect.rightAdjointData (F g)).1)
      (fun g => (TwoVect.rightAdjointData (F g)).2))
  isRightAdjoint F := Bicategory.IsRightAdjoint.mk
    (adjunction (F := fun g => (TwoVect.leftAdjointData (F g)).1) (H := F)
      (fun g => (TwoVect.leftAdjointData (F g)).2))

/-- Assemble a family of equivalences into a graded equivalence. -/
def equivalence (e : ∀ g, Bicategory.Equivalence (X.obj g) (Y.obj g)) :
    Bicategory.Equivalence X Y :=
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (f := (fun g => (e g).hom : X ⟶ Y)) (g := (fun g => (e g).inv : Y ⟶ X))
    (Pi.isoMk (fun g => (e g).unit)) (Pi.isoMk (fun g => (e g).counit))

/-- Taking a single fibre preserves the composition of functors strictly. -/
def eval (k : Type u) [Field k] (g : G) :
    StrictPseudofunctor (GradedTwoVect k G) (TwoVect.{u,u+1} k) :=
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

end GradedTwoVect
end CatLib.TwoCategory
