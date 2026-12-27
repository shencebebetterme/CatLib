/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 08:42:27 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Action

/-! # The crossing on a relative centralizer -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
variable {D C : Type*} [Category* D] [Category* C] [MonoidalCategory C]
namespace Relative
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
variable [MonoidalCategory D] {U : D ⥤ C} [U.Monoidal]
variable (P : Relative U) (X : C)

omit [MonoidalCategory D] [U.Monoidal] in
@[reassoc]
theorem part_nat {A B : D} (f : A ⟶ B) :
    X ◁ U.map f ≫ (P X).part.app B = (P X).part.app A ≫ U.map f ▷ (P X).obj :=
  (P X).part.naturality f

def joined (B : D) : Family ((U ⋙ tensorLeft X) ⋙ tensorRight (U.obj B)) U
    (U.obj B ⊗ (P X).obj) where
  app A := r U X A B ≫ (P X).part.app (A ⊗ B) ≫ l U A B (P X).obj
  naturality A A' f := by
    change (X ◁ U.map f) ▷ U.obj B ≫ _ = (_ ≫ _ ≫ _) ≫ U.map f ▷ _
    rw [r_left_assoc,P.part_nat_assoc,l_left,assoc,assoc]

variable [∀ A : D, HasRightDual (U.obj A)]

def crossing (B : D) : (P X).obj ⊗ U.obj B ⟶ U.obj B ⊗ (P X).obj :=
  ((P X).tensor (U.obj B)).desc (P.joined X B)

@[reassoc]
theorem cross (A B : D) :
    (P X).part.app A ▷ U.obj B ≫ (α_ _ _ _).hom ≫ U.obj A ◁ P.crossing X B =
      r U X A B ≫ (P X).part.app (A ⊗ B) ≫ l U A B (P X).obj :=
  (assoc _ _ _).symm.trans (((P X).tensor (U.obj B)).fac (P.joined X B) A)

omit [MonoidalCategory D] [U.Monoidal] [∀ A : D, HasRightDual (U.obj A)] in
theorem tensor_ext {Y Z : C} [HasRightDual Y] {f g : (P X).obj ⊗ Y ⟶ Z}
    (h : ∀ A, (P X).part.app A ▷ Y ≫ (α_ _ _ _).hom ≫ U.obj A ◁ f =
      (P X).part.app A ▷ Y ≫ (α_ _ _ _).hom ≫ U.obj A ◁ g) : f = g := by
  apply ((P X).tensor Y).hom_ext
  intro A
  change (_ ▷ Y ≫ _) ≫ _ = (_ ▷ Y ≫ _) ≫ _
  rw [assoc,assoc,h]

theorem crossing_natural {A B : D} (f : A ⟶ B) :
    (P X).obj ◁ U.map f ≫ P.crossing X B = P.crossing X A ≫ U.map f ▷ (P X).obj := by
  apply P.tensor_ext X
  intro L
  rw [whiskerLeft_comp,whiskerLeft_comp,← associator_naturality_right_assoc]
  erw [← whisker_exchange_assoc,P.cross,P.cross_assoc,r_right_assoc,
    P.part_nat_assoc,l_right,assoc,assoc]

end Relative
end CatLib.HopfDouble
