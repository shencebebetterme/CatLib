/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 08:41:44 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Functor
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Tensor

/-! # Actions by the two sides of a strong monoidal functor -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
variable {D C : Type*} [Category* D] [Category* C] [MonoidalCategory C]
namespace Relative
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
variable [MonoidalCategory D] {U : D ⥤ C} [U.Monoidal]

section
variable (U)

def r (X : C) (A B : D) : (X ⊗ U.obj A) ⊗ U.obj B ⟶ X ⊗ U.obj (A ⊗ B) :=
  (α_ _ _ _).hom ≫ X ◁ μ U A B

def l (A B : D) (X : C) : U.obj (A ⊗ B) ⊗ X ⟶ U.obj A ⊗ U.obj B ⊗ X :=
  δ U A B ▷ X ≫ (α_ _ _ _).hom

def s (A B : D) (X : C) : U.obj A ⊗ U.obj B ⊗ X ⟶ U.obj (A ⊗ B) ⊗ X :=
  (α_ _ _ _).inv ≫ μ U A B ▷ X

@[reassoc (attr := simp)] theorem ls (A B : D) (X : C) : l U A B X ≫ s U A B X = 𝟙 _ := by
  simp [l,s,← comp_whiskerRight]

@[reassoc (attr := simp)] theorem sl (A B : D) (X : C) : s U A B X ≫ l U A B X = 𝟙 _ := by
  simp [l,s,← comp_whiskerRight_assoc]

@[reassoc]
theorem r_left (X : C) {A A' : D} (f : A ⟶ A') (B : D) :
    (X ◁ U.map f) ▷ U.obj B ≫ r U X A' B = r U X A B ≫ X ◁ U.map (f ▷ B) := by
  rw [r,r,associator_naturality_middle_assoc,← whiskerLeft_comp,
    μ_natural_left,whiskerLeft_comp,assoc]

@[reassoc]
theorem r_right (X : C) (A : D) {B B' : D} (f : B ⟶ B') :
    (X ⊗ U.obj A) ◁ U.map f ≫ r U X A B' = r U X A B ≫ X ◁ U.map (A ◁ f) := by
  rw [r,r,associator_naturality_right_assoc,← whiskerLeft_comp,
    μ_natural_right,whiskerLeft_comp,assoc]

@[reassoc]
theorem l_left {A A' : D} (f : A ⟶ A') (B : D) (X : C) :
    U.map (f ▷ B) ▷ X ≫ l U A' B X = l U A B X ≫ U.map f ▷ (U.obj B ⊗ X) := by
  rw [l,l,← comp_whiskerRight_assoc,← δ_natural_left,comp_whiskerRight,
    assoc,associator_naturality_left,assoc]

@[reassoc]
theorem l_right (A : D) {B B' : D} (f : B ⟶ B') (X : C) :
    U.map (A ◁ f) ▷ X ≫ l U A B' X = l U A B X ≫ U.obj A ◁ (U.map f ▷ X) := by
  rw [l,l,← comp_whiskerRight_assoc,← δ_natural_right,comp_whiskerRight,
    assoc,associator_naturality_middle,assoc]

@[reassoc]
theorem r_assoc (X : C) (A B E : D) :
    r U X A B ▷ U.obj E ≫ r U X (A ⊗ B) E ≫ X ◁ U.map (α_ A B E).hom =
      (α_ _ _ _).hom ≫ (X ⊗ U.obj A) ◁ μ U B E ≫ r U X A (B ⊗ E) := by
  simp only [r,comp_whiskerRight,assoc,associator_naturality_middle_assoc,
    ← whiskerLeft_comp,Functor.LaxMonoidal.associativity U]
  simp only [whiskerLeft_comp]
  monoidal

@[reassoc]
theorem l_assoc (A B E : D) (X : C) :
    U.map (α_ A B E).hom ▷ X ≫ l U A (B ⊗ E) X ≫ U.obj A ◁ l U B E X =
      l U (A ⊗ B) E X ≫ l U A B (U.obj E ⊗ X) := by
  simp only [l,whiskerLeft_comp,← associator_naturality_middle_assoc,assoc,
    ← comp_whiskerRight_assoc,← Functor.OplaxMonoidal.associativity U]
  simp only [comp_whiskerRight]
  monoidal

end
end Relative
end CatLib.HopfDouble
