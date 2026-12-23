/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 18:43:43 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.FreeComparison

/-! # Compatibility of the double comparison with insertion of a coaction -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble.Braided.Insert
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open BraidedCategory
set_option maxHeartbeats 550000
open Bimonad
variable [BraidedCategory C]
variable {Y W H : C}

def place (f : Y ⟶ W ⊗ H) (X : C) : X ⊗ Y ⟶ W ⊗ X ⊗ H :=
  X ◁ f ≫ (α_ X W H).inv ≫ (β_ X W).hom ▷ H ≫ (α_ _ _ _).hom

@[reassoc]
theorem natural (f : Y ⟶ W ⊗ H) {X U : C} (g : X ⟶ U) :
    g ▷ Y ≫ place f U = place f X ≫ W ◁ g ▷ H := by
  rw [place,place,← whisker_exchange_assoc,associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc,braiding_naturality_left,comp_whiskerRight,assoc,
    associator_naturality_middle,assoc,assoc,assoc]

theorem act {L : C} (f : Y ⟶ W ⊗ H) (a : W ⟶ L) (X : C) :
    place f X ≫ a ▷ (X ⊗ H) = place (f ≫ a ▷ H) X := by
  rw [place,place,whiskerLeft_comp,assoc,assoc,assoc,
    ← associator_naturality_left,← comp_whiskerRight_assoc,
    ← braiding_naturality_right,comp_whiskerRight,assoc,
    assoc,associator_inv_naturality_middle_assoc]

theorem tensor (f : Y ⟶ W ⊗ H) (X A : C) :
    place f (X ⊗ A) ≫ W ◁ (α_ X A H).hom =
    (α_ X A Y).hom ≫ place (place f A) X := by
  rw [place,place,place,braiding_tensor_left_hom]
  monoidal

variable [RigidCategory C] {A : Augmented C} (p : Universal (𝟭 C) A.T.toFunctor)
local notation "P" => relative (T := Augmented.T A) (right p)

theorem part (X : C) (M : A.T.Algebra) :
    (P X).part.app M = place (p.part.app M.A ≫ M.a ▷ p.obj) X := by
  change (right p X).part.app M.A ≫ M.a ▷ (X ⊗ p.obj) = _
  rw [right_part]
  exact act (p.part.app M.A) M.a X

open scoped Centralizer
variable [RigidCategory A.T.Algebra] (c : A.Central)

theorem comparison (X : C) :
    (c.comparison (P)).i.hom.app X =
      (A.a.v X).f ▷ p.obj ≫ (α_ X (A.T.obj (𝟙_ C)) p.obj).hom := by
  apply (P (A.T.obj X)).hom_ext
  intro M
  erw [c.comparison_part,part,part]
  let f := p.part.app M.A ≫ M.a ▷ p.obj
  change (A.a.v X).f ▷ M.A ≫ (α_ _ _ _).hom ≫ place (place f _) _ =
    place f _ ≫ M.A ◁ _
  rw [← tensor,whiskerLeft_comp]
  exact natural_assoc f (A.a.v X).f _

end CatLib.HopfDouble.Braided.Insert
