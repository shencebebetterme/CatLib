/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 18:47:16 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.ComparisonMatrix

/-! # The two factor inclusions in the double -/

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
open scoped MonObj ComonObj HopfObj Centralizer
variable [RigidCategory C] (A : C) [BimonObj A]
local notation "R" => RightAlgebra.action A
variable (p : Universal (𝟭 C) (RightAlgebra.action A).T.toFunctor)
local notation "P" => relative (T := Augmented.T (R)) (right p)
local notation "H" => Universal.obj p
local notation "D" => (𝟙_ C ⊗ A) ⊗ H

def unit : 𝟙_ C ⟶ H :=
  p.part.app (𝟙_ C) ≫ (Functor.OplaxMonoidal.η (R).T.toFunctor) ▷ H ≫ (λ_ H).hom

theorem map {X Y : C} (f : X ⟶ Y) : (P).map f = f ▷ H := by
  apply (P X).hom_ext
  intro M
  rw [HopfDouble.Relative.natural]
  erw [part (A := (R)),part (A := (R)),natural]
  rfl

theorem unit_formula (X : C) :
    (P).unit X = (ρ_ X).inv ≫ X ◁ unit A p := by
  unfold HopfDouble.Relative.unit
  erw [part (A := (R))]
  change (ρ_ X).inv ≫ X ◁ 𝟙 (𝟙_ C) ≫
      place (p.part.app (𝟙_ C) ≫ Functor.OplaxMonoidal.η (R).T.toFunctor ▷ H) X ≫
        (𝟙 (𝟙_ C)) ▷ (X ⊗ H) ≫ (λ_ _).hom = _
  rw [place,unit,braiding_tensorUnit_right]
  monoidal

omit [RigidCategory C] in
theorem free (X : C) :
    ((R).a.v X).f = X ◁ (λ_ A).inv := by
  change (ρ_ X).inv ▷ A ≫ Functor.OplaxMonoidal.δ (R).T.toFunctor X (𝟙_ C) ≫
    (R).a.e.app X ▷ (R).T.obj (𝟙_ C) = _
  rw [RightAlgebra.split_first]
  monoidal

def first : A ⟶ (D) :=
  (λ_ A).inv ≫ (ρ_ _).inv ≫ (𝟙_ C ⊗ A) ◁ unit A p

def second : H ⟶ (D) := (λ_ H).inv ≫ (R).T.η.app (𝟙_ C) ▷ H

variable [RigidCategory (RightAlgebra.action A).T.Algebra]
local notation "v" => Comparison.i (Augmented.Central.comparison (RightAlgebra.action_central A) (P))

theorem first_spec (Y : C) :
    (P).unit ((R).T.obj Y) ≫ (v).hom.app Y = Y ◁ first A p := by
  erw [unit_formula,comparison (A := (R)) p,free,first]
  monoidal

theorem second_spec (X : C) :
    (P).map ((R).T.η.app X) ≫ (v).hom.app X = X ◁ second A p := by
  erw [map,comparison (A := (R)) p,← comp_whiskerRight_assoc,(R).a.v_unit,second]
  monoidal

theorem matrix (X Y : C) :
    ((RightAlgebra.action_central A).matrix (P)).R.app X Y =
      place (p.part.app Y) X ≫ (Y ◁ first A p ⊗ₘ X ◁ second A p) := by
  rw [Augmented.Central.matrix_transfer,matrix_formula,assoc,tensorHom_comp_tensorHom]
  erw [first_spec,second_spec]
  exact congrArg (· ≫ _) (right_part p X Y)

end CatLib.HopfDouble.Braided.Insert
