/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 07:41:37 +08:00
-/
module

public import Mathlib.CategoryTheory.Monad.Adjunction
public import CatLib.CategoryTheory.Monoidal.Bimonad.Basic

/-! # The bimonad associated to a monoidal adjunction -/

@[expose] public section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open Functor.LaxMonoidal Functor.Monoidal
variable {D : Type*} [Category* D] [MonoidalCategory D]
  {F : C ⥤ D} {U : D ⥤ C} (a : F ⊣ U) [F.OplaxMonoidal] [U.Monoidal] [a.IsMonoidal]

theorem counit_tensor (X Y : D) :
    a.counit.app (X ⊗ Y) = F.map (δ U X Y) ≫ δ F (U.obj X) (U.obj Y) ≫
      (a.counit.app X ⊗ₘ a.counit.app Y) := by
  rw [← a.map_μ_comp_counit_app_tensor,← F.map_comp_assoc,δ_μ,F.map_id,Category.id_comp]

theorem counit_unit :
    a.counit.app (𝟙_ D) = F.map (η U) ≫ η F := by
  rw [← a.map_ε_comp_counit_app_unit,← F.map_comp_assoc,η_ε,F.map_id,Category.id_comp]

scoped instance ofAdjunction : IsBimonad a.toMonad where
  toOplaxMonoidal := inferInstanceAs (F ⋙ U).OplaxMonoidal
  unit_one := by
    change a.unit.app _ ≫ U.map (η F) ≫ η U = _
    rw [a.unit_app_unit_comp_map_η_assoc,ε_η]
    rfl
  unit_tensor X Y := by
    change a.unit.app _ ≫ U.map (δ F _ _) ≫ δ U _ _ = _
    rw [a.unit_app_tensor_comp_map_δ_assoc,μ_δ,Category.comp_id]
    rfl
  mul_one := by
    change U.map (a.counit.app (F.obj (𝟙_ C))) ≫ U.map (η F) ≫ η U =
      U.map (F.map (U.map (η F) ≫ η U)) ≫ U.map (η F) ≫ η U
    rw [← U.map_comp_assoc,← a.counit_naturality (η F),counit_unit]
    simp only [Functor.map_comp,Category.assoc]
  mul_tensor X Y := by
    change U.map (a.counit.app (F.obj (X ⊗ Y))) ≫ U.map (δ F X Y) ≫ δ U _ _ =
      U.map (F.map (U.map (δ F X Y) ≫ δ U _ _)) ≫
      (U.map (δ F _ _) ≫ δ U _ _) ≫ (U.map (a.counit.app _) ⊗ₘ U.map (a.counit.app _))
    rw [← U.map_comp_assoc,← a.counit_naturality (δ F X Y),counit_tensor]
    simp only [Functor.map_comp,Category.assoc,δ_natural,Functor.id_obj]

def comparisonUnit : 𝟙_ a.toMonad.Algebra ≅ (Monad.comparison a).obj (𝟙_ D) :=
  Monad.Algebra.isoMk (εIso U) (by
    change U.map (F.map (ε U)) ≫ U.map (a.counit.app (𝟙_ D)) =
      (U.map (η F) ≫ η U) ≫ ε U
    rw [← U.map_comp,a.map_ε_comp_counit_app_unit,Category.assoc,η_ε,Category.comp_id])

def comparisonTensor (X Y : D) :
    (Monad.comparison a).obj X ⊗ (Monad.comparison a).obj Y ≅
      (Monad.comparison a).obj (X ⊗ Y) :=
  Monad.Algebra.isoMk (μIso U X Y) (by
    change U.map (F.map (μ U X Y)) ≫ U.map (a.counit.app (X ⊗ Y)) =
      ((U.map (δ F _ _) ≫ δ U _ _) ≫
        (U.map (a.counit.app X) ⊗ₘ U.map (a.counit.app Y))) ≫ μ U X Y
    rw [← U.map_comp,a.map_μ_comp_counit_app_tensor,U.map_comp,Category.assoc,
      Category.assoc,δ_natural_assoc]
    simp only [Functor.id_obj,δ_μ,Category.comp_id])

def comparisonCore : (Monad.comparison a).CoreMonoidal where
  εIso := comparisonUnit a
  μIso := comparisonTensor a
  μIso_hom_natural_left f Z := by
    apply a.toMonad.forget.map_injective
    exact μ_natural_left U f Z
  μIso_hom_natural_right Z f := by
    apply a.toMonad.forget.map_injective
    exact μ_natural_right U Z f
  associativity X Y Z := by
    apply a.toMonad.forget.map_injective
    exact Functor.LaxMonoidal.associativity U X Y Z
  left_unitality X := by
    apply a.toMonad.forget.map_injective
    exact Functor.LaxMonoidal.left_unitality U X
  right_unitality X := by
    apply a.toMonad.forget.map_injective
    exact Functor.LaxMonoidal.right_unitality U X

scoped instance comparisonMonoidal : (Monad.comparison a).Monoidal :=
  (comparisonCore a).toMonoidal

end CatLib.Bimonad
