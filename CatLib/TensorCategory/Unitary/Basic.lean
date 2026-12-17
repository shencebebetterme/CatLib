/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 08:23:20 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger
public import CatLib.TensorCategory.Basic

/-! # Unitary monoidal and fusion categories -/

@[expose] public section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace CatLib

universe v u

/-- A monoidal structure on a dagger category preserves adjoints under tensor
products and has unitary associators and unit constraints. -/
class UnitaryMonoidalCategory (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [DaggerCategory C] : Prop where
  tensor_dagger {X Y X' Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g
  associator_unitary (X Y Z : C) : IsUnitaryIso (α_ X Y Z)
  leftUnitor_unitary (X : C) : IsUnitaryIso (λ_ X)
  rightUnitor_unitary (X : C) : IsUnitaryIso (ρ_ X)

/-- A complex fusion category with a specified C*-dagger and a tensor product
compatible with that dagger on the same objects and morphisms. -/
class UnitaryFusionCategory (C : Type u) [Category.{v} C] extends FusionCategory ℂ C where
  [cstar : CStarCategory C]
  [unitaryMonoidal : UnitaryMonoidalCategory C]

attribute [instance_reducible] UnitaryFusionCategory.cstar
attribute [instance 100] UnitaryFusionCategory.cstar UnitaryFusionCategory.unitaryMonoidal

/-- Assemble a unitary fusion category from compatible structures on a fixed carrier. -/
abbrev UnitaryFusionCategory.ofExisting (C : Type u) [Category.{v} C] [FusionCategory ℂ C]
    [CStarCategory C] [UnitaryMonoidalCategory C] : UnitaryFusionCategory C where

/-- A complex unitary fusion category. -/
abbrev UFC (C : Type u) [Category.{v} C] := UnitaryFusionCategory C

end CatLib
