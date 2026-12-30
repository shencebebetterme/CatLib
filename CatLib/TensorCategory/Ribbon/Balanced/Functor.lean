/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Ribbon.Properties
public import CatLib.TensorCategory.Ribbon.Balanced
public import Mathlib.CategoryTheory.Monoidal.Functor

@[expose] public section
/-!
# Ribbon functors

Monoidal functors between ribbon categories that respect the braidings and the twists. Duals are
respected by every monoidal functor, so nothing is asked of them.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace CatLib.FusionCategory

universe v₁ v₂ u₁ u₂

/-- A ribbon functor: a monoidal functor between ribbon categories that carries the braiding to
the braiding and the twist to the twist.

-/
structure IsRibbonFunctor {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] [r : RibbonStructure C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
    [BraidedCategory D] [RightRigidCategory D] [s : RibbonStructure D] (F : C ⥤ D) [F.Monoidal] :
    Prop where
  /-- The braiding goes to the braiding. -/
  map_braiding : ∀ X Y : C,
    μ F X Y ≫ F.map (β_ X Y).hom = (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X
  /-- The twist goes to the twist. -/
  map_twist : TensorCategory.PreservesTwist F r.θ s.θ

variable {C D : Type*} [Category* C] [Category* D]
  [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D]
  [RightRigidCategory C] [RightRigidCategory D] [RibbonStructure C] [RibbonStructure D]

/-- The braided structure of a ribbon functor. -/
@[instance_reducible]
def IsRibbonFunctor.braided {F : C ⥤ D} [F.Monoidal] (hF : IsRibbonFunctor F) : F.Braided where
  braided := hF.map_braiding

end CatLib.FusionCategory
