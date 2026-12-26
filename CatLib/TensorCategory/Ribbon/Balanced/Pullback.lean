/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Ribbon.Pullback
public import CatLib.TensorCategory.Ribbon.Balanced.Functor

@[expose] public section
/-!
# Pulling a ribbon structure back

A fully faithful braided monoidal functor pulls a ribbon structure back: the compatibility with
duals holds for every exact pairing, so in particular for the image of an exact pairing.
-/

open CategoryTheory MonoidalCategory ExactPairing Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CatLib
open FusionCategory

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  [RightRigidCategory D]

namespace ChosenRibbon

variable [r : RibbonStructure D] (F : C ⥤ D) [F.Braided] [F.Full] [F.Faithful]

/-- The native pullback preserves the twist and the braiding. -/
theorem isRibbonFunctor_pullback :
    @IsRibbonFunctor C _ _ _ _ (r.pullback F) D _ _ _ _ _ F _ :=
  letI := r.pullback F
  ⟨fun X Y => Functor.LaxBraided.braided X Y, fun X => r.map_pullback F X⟩

end ChosenRibbon

end CatLib
