/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The right dual functor of a right rigid monoidal category is monoidal.
-/
public import CatLib.CategoryTheory.DualityFunctor.Properties
public import Mathlib.CategoryTheory.Monoidal.Rigid.Functor

@[expose] public section
/-! # The monoidal structure of the right dual functor -/

universe v u

namespace CategoryTheory

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

variable (C) in
/-- The isomorphism between the chosen right dual of the unit object and the unit object. -/
def rightDualUnitIso :
    @HasRightDual.rightDual C _ _ (𝟙_ C) (RightRigidCategory.rightDual _) ≅ 𝟙_ C :=
  rightDualIso (@HasRightDual.exact C _ _ _ (RightRigidCategory.rightDual _)) exactPairingUnit

end CategoryTheory
