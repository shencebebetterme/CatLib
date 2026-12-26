/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.UnitScalar
public import CatLib.TensorCategory.QuantumDimension
public import CatLib.TensorCategory.Ribbon.Balanced.Pivotal
public import CatLib.TensorCategory.Ribbon
public import Mathlib.CategoryTheory.Monoidal.Preadditive

@[expose] public section
set_option backward.isDefEq.respectTransparency false
/-! # Ribbon categories in the two parts of the library -/

universe v u

open CategoryTheory MonoidalCategory

namespace CatLib.TensorCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The ribbon category, in the sense of `CatLib.FusionCategory.RibbonCategory`, of a ribbon structure. -/
@[reducible]
def toOtherRibbonCategory (θ : 𝟭 C ≅ 𝟭 C) (h : IsRibbon θ) : CatLib.FusionCategory.RibbonCategory C where
  twist X := θ.app X
  twist_naturality f := θ.hom.naturality f
  twist_tensor X Y := h.1 X Y
  twist_rightDual X := (h.2 X).symm

/-- The categorical dimension of the pivotal structure of a ribbon category is the ribbon
dimension of its twist. -/
theorem catDim_toOtherRibbonCategory (θ : 𝟭 C ≅ 𝟭 C) (h : IsRibbon θ) (X : C) :
    letI := toOtherRibbonCategory θ h
    ChosenPivotal.dim X = ribbonDim θ X := by
  show quantumTraceToDoubleDual (θ.hom.app X ≫ CatLib.FusionCategory.drinfeldMorphism X) = _
  rw [ribbonDim, ribbonTrace, Category.id_comp]
  rfl

end CatLib.TensorCategory
