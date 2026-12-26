/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Lemmas.TensorCat.EndScalar
public import Canon.Other.Proofs.Category.QuantumDimension
public import Canon.Other.Proofs.Category.Ribbon.Pivotal
public import Canon.TensorCat.Ribbon
public import Mathlib.CategoryTheory.Monoidal.Preadditive

@[expose] public section
/-! # Ribbon categories in the two parts of the library -/

universe v u

open CategoryTheory MonoidalCategory
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The ribbon category, in the sense of `Canon.RibbonCategory`, of a ribbon structure. -/
@[reducible]
def toOtherRibbonCategory (θ : 𝟭 C ≅ 𝟭 C) (h : IsRibbon θ) : Canon.RibbonCategory C where
  twist X := θ.app X
  twist_naturality f := θ.hom.naturality f
  twist_tensor X Y := h.1 X Y
  twist_rightDual X := (h.2 X).symm

/-- The categorical dimension of the pivotal structure of a ribbon category is the ribbon
dimension of its twist. -/
theorem catDim_toOtherRibbonCategory (θ : 𝟭 C ≅ 𝟭 C) (h : IsRibbon θ) (X : C) :
    letI := toOtherRibbonCategory θ h
    Canon.catDim X = ribbonDim θ X := by
  show Canon.leftQuantumTrace (θ.hom.app X ≫ Canon.drinfeldMorphism X) = _
  rw [ribbonDim, ribbonTrace, Category.id_comp]
  rfl

end TensorCat
