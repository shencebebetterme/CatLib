/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Lemmas.TensorCat.LocallyFinite
public import Canon.TensorCat.Graded
public import Canon.TensorCat.SeparableAlgebra
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Monoidal.Bimod
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

@[expose] public section
/-! # Bimodules in a multitensor category -/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

namespace TensorCat

section Ambient

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- A multitensor category has coequalizers. -/
theorem IsMultitensor.hasCoequalizers [IsMultitensor k C] : HasCoequalizers C :=
  letI := IsLocallyFinite.toAbelian k C
  inferInstance

variable {C}

/-- In a multitensor category tensoring on the left with a fixed object preserves colimits:
it is a left adjoint. -/
theorem IsMultitensor.preservesColimits_tensorLeft [IsMultitensor k C] (X : C) :
    PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
  letI := IsMultitensor.rigidCategory k C
  (tensorLeftAdjunction (ᘁX) X).leftAdjoint_preservesColimits

/-- In a multitensor category tensoring on the right with a fixed object preserves colimits:
it is a left adjoint. -/
theorem IsMultitensor.preservesColimits_tensorRight [IsMultitensor k C] (X : C) :
    PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
  letI := IsMultitensor.rigidCategory k C
  (tensorRightAdjunction X (Xᘁ)).leftAdjoint_preservesColimits

end Ambient

end TensorCat
