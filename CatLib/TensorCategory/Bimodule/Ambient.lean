/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Bimodule.Basic
public import CatLib.TensorCategory.Existence
public import CatLib.TensorCategory.Graded
public import CatLib.TensorCategory.Module.AlgebraObjects
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

@[expose] public section
open CatLib
/-! # Bimodules in a multitensor category -/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

namespace CatLib.TensorCategory

section Ambient

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- A multitensor category has coequalizers. -/
theorem _root_.CatLib.AdmitsMultitensor.hasCoequalizers [AdmitsMultitensor k C] : HasCoequalizers C :=
  letI := AdmitsLocallyFinite.toAbelian k C
  inferInstance

variable {C}

/-- In a multitensor category tensoring on the left with a fixed object preserves colimits:
it is a left adjoint. -/
theorem _root_.CatLib.AdmitsMultitensor.preservesColimits_tensorLeft [AdmitsMultitensor k C] (X : C) :
    PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
  letI := AdmitsMultitensor.rigidCategory k C
  (tensorLeftAdjunction (ᘁX) X).leftAdjoint_preservesColimits

/-- In a multitensor category tensoring on the right with a fixed object preserves colimits:
it is a left adjoint. -/
theorem _root_.CatLib.AdmitsMultitensor.preservesColimits_tensorRight [AdmitsMultitensor k C] (X : C) :
    PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
  letI := AdmitsMultitensor.rigidCategory k C
  (tensorRightAdjunction X (Xᘁ)).leftAdjoint_preservesColimits

end Ambient

end CatLib.TensorCategory
