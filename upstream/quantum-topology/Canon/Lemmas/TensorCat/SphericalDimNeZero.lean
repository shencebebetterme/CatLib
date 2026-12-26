/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Lemmas.TensorCat.ModularityCriterion
public import Canon.Lemmas.TensorCat.PivotalTwistBalanced
public import Canon.Lemmas.TensorCat.PivotalTwistTrace
public import Canon.TensorCat.SemisimpleSpherical
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Trace

@[expose] public section
/-! # The dimension of a spherical fusion category in characteristic zero -/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v u

open CategoryTheory MonoidalCategory

namespace TensorCat

section Trace

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The quantum trace of the pivotal isomorphism `X ≅ Xᘁᘁ` is the right trace of `𝟙 X`. -/
theorem quantumTrace_pivotalIso_hom (X : C) :
    quantumTraceB (PivotalCategoryB.pivotalIso X).hom = PivotalCategoryB.rightTrace (𝟙 X) := by
  unfold quantumTraceB PivotalCategoryB.rightTrace
  rw [Category.id_comp]

end Trace

section Twist

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [PivotalCategoryB C]

/-- The dimension of an object with respect to the twist of a braided pivotal category is its
right dimension. -/
theorem ribbonDim_pivotalTwist (X : C) :
    ribbonDim (pivotalTwist C pivotalIso pivotalIso_naturality) X =
      PivotalCategoryB.rightTrace (𝟙 X) := by
  rw [ribbonDim, ribbonTrace, Category.id_comp, pivotalTwist_hom_app_comp_drinfeldMorphism,
    quantumTrace_pivotalIso_hom]

end Twist

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsFusion k C]

end Fusion

end TensorCat

namespace CategoryTheory.PivotalCategoryB

open TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [IsFusion k C]

end CategoryTheory.PivotalCategoryB

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

end TensorCat
