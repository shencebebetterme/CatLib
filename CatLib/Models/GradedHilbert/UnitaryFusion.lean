/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 08:27:34 +08:00
-/
module

public import CatLib.FusionCategory.Equivalence
public import CatLib.Models.GradedHilbert.CStarCategory
public import CatLib.Models.GradedHilbert.UnitaryModel
public import CatLib.TensorCategory.Unitary.Basic

/-! # The intrinsic unitary fusion category of a graded Hilbert presentation

A presentation specifies a tensor product on graded Hilbert spaces. The
tagged carrier `U.Category` keeps its own tensor product when different
presentations use the same finite set of grades.
-/

@[expose] public section
noncomputable section

open CategoryTheory
namespace CatLib.GradedHilbert.UnitaryModel

section Monoidal

variable {C : Type*} [CategoryTheory.Category C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
variable (U : UnitaryModel C)

/-- The category of graded Hilbert spaces with the tensor product specified by `U`. -/
def Category := GradedHilbert U.Label

instance : CategoryTheory.Category U.Category :=
  inferInstanceAs (CategoryTheory.Category (GradedHilbert U.Label))

/-- The linear strong monoidal equivalence from the Hilbert representative to
the original category. Its source carries the matrix dagger. -/
def tensorEquivalence : U.Category ≌ C := U.equivalence

/-- On the untagged Hilbert carrier, install the chosen product locally to
obtain the four dagger compatibility laws. -/
theorem unitaryMonoidal : letI := U.monoidal; UnitaryMonoidalCategory (GradedHilbert U.Label) := by
  let := U.monoidal
  exact
    { tensor_dagger := U.tensor_dagger
      associator_unitary := U.associator_dagger
      leftUnitor_unitary := U.leftUnitor_dagger
      rightUnitor_unitary := U.rightUnitor_dagger }

end Monoidal

section Multifusion

variable {C : Type*} [CategoryTheory.Category C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsMultifusionCategory ℂ C] (U : UnitaryModel C)

/-- The matrix category of the presentation inherits rigidity and the
multifusion laws, including when the unit decomposes into several summands. -/
@[instance_reducible] def multifusionCategory : MultifusionCategory ℂ (GradedHilbert U.Label) := by
  letI := U.monoidal
  letI := U.additive
  letI := U.linear
  letI := U.strongMonoidal
  exact MultifusionCategory.ofMonoidalEquivalence ℂ U.equivalence

end Multifusion

section Fusion

variable {C : Type*} [CategoryTheory.Category C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] (U : UnitaryModel C)

/-- The given Hilbert presentation is an intrinsic unitary fusion category.
Rigidity and semisimplicity are transported along the presentation equivalence;
the morphism norm and adjoint are the block operator norm and conjugate transpose. -/
@[instance_reducible] def unitaryFusionCategory : UnitaryFusionCategory (GradedHilbert U.Label) := by
  letI := U.monoidal
  letI := U.additive
  letI := U.linear
  letI := U.strongMonoidal
  letI := U.finiteLabel
  exact
    { toFusionCategory := FusionCategory.ofMonoidalEquivalence ℂ U.equivalence
      cstar := instCStarCategory U.Label
      unitaryMonoidal := U.unitaryMonoidal }

/-- Each tagged presentation has one intrinsic unitary fusion structure. -/
@[instance_reducible] instance : UnitaryFusionCategory U.Category :=
  U.unitaryFusionCategory

instance : U.tensorEquivalence.functor.Additive := U.additive
instance : U.tensorEquivalence.functor.Linear ℂ := U.linear
instance : U.tensorEquivalence.functor.Monoidal := U.strongMonoidal

end Fusion

end CatLib.GradedHilbert.UnitaryModel
