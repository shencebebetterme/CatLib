/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:32:47 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.CentralTensor
public import CatLib.TensorCategory.Module.FiniteModules
public import CatLib.CategoryTheory.Monoidal.LinearDescent

/-! # Additivity and linearity of tensoring over a central algebra

The quotient projections detect the two additivity and scalar equations.
These statements apply to central algebras independently of any group action.
-/

@[expose] public section
noncomputable section
namespace CatLib.CentralMonObj
open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]
    (A : C) [MonObj A] [CentralMonObj A] [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

/-- The tensor product over `A` is additive in each argument since the
forgetful tensorator `M ⊗ N ⟶ M ⊗_A N` is an epimorphism. -/
theorem monoidalPreadditive : MonoidalPreadditive (RightModules A) := by
  let (X Y : RightModules A) : Epi (μ (rightModuleMonad A).forget X Y) := by
    rw [forget_tensorator]; infer_instance
  exact monoidalPreadditiveOfEpiTensorators (rightModuleMonad A).forget

/-- Scalar linearity of the relative tensor product is detected after
precomposition by `M ⊗ N ⟶ M ⊗_A N`. -/
theorem monoidalLinear (k : Type*) [CommSemiring k] {C : Type*} [Category* C] [MonoidalCategory C]
    [Preadditive C] [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C]
    (A : C) [MonObj A] [CentralMonObj A] [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)] :
    letI := monoidalPreadditive A
    MonoidalLinear k (RightModules A) := by
  let := monoidalPreadditive A
  let (X Y : RightModules A) : Epi (Functor.LaxMonoidal.μ (rightModuleMonad A).forget X Y) := by
    rw [forget_tensorator]; infer_instance
  exact monoidalLinearOfEpiTensorators (rightModuleMonad A).forget k

end CatLib.CentralMonObj
