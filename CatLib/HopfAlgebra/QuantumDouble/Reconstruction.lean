/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:10:22 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteAntipode
public import CatLib.HopfAlgebra.FiniteModuleRep.TensorCategory
public import CatLib.TensorCategory.Center.Finite
public import CatLib.TensorCategory.Reconstruction.HopfAlgebra
public import CatLib.TensorCategory.Reconstruction.MonoidalComparison

/-! # The quantum double by reconstruction (EGNO 7.14.1)

The forgetful functor from the center of finite-dimensional representations to
vector spaces recovers a finite-dimensional Hopf algebra. Its action on each
central object is evaluation of a natural endomorphism. This construction is
independent of the generators and relations in Definition 7.14.5.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble

open CategoryTheory
set_option backward.isDefEq.respectTransparency false

universe u v
variable (k : Type u) (H : Type v) [Field k] [Ring H] [HopfAlgebra k H]

/-- Forget the half-braiding, then the action of `H`. -/
abbrev fiber : Center (FiniteModuleRep k H) ⥤ ModuleCat.{u} k :=
  Center.forget _ ⋙ FiniteModuleRep.forget k H

/-- EGNO Definition 7.14.1. The reconstructed double is the endomorphism
algebra of the fiber functor from the Drinfeld center. -/
abbrev reconstructed := End (fiber k H)

variable [fd : FiniteDimensional k H]
include fd

local instance repRigid : RigidCategory (FiniteModuleRep k H) :=
  FiniteModuleRep.rigidCategory (finite_antipode_bijective k H)

local instance centerRigid : RigidCategory (Center (FiniteModuleRep k H)) :=
  FusionCenter.centerRigid

local instance repFiniteTensor : FiniteTensorCategory k (FiniteModuleRep k H) :=
  FiniteModuleRep.finiteTensorCategory (finite_antipode_bijective k H)

/-- The source of reconstruction is a finite tensor category, with the
original monoidal structure on the center. -/
local instance centerFiniteTensor : FiniteTensorCategory k (Center (FiniteModuleRep k H)) :=
  CentralEnd.finiteTensor k (FiniteModuleRep k H)

/-- The forgetful functor from the center is faithful and exact, and takes
values in finite-dimensional vector spaces. -/
theorem isFiberFunctor : IsFiberFunctor k (fiber k H) where
  faithful := inferInstance
  linear := inferInstance
  preservesFiniteLimits := inferInstance
  preservesFiniteColimits := inferInstance
  finite Z := Z.1.finite

/-- The coproduct and counit come from the monoidal structure of the fiber
functor. The antipode comes from duality in the center. -/
instance hopf : HopfAlgebra k (reconstructed k H) :=
  FiberEnd.hopfOfFiberFunctor k (fiber k H) (isFiberFunctor k H)

instance finiteDimensional : FiniteDimensional k (reconstructed k H) :=
  FiberEnd.finite_of_fiberFunctor k (fiber k H) (isFiberFunctor k H)

/-- The antipode of the reconstructed double is invertible in every characteristic. -/
theorem antipode_bijective : HasBijectiveAntipode k (reconstructed k H) :=
  finite_antipode_bijective k (reconstructed k H)

/-- Send a central object to its vector space with the evaluation action. -/
def comparison : Center (FiniteModuleRep k H) ⥤ FiniteModuleRep k (reconstructed k H) :=
  letI := (isFiberFunctor k H).finite
  FiberEnd.comparison k (fiber k H)

@[simp] theorem comparison_obj_ρ (Z : Center (FiniteModuleRep k H)) (a : reconstructed k H) :
    ((comparison k H).obj Z).ρ a = (a.asHom.app Z).hom := rfl

instance comparison_linear : (comparison k H).Linear k := by
  let := (isFiberFunctor k H).finite
  exact FiberEnd.comparison_linear k (fiber k H)

instance comparison_monoidal : (comparison k H).Monoidal := by
  let := (isFiberFunctor k H).finite
  exact FiberEnd.comparisonMonoidal k (fiber k H)

instance comparison_isEquivalence : (comparison k H).IsEquivalence := by
  let := (isFiberFunctor k H).finite
  exact FiberEnd.comparison_isEquivalence k (fiber k H)

/-- The comparison is the identity on vector spaces, including the tensor
and unit comparisons. -/
theorem comparison_forget :
    MonoidallyIsomorphic (fiber k H)
      (comparison k H ⋙ FiniteModuleRep.forget k (reconstructed k H)) := by
  let := (isFiberFunctor k H).finite
  exact FiberEnd.comparison_forget_monoidallyIsomorphic k (fiber k H)

/-- The center is linearly tensor equivalent, over vector spaces, to the
finite-dimensional representations of the double of Definition 7.14.1. -/
theorem reconstruction :
    FiberEquivalent k (fiber k H) (FiniteModuleRep.forget k (reconstructed k H)) :=
  FiberEnd.reconstruction k (fiber k H) (isFiberFunctor k H)

end CatLib.QuantumDouble
