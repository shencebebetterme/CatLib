/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:52:41 +08:00
-/
module

public import CatLib.TensorCategory.Module.DualExactAction
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-! # Presenting objects by a module adjoint (EGNO 7.12.11)

The counit of the left adjoint to a faithful orbit functor presents
every object of the acting category as a quotient. This works without
a splitting of the counit, in particular for the tensor unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C M : Type*}
    [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] (m : M)

/-- The orbit of `m`, as a right-exact module functor. -/
def orbitModuleFunctor : RightExactModuleFunctor C C M k :=
  ⟨actionRightModuleFunctor m, LinearModuleCategory.rightExact_right (k := k) m,
    LinearModuleCategory.linear_right (k := k) m⟩

variable [RigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [FiniteAbelianCategory k C]

/-- The left module adjoint uses exactness of the regular module category. -/
def orbitLeftAdjointData :
    Σ H : RightExactModuleFunctor C M C k,
      RightExactModuleFunctor.AdjunctionData H (orbitModuleFunctor k m) := by
  let := regularLinearModuleCategory k (C := C)
  exact RightExactModuleFunctor.leftAdjointData (orbitModuleFunctor k m)
    (fun P _ X => projective_tensor_right P X)

/-- A left adjoint to the orbit functor, with its module structure. -/
def orbitLeftAdjoint : RightExactModuleFunctor C M C k :=
  (orbitLeftAdjointData (C := C) k m).1

/-- The adjunction on the underlying categories. -/
def orbitAdjunction : (orbitLeftAdjoint k m).obj.toFunctor ⊣ actionRight C m :=
  (orbitLeftAdjointData (C := C) k m).2.adj

/-- An object in the image of the module adjoint mapping to `X`. -/
def orbitCounit (X : C) : (orbitLeftAdjoint k m).obj.toFunctor.obj (X ⊙ₗ m) ⟶ X :=
  (orbitAdjunction k m).counit.app X

instance orbitCounit_epi [(actionRight C m).Faithful] (X : C) : Epi (orbitCounit k m X) :=
  (orbitAdjunction (C := C) k m).counit_epi_of_R_faithful X

end CatLib.DualModuleCategory
