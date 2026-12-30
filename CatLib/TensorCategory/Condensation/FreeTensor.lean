/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 00:31:40 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.CentralFree

/-! # The free-module functor is strong monoidal

For a commutative algebra in a braided category, insertion of its unit
identifies `X ⊗ M` with `(X ⊗ A) ⊗_A M`. Applying this to a free module
identifies the oplax tensorator of the free-forgetful adjunction.
-/

@[expose] public section
noncomputable section
namespace CatLib.RightModules
open CategoryTheory BraidedCategory Limits MonoidalCategory MonoidalLeftAction MonObj
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

/-- The ambient braiding supplies the central structure of every commutative algebra. -/
@[instance_reducible] def braidedCentralMonObj (A : Mon C) [IsCommMonObj A.X] : CentralMonObj A.X where
  half := ((Center.ofBraided C).obj A.X).2
  one X := by
    change η[A.X] ▷ X ≫ (β_ A.X X).hom = _
    rw [braiding_naturality_left, braiding_tensorUnit_left]
  mul X := by
    change μ[A.X] ▷ X ≫ (β_ A.X X).hom = _
    rw [braiding_naturality_left, braiding_tensor_left_hom]
    rfl
  comm := IsCommMonObj.mul_comm A.X

variable (A : C) [MonObj A] [IsCommMonObj A] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
local instance : CentralMonObj A := braidedCentralMonObj (Mon.mk A)
local notation "T" => rightModuleMonad A

/-- The canonical base-change isomorphism `X ⊙ M ≅ F(X) ⊗_A M` of right modules. -/
def freeTensorIso (X : C) (M : RightModules A) : X ⊙ₗ M ≅ (T).free.obj X ⊗ M :=
  CentralMonObj.freeTensorIso A X M

/-- The forward map on carriers inserts `η : 𝟙 ⟶ A` and projects to the balanced quotient. -/
theorem freeTensorIso_hom (X : C) (M : RightModules A) :
    (freeTensorIso A X M).hom.f = ((T).η.app X) ▷ M.A ≫ tensorQuotient ((T).free.obj X) M :=
  CentralMonObj.freeTensorIso_hom A X M

/-- The free module on the unit is the regular module by `𝟙 ⊗ A ≅ A`. -/
def freeTensorUnitIso : (T).free.obj (𝟙_ C) ≅ 𝟙_ (RightModules A) :=
  CentralMonObj.freeTensorUnitIso A

/-- The free tensor comparison sends `F(X ⊗ Y)` isomorphically to `F(X) ⊗_A F(Y)`. -/
def freeTensoratorIso (X Y : C) : (T).free.obj (X ⊗ Y) ≅ (T).free.obj X ⊗ (T).free.obj Y :=
  CentralMonObj.freeTensoratorIso A X Y

/-- The ambient braiding equips a commutative algebra with a central
structure, so the central free-module comparison is strong monoidal. -/
instance freeMonoidal : (T).free.Monoidal :=
  CentralMonObj.freeMonoidal A

end CatLib.RightModules
