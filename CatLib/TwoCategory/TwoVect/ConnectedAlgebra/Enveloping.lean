/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:28:26 +08:00
-/
module

public import CatLib.TensorCategory.Module.MultifusionSandwich
public import CatLib.TwoCategory.Morita.OrbitSplit
public import CatLib.TwoCategory.TwoVect.ConnectedAlgebra.Basic

/-! # Multiplication as an enveloping module functor

Use the matrix Deligne product `E = C ⊠ Cᵐᵒᵖ`. On the underlying linear
category only the second tensor order is changed. Acting on the unit
gives the product. The exterior comparison is a natural isomorphism
including its action on maps between pairs.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect.Enveloping
open CategoryTheory MonoidalCategory MonoidalOpposite InternalHochschild
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] (C : Type (u+1)) [Category.{u} C]
    [MultifusionCategory k C]
attribute [local instance] MultifusionCategory.reverseTensor DeligneTensorProduct.multifusionProductCategory
local notation "E" => DeligneTensorProduct.FusionProduct k C Cᴹᵒᵖ
local notation "J" => (DeligneTensorProduct.ofMultifusionMatrix k C Cᴹᵒᵖ).tensor.obj

/-- The regular bimodule as a left module over its enveloping category. -/
def regular : ModCat.{u,u+1} k E := by
  letI := multifusionAction k C
  letI := multifusionLinearModule k C
  exact ModCat.of k E C (IsMultifusionCategory.semisimple k)

/-- Multiplication with its full enveloping module functor structure. -/
def multiplication : ModCat.regular k E ⟶ regular k C :=
  ModCat.orbitMap (regular k C) (𝟙_ C)

attribute [local instance] multifusionAction

/-- On every exterior pair this functor computes the tensor product. -/
def pureIso : J ⋙ (multiplication k C).obj.toFunctor ≅
    (𝟭 C).prod (unmopEquiv C).functor ⋙ MonoidalCategory.tensor C :=
  (multifusionRegularEnvelopingAction k C).orbit

/-- The unit law already exhibits every object in the essential image. -/
theorem essSurj : (multiplication k C).obj.toFunctor.EssSurj where
  mem_essImage X :=
    ⟨(J).obj (𝟙_ C, mop (show C from X)),
      ⟨(pureIso k C).app (𝟙_ C, mop (show C from X)) ≪≫ (λ_ (show C from X))⟩⟩

/-- Multiplication admits a right adjoint with a section of the counit
internal to the category of enveloping module functors. -/
def separable [CharZero k] :
    SeparableAdjunction (multiplication k C) (ModCat.rightAdjointData (multiplication k C)).1 :=
  ModCat.separableOfEssSurj _ (essSurj k C)

end CatLib.TwoCategory.TwoVect.Enveloping
