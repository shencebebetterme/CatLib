/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 10:30:05 +08:00
-/
module

public import CatLib.TensorCategory.Module.CentralReturns
public import CatLib.TensorCategory.Center.InverseCriterion
public import CatLib.FusionCategory.Center.GrassmannianMorita

/-! # Testing the inverse image of the canonical representation subcategory -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits FusionCenter
open scoped MonoidalLeftAction MonoidalRightAction Classical
attribute [local instance] FiniteTensorCategory.reverseTensor monoidalOppositeLeftAction
  Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4700

universe u v

private theorem right_additive {k : Type*} [Field k] {D M : Type*} [Category* D] [Category* M]
    [FiniteTensorCategory k D] [Abelian M] [Linear k M] [MonoidalRightAction D M]
    [LinearModuleCategory Dᴹᵒᵖ M k] (m : M) : (MonoidalRightAction.actionLeft D m).Additive := by
  let : (actionRight Dᴹᵒᵖ m).Additive := ActionEnd.additiveRight k Dᴹᵒᵖ M m
  exact ⟨fun {_ _ f g} => (actionRight Dᴹᵒᵖ m).map_add (f := f.mop) (g := g.mop)⟩

theorem MoritaModule.separating {k : Type*} [Field k]
    {C D : Type (max u v)} [Category.{v} C] [Category.{v} D]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D]
    (A : MoritaModule k C D) (Z : Center C) (m : A.carrier)
    (h : IsSumOfTensorUnits (A.transport.equiv.functor.obj Z).1) :
    SeparatingReturns Z m := by
  let := A.rightLinear
  let := right_additive (k := k) (D := D) m
  obtain ⟨T⟩ := A.dual.selected_translation
  exact T.separating Z m h

namespace TwistedGradedVec
open SubgroupDatum FiniteGroupRepresentations
attribute [local instance] fusionCategory_center FusionCategory.center braidedFusionCenter
variable {k G : Type} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
local notation "V" => Untwisted k G

theorem canonical_sum (Z : Center (V)) (h : (canonicalCopy (𝕜 := k) G).val.property Z) :
    IsSumOfTensorUnits Z.1 := by
  let := symmetricFusionStructure k G
  let := SimpleClass.fintype k (V)
  let γ := lineGrading (trivialTwist k G)
  have sur : γ.IsFaithful := (degreeClasses (trivialTwist k G)).symm.surjective
  let F := γ.representationFunctor
  let ff := γ.representationFullyFaithful sur
  obtain ⟨W,⟨e⟩⟩ := (FusionImage.property k F ff Z).mp h
  exact ⟨Module.finrank k W,⟨(Center.forget (V)).mapIso e.symm⟩⟩

end TwistedGradedVec
end CatLib
