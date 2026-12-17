/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:00:59 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiagonalClosing
public import CatLib.FusionCategory.Frobenius.ActionIteration

/-! # The endomorphism obtained by closing the diagonal action

This is the algebraic identification in §8.2 of Hexagon 2612.01644v2.
The representing object, its dimension and the action on test columns
are computed here, independently of the existence of norms.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.DiagonalObject
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter Limits
open Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod Classical
attribute [local instance] FusionCategory.reverseTensor Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe l v
variable (k : Type l) [Field k] [IsAlgClosed k] {C E : Type*} [Category.{v} C] [Category.{v} E]
    [FusionCategory k C] [FusionCategory k E] [Fintype (SimpleClass C)]
    (T : DeligneTensorProduct.{v, max (v+1) l} k C Cᴹᵒᵖ E) [T.tensor.obj.Monoidal]

local notation "J" => T.tensor.obj
local notation "B" => obj k T
local notation "H" => pair k T
variable {X Y U V : C}

variable (p : PivotalStructure C) (r : PivotalStructure E) (hp : p.IsSpherical)
    (hL : ∀ (X : C) [Simple X],
      pivotalDimension k r (T.tensor.obj.obj (X, 𝟙_ Cᴹᵒᵖ)) = pivotalDimension k p X)
    (hR : ∀ (Y : C) [Simple Y],
      pivotalDimension k r (T.tensor.obj.obj (𝟙_ C, mop Y)) = pivotalDimension k p Y)

include hp hL hR

theorem test_partialTrace (f g : V ⟶ V) :
    test k T p f g ≫ actionPartialTrace r (action k T ((Vᘁ : C) ⊗ V)) =
      ((∑ i : SimpleClass C, pivotalDimension k p i.rep ^ 2) *
        comparisonTrace k p.iso V (f ≫ g)) • 𝟙 (𝟙_ E) := by
  have h := actionPartialTrace_scalar k r (action k T ((Vᘁ : C) ⊗ V))
    (test k T p f g) _ (action_diagonalTest k T p hp f g)
  rw [dimension k T p hp r hL hR, mul_comm] at h
  exact h

/-- The inverse trace tensor is the closure of the partial trace of the
explicit action. No boundedness or local arithmetic enters this identity. -/
theorem close_partialTrace (V : C) :
    closeEquiv k T p V (actionPartialTrace r (action k T ((Vᘁ : C) ⊗ V))) =
      (deligneDiagonal k T p V (∑ i : SimpleClass C, pivotalDimension k p i.rep ^ 2)).asHom := by
  change (End.of (closeEquiv k T p V (actionPartialTrace r (action k T ((Vᘁ : C) ⊗ V))))).asHom = _
  apply congrArg End.asHom
  apply (deligneTrace_iff k T p r hL hR _ _).mp
  intro f g
  let : Simple (𝟙_ E) := FusionCategory.simpleUnit k
  apply smul_left_injective k (id_nonzero (𝟙_ E))
  exact (test_close k T p r hp hL hR _ f g).symm.trans (test_partialTrace k T p r hp hL hR f g)

end CatLib.Frobenius.DiagonalObject
