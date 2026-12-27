/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:02:45 +08:00
-/
module

public import CatLib.TensorCategory.Module.FiniteRightExactBimodule
public import CatLib.TensorCategory.Module.DualCenterTensor
public import CatLib.TensorCategory.Center.RelativePushLift
public import CatLib.CategoryTheory.Monoidal.CenterOpposite
public import CatLib.CategoryTheory.Monoidal.Centralizer.Image
public import CatLib.CategoryTheory.Monoidal.CenterPseudofunctor
public import CatLib.CategoryTheory.Abelian.DeligneProduct.ProductFunctor
public import CatLib.TensorCategory.Center.PositiveAction

/-! # The central pair on right exact bimodule endofunctors

For functional composition the left action reverses braiding and the right
action preserves it. Both come from the relative center of the right action
on the left dual. Their centrality follows before transporting to bimodule
endofunctors, while their half-braidings are the two lineators.

See Kong–Zheng, *The center functor is fully faithful*, §3, and
quantum-topology R963–R965 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open Functor.LaxLeftLinear Functor.LaxMonoidal Functor.OplaxMonoidal
open FusionCenter
attribute [local instance] monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D] (M : FiniteBimoduleCategory k C D)
local notation "B" => M.endCat
local notation "L" => DualModuleCategory.centerAction C M.carrier k
local notation "R" => M.rightActionDual

/-- Left translation, with its half-braiding against bimodule endofunctors. -/
def centerLeft : Center C ⥤ Center B :=
  L ⋙ RelativeCenter.centralLift R

/-- Right translation with the reversed tensor category as source. -/
def centerRightMop : Center Dᴹᵒᵖ ⥤ Center B :=
  RelativeCenter.pushLift R

/-- Inverting half-braidings on the source gives the right action of the usual center. -/
def centerRight : Center D ⥤ Center B :=
  CenterOpposite.functor D ⋙ M.centerRightMop

instance : M.centerLeft.Monoidal := by unfold centerLeft; infer_instance
instance : M.centerRightMop.Monoidal := by unfold centerRightMop; infer_instance

@[instance_reducible] def centerLeftBraided : letI := reverseBraiding (Center C)
                                             M.centerLeft.Braided := by
  have b : letI := reverseBraiding (Center C)
           (L).Braided := by
    letI := reverseBraiding (Center (DualModuleCategory C M.carrier k))
    letI : (L).Braided := DualModuleCategory.centerActionBraided k C M.carrier
    exact PositiveAction.reverseBoth (L)
  letI := reverseBraiding (Center C)
  letI : (L).Braided := b
  unfold centerLeft
  infer_instance

@[instance_reducible] def centerRightMopBraided : letI := reverseBraiding (Center Dᴹᵒᵖ)
                                                 M.centerRightMop.Braided := by
  letI := reverseBraiding (Center Dᴹᵒᵖ)
  letI := RelativeCenter.pushLiftBraided R
  unfold centerRightMop
  infer_instance

instance : M.centerRight.Braided := by
  have a : letI := reverseBraiding (Center Dᴹᵒᵖ)
           (CenterOpposite.functor D).Braided := by
    letI := reverseBraiding (Center D)
    letI := CenterOpposite.braided (C := D)
    exact PositiveAction.reverseBoth (CenterOpposite.functor D)
  letI := reverseBraiding (Center Dᴹᵒᵖ)
  letI : (CenterOpposite.functor D).Braided := a
  letI := M.centerRightMopBraided
  unfold centerRight
  infer_instance

/-- The two actions centralize each other. -/
theorem centerLeft_centralizes_right (Z : Center C) (W : Center D) :
    Centralizes (M.centerLeft.obj Z) (M.centerRight.obj W) :=
  RelativeCenter.centralLift_centralizes_pushLift R ((L).obj Z)
    ((CenterOpposite.functor D).obj W)

/-- The functor on pairs of central objects. -/
def centerPair : Center C × Center D ⥤ Center B :=
  M.centerLeft.prod M.centerRight ⋙ tensor (Center B)

instance : M.centerPair.Monoidal := by unfold centerPair; infer_instance

theorem centerPair_braided : letI := reverseBraiding (Center C)
                             TensorCategory.IsProdBraided M.centerPair := by
  let := reverseBraiding (Center C)
  let := M.centerLeftBraided
  exact TensorCategory.isProdBraided_prod_comp_tensor M.centerLeft M.centerRight M.centerLeft_centralizes_right

end CatLib.FiniteBimoduleCategory
