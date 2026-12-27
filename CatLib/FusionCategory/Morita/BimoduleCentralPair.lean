/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:24:06 +08:00
-/
module

public import CatLib.FusionCategory.Morita.RightCentralEndofunctor
public import CatLib.CategoryTheory.Monoidal.Centralizer.Image
public import CatLib.CategoryTheory.Monoidal.CenterPseudofunctor
public import CatLib.CategoryTheory.Abelian.DeligneProduct.ProductFunctor
public import CatLib.TensorCategory.Center.PositiveAction

/-! # The central pair on bimodule endofunctors

For functional composition the left action reverses braiding and the right
action preserves it. Both come from the relative center of the right action
on the left dual. Their centrality follows before transporting to bimodule
endofunctors, while their half-braidings are the two lineators.

See Kong–Zheng, *The center functor is fully faithful*, §3, and
quantum-topology R963–R965 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open Functor.LaxLeftLinear Functor.LaxMonoidal Functor.OplaxMonoidal
open FusionCenter
attribute [local instance] monoidalOppositeLeftAction linearModule
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [MultifusionCategory k C] [MultifusionCategory k D] (M : FiniteSemisimpleBimoduleCategory k C D)
local notation "B" => (BimoduleFunctor C D M.carrier M.carrier)ᴹᵒᵖ
local notation "L" => DualModuleCategory.centerAction C M.carrier k
local notation "R" => M.rightActionDual
local notation "H" => mapEquivalence M.fromRelativeCenter

/-- Left translation, with its half-braiding against bimodule endofunctors. -/
def centerLeft : Center C ⥤ Center B :=
  L ⋙ RelativeCenter.centralLift R ⋙ H

/-- Right translation with the reversed tensor category as source. -/
def centerRightMop : Center Dᴹᵒᵖ ⥤ Center B :=
  RelativeCenter.pushLift R ⋙ H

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

theorem centerLeft_forget : M.centerLeft ⋙ Center.forget B = M.centralEndofunctor := rfl
theorem centerRightMop_forget : M.centerRightMop ⋙ Center.forget B = M.rightCentralEndofunctor := rfl

/-- The two actions centralize each other. -/
theorem centerLeft_centralizes_right (Z : Center C) (W : Center D) :
    Centralizes (M.centerLeft.obj Z) (M.centerRight.obj W) :=
  (RelativeCenter.centralLift_centralizes_pushLift R ((L).obj Z)
    ((CenterOpposite.functor D).obj W)).map (H)

/-- The functor on pairs of central objects. -/
def centerPair : Center C × Center D ⥤ Center B :=
  M.centerLeft.prod M.centerRight ⋙ tensor (Center B)

instance : M.centerPair.Monoidal := by unfold centerPair; infer_instance

theorem centerPair_braided : letI := reverseBraiding (Center C)
                             TensorCategory.IsProdBraided M.centerPair := by
  let := reverseBraiding (Center C)
  let := M.centerLeftBraided
  exact TensorCategory.isProdBraided_prod_comp_tensor M.centerLeft M.centerRight M.centerLeft_centralizes_right

private theorem fromRelativeCenter_crossing (Z : Center (RelativeCenter R))
    (T : B) (m : M.carrier) :
    ((((H).obj Z).2.β T).hom).unmop.hom.app m =
      ((Z.2.β (M.bimoduleCenter.obj T)).hom).f.unmop.hom.hom.app m := by
  let U := M.bimoduleCenter.obj T
  have h := congrArg (fun f => f.unmop.hom.app m)
    (mapEquivalence_crossing M.fromRelativeCenter Z U)
  have t := congrArg (fun f => f.unmop.hom.app m)
    (Functor.Monoidal.μ_δ M.fromRelativeCenter U Z.1)
  change (μ M.fromRelativeCenter U Z.1).unmop.hom.app m ≫
    (δ M.fromRelativeCenter U Z.1).unmop.hom.app m = 𝟙 _ at t
  erw [fromRelativeCenter_tensor, Category.id_comp] at t
  change _ = (μ M.fromRelativeCenter Z.1 U).unmop.hom.app m ≫
    (Z.2.β U).hom.f.unmop.hom.hom.app m ≫ (δ M.fromRelativeCenter U Z.1).unmop.hom.app m at h
  erw [fromRelativeCenter_tensor, Category.id_comp, t, Category.comp_id] at h
  exact h

/-- The left half-braiding is exactly the left lineator of the test functor. -/
theorem centerLeft_crossing (Z : Center C) (T : B) (m : M.carrier) :
    ((M.centerLeft.obj Z).2.β T).hom.unmop.hom.app m = μₗ T.unmop.toFunctor Z.1 m :=
  fromRelativeCenter_crossing M ((RelativeCenter.centralLift R).obj ((L).obj Z)) T m

/-- The right half-braiding is exactly the right lineator of the test functor. -/
theorem centerRightMop_crossing (Z : Center Dᴹᵒᵖ) (T : B) (m : M.carrier) :
    ((M.centerRightMop.obj Z).2.β T).hom.unmop.hom.app m = μₗ T.unmop.toFunctor Z.1 m :=
  fromRelativeCenter_crossing M ((RelativeCenter.pushLift R).obj Z) T m

end CatLib.FiniteSemisimpleBimoduleCategory
