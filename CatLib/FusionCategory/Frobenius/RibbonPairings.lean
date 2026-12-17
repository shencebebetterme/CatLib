/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:18:17 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PureCrossings
public import CatLib.FusionCategory.Frobenius.MarkPairings
public import CatLib.FusionCategory.Center.RibbonCenter
public import CatLib.TensorCategory.Ribbon.Pullback

/-! # Two-sided pairings on words, compatible with forgetting the center -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.PivotalTransport
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped CategoryTheory.Prod NNReal Classical
attribute [local instance] FusionCategory.center centerRigid FusionCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

section
variable {D : Type*} [Category* D] [MonoidalCategory D] [BraidedCategory D]
    [RigidCategory D] (r : RibbonStructure D) {X Y : D}

def turn (b : ExactPairing X Y) : Pairings X where
  dual := Y
  forward := b
  backward := @exactPairingCongrRight D _ _ Y X X
    (@BraidedCategory.exactPairing_swap D _ _ _ X Y b) (r.θ.app X)

end

variable {C D : Type 1} [Category.{0} C] [Category.{0} D]
    [FusionCategory ℂ C] [FusionCategory ℂ D] [BraidedCategory D]
    (e : D ≌ Center C) [e.functor.Braided] (p : PivotalStructure C) (hp : p.IsSpherical)
    {X Y : D} (b : ExactPairing X Y)

local notation "F" => CentralLift.base e
local notation "s" => ribbonCenterOfSpherical ℂ p hp
local notation "r" => RibbonStructure.pullback (s) e.functor

theorem central_cap (Z : Center C) :
    pivotalCap p Z.1 = ((s).θ.hom.app Z).f ▷ (Z.1ᘁ : C) ≫
      (Z.2.β (Z.1ᘁ : C)).hom ≫ ε_ Z.1 (Z.1ᘁ) := by
  have u := rightDualIso_evaluation (BraidedCategory.exactPairing_swap Z (Zᘁ : Center C))
    (RightRigidCategory.rightDual (Zᘁ : Center C)).exact
  change (drinfeldIso Z).hom ▷ (Zᘁ : Center C) ≫ ε_ (Zᘁ : Center C) _ =
    (β_ Z (Zᘁ : Center C)).hom ≫ ε_ Z _ at u
  have h : pivotalCap (centerPivotal p) Z = (s).θ.hom.app Z ▷ (Zᘁ : Center C) ≫
      (β_ Z (Zᘁ : Center C)).hom ≫ ε_ Z _ := by
    rw [← u,← comp_whiskerRight_assoc]
    change _ = (((centerPivotal p).iso.hom.app Z ≫ (drinfeldIso Z).inv) ≫
      (drinfeldIso Z).hom) ▷ _ ≫ _
    rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]
    rfl
  exact congrArg (fun f => f.f) h

theorem turn_backward :
    (push (F) (turn (r) b)).backward.evaluation' =
      ((s).θ.hom.app (e.functor.obj X)).f ▷ (F).obj Y ≫
        ((e.functor.obj X).2.β ((F).obj Y)).hom ≫
          (push (F) (turn (r) b)).forward.evaluation' := by
  change μ (F) X Y ≫ (F).map ((r).θ.hom.app X ▷ Y ≫ (β_ X Y).hom ≫ b.evaluation') ≫ η (F) =
    _ ≫ _ ≫ μ (F) Y X ≫ (F).map b.evaluation' ≫ η (F)
  have he : (F).map ((r).θ.hom.app X) = ((s).θ.hom.app (e.functor.obj X)).f :=
    congrArg (fun f => f.f) ((s).map_pullback e.functor X)
  simp only [Functor.map_comp,Category.assoc,← μ_natural_left_assoc,he]
  erw [reassoc_of% (CentralLift.back_cross e X Y)]
  rfl

theorem turn_compatible :
    ∃ g, Compatible (paired p ((F).obj X)) (push (F) (turn (r) b)) (𝟙 _) g := by
  let P := push (F) (turn (r) b)
  let v := rightDualIso P.forward (RightRigidCategory.rightDual ((F).obj X)).exact
  have hv : v.hom ▷ (F).obj X ≫ ε_ ((F).obj X) (((F).obj X)ᘁ) = P.forward.evaluation' :=
    rightDualIso_evaluation _ _
  refine ⟨v.hom,?_,?_⟩
  · rw [whiskerLeft_id,Category.id_comp]
    exact hv
  · rw [id_whiskerRight,Category.id_comp,turn_backward]
    change _ = (F).obj X ◁ v.hom ≫ pivotalCap p (e.functor.obj X).1
    erw [central_cap p hp,whisker_exchange_assoc,HalfBraiding.naturality_assoc,hv]
    rfl

end CatLib.Frobenius.PivotalTransport
