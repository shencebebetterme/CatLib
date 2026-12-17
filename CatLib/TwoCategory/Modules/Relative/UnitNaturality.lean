/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:52:19 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.UnitSquares
public import CatLib.TwoCategory.Modules.Relative.SquareNaturality

/-! # Naturality of the two unit equivalences

The two ways round each unit square carry balanced comparisons to the
same regular action. Their canonical comparison has the prescribed value
on every exterior object.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option quotPrecheck false
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C D : Type (u+1)} [Category.{u} C] [Category.{u} D]
    [FusionCategory k C] [FusionCategory k D]
    {M N : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D} (F : M ⟶ N)

local notation "J" => F.obj.toFunctor

section Left
local notation "I" => regular k C
local notation "T" => relativeTensor (I) M
local notation "S" => relativeTensor (I) N
local notation "p" => tensorMapSquare (T) (S) (𝟙 (I)) F
local notation "L" => M.relativeLeftUnitor.hom
local notation "K" => N.relativeLeftUnitor.hom

/-- The left unit comparison for a bimodule functor. -/
def relativeLeftUnitorNatural :
    tensorMap (T) (S) (𝟙 (I)) F ≫ (K) ≅ (L) ≫ F :=
  TensorSquare.comparison
    ((p).changeTarget N.relativeLeftUnitorIso N.relativeLeftUnitor_linear)
    (TensorSquare.changeSource M.relativeLeftUnitorIso M.relativeLeftUnitor_linear
      (regularLeftSquare F))
    ((p).changeTarget_balanced N.relativeLeftUnitorIso N.relativeLeftUnitor_linear
      (TensorSquare.tensorMap_balanced _ _ _ _))
    (TensorSquare.changeSource_balanced M.relativeLeftUnitorIso M.relativeLeftUnitor_linear
      (regularLeftSquare F) (regularLeftSquare_balanced F))

@[reassoc] theorem relativeLeftUnitorNatural_app (X : C) (m : M.carrier) :
    (relativeLeftUnitorNatural F).hom.hom.hom.app ((T).tensor.obj.toFunctor.obj (X,m)) ≫
      (J).map (M.relativeLeftUnitor_pure X m).hom ≫ δₗ J X m =
    (K).obj.toFunctor.map ((p).app X m).hom ≫
      (N.relativeLeftUnitor_pure X ((J).obj m)).hom :=
  TensorSquare.comparison_hom_app
    ((p).changeTarget N.relativeLeftUnitorIso N.relativeLeftUnitor_linear)
    (TensorSquare.changeSource M.relativeLeftUnitorIso M.relativeLeftUnitor_linear
      (regularLeftSquare F))
    ((p).changeTarget_balanced N.relativeLeftUnitorIso N.relativeLeftUnitor_linear
      (TensorSquare.tensorMap_balanced _ _ _ _))
    (TensorSquare.changeSource_balanced M.relativeLeftUnitorIso M.relativeLeftUnitor_linear
      (regularLeftSquare F) (regularLeftSquare_balanced F)) X m

end Left

section Right
local notation "I" => regular k D
local notation "T" => relativeTensor M (I)
local notation "S" => relativeTensor N (I)
local notation "p" => tensorMapSquare (T) (S) F (𝟙 (I))
local notation "L" => M.relativeRightUnitor.hom
local notation "K" => N.relativeRightUnitor.hom

/-- The right unit comparison for a bimodule functor. -/
def relativeRightUnitorNatural :
    tensorMap (T) (S) F (𝟙 (I)) ≫ (K) ≅ (L) ≫ F :=
  TensorSquare.comparison
    ((p).changeTarget N.relativeRightUnitorIso N.relativeRightUnitor_linear)
    (TensorSquare.changeSource M.relativeRightUnitorIso M.relativeRightUnitor_linear
      (regularRightSquare F))
    ((p).changeTarget_balanced N.relativeRightUnitorIso N.relativeRightUnitor_linear
      (TensorSquare.tensorMap_balanced _ _ _ _))
    (TensorSquare.changeSource_balanced M.relativeRightUnitorIso M.relativeRightUnitor_linear
      (regularRightSquare F) (regularRightSquare_balanced F))

@[reassoc] theorem relativeRightUnitorNatural_app (m : M.carrier) (Y : D) :
    (relativeRightUnitorNatural F).hom.hom.hom.app ((T).tensor.obj.toFunctor.obj (m,Y)) ≫
      (J).map (M.relativeRightUnitor_pure m Y).hom ≫ δₗ J (mop Y) m =
    (K).obj.toFunctor.map ((p).app m Y).hom ≫
      (N.relativeRightUnitor_pure ((J).obj m) Y).hom :=
  TensorSquare.comparison_hom_app
    ((p).changeTarget N.relativeRightUnitorIso N.relativeRightUnitor_linear)
    (TensorSquare.changeSource M.relativeRightUnitorIso M.relativeRightUnitor_linear
      (regularRightSquare F))
    ((p).changeTarget_balanced N.relativeRightUnitorIso N.relativeRightUnitor_linear
      (TensorSquare.tensorMap_balanced _ _ _ _))
    (TensorSquare.changeSource_balanced M.relativeRightUnitorIso M.relativeRightUnitor_linear
      (regularRightSquare F) (regularRightSquare_balanced F)) m Y

end Right

end CatLib.FiniteSemisimpleBimoduleCategory
