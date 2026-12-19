/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 21:01:09 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.InducedBaseChange
public import CatLib.TensorCategory.Module.LineatorTransport
public import CatLib.TensorCategory.Module.ExteriorComposition

/-! # Compatibility of the induced action with the exterior product -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence.ExteriorRight
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.LaxLeftLinear Functor.LeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe l u v w
open MonoidalOpposite
open scoped CategoryTheory.Prod MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
section
variable {k : Type v} [Field k] {A M L W : Type*}
    [Category.{v} A] [FiniteTensorCategory k A] [Category.{v} M] [Category.{v} L] [Category.{v} W]
    [Abelian M] [Linear k M] [Abelian L] [Linear k L] [Abelian W] [Linear k W]
    [MonoidalLeftAction A M] [MonoidalLeftAction A W]
    {V : DeligneTensorProduct.{v,v+1} k L M W}

def ofFamily (G : L ⥤ ModuleFunctor A M W)
    (e : G ⋙ ModuleFunctor.forget ≅ Functor.curry.obj V.tensor.obj) :
    MixedRankOne.ExteriorAction A V where
  linear l := ModuleFunctor.transportLinear A (F := (G.obj l).toFunctor) (e.app l)
  comm {x y} f := by
    intro X m
    let K := Functor.curry.obj V.tensor.obj
    have a (n : M) : (G.map f).hom.app n ≫ (e.app y).hom.app n =
        (e.app x).hom.app n ≫ (K.map f).app n :=
      NatTrans.congr_app (e.hom.naturality f) n
    have b : (K.map f).app m ≫ (e.app y).inv.app m =
        (e.app x).inv.app m ≫ (G.map f).hom.app m :=
      NatTrans.congr_app (e.inv.naturality f) m
    change (X ⊴ₗ (e.app x).inv.app m ≫ μₗ (G.obj x).toFunctor X m ≫
        (e.app x).hom.app (X ⊙ₗ m)) ≫ (K.map f).app (X ⊙ₗ m) =
      X ⊴ₗ (K.map f).app m ≫ X ⊴ₗ (e.app y).inv.app m ≫
        μₗ (G.obj y).toFunctor X m ≫ (e.app y).hom.app (X ⊙ₗ m)
    rw [Category.assoc,Category.assoc,← a,← actionHomRight_comp_assoc,b,
      actionHomRight_comp,Category.assoc,← Category.assoc (μₗ _ _ _),(G.map f).comm,Category.assoc]

end

variable {k : Type v} [Field k] {C M : Type*} {N : Type (v+1)}
    [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k C] [Abelian M] [Linear k M] [Abelian N] [Linear k N]
    (T : DeligneTensorProduct.{v,v+1} k C M N)
variable {L W : Type (v+1)} [Category.{v} L] [Category.{v} W]
    [Abelian L] [Linear k L] [Abelian W] [Linear k W]
    [MonoidalLeftAction C L] [LinearModuleCategory C L k]
    (V : DeligneTensorProduct.{v,v+1} k L M W)

variable {B : Type*} [Category.{v} B] [FiniteTensorCategory k B]
local notation "P" => base T V
set_option quotPrecheck false
local notation "Z" => (base T V).tensor.obj.toFunctor

variable {A : Type*} [Category.{v} A] [FiniteTensorCategory k A]
    [MonoidalLeftAction A M] (i : A ⥤ B) [i.Monoidal]

def baseExterior :
    letI := rightAction T
    letI := regularRight T
    ∀ (F : B ⥤ DualModuleCategory Cᴹᵒᵖ N k) [F.Monoidal],
    letI := RestrictAction.action F N
    letI := (base T V).firstAction F
    ∀ (_ : letI := RestrictAction.action i N; (slice T).LeftLinear A),
      letI := RestrictAction.action i W
      MixedRankOne.ExteriorAction A V := by
  let := rightAction T
  let := regularRight T
  intro F _
  let := RestrictAction.action F N
  let := (base T V).firstAction F
  let := RestrictAction.action i N
  let := RestrictAction.action i W
  intro j
  let I : ModuleFunctor A M N := { toFunctor := slice T, linear := j }
  let G := (P).firstFamily F ⋙ RestrictAction.restriction i N W ⋙ I.precompose W
  refine ofFamily G ?_
  refine NatIso.ofComponents (fun l => NatIso.ofComponents
    (fun m => (unitBase T V).app (l,m)) ?_) ?_
  · rename_i l
    intro m n f
    exact (unitBase T V).hom.naturality (𝟙 l ×ₘ f)
  · intro x y f
    ext m
    have e := (unitBase T V).hom.naturality (f ×ₘ 𝟙 m)
    change (Z).map ((slice T).map (𝟙 m) ×ₘ f) ≫ _ = _ at e
    rw [CategoryTheory.Functor.map_id] at e
    exact e

end CatLib.RelativeSequence.ExteriorRight
