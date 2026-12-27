/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:37:55 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.Slices

/-! # A bimodule realization of the relative Deligne product

The exterior lineators are the evaluations of the lifted translations.
Interchange follows from the tensorator on lifted endofunctors. The two
remaining balancing squares are the balancedness of the comparison maps.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite
open scoped CategoryTheory.Prod MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear
attribute [local instance] endofunctorMonoidalCategory MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
universe u z
variable {k : Type*} [Field k]
    {C D E : Type z} [Category.{u} C] [Category.{u} D] [Category.{u} E]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D] [FiniteMultitensorCategory k E]
    {M : FiniteBimoduleCategory.{max u z,u} k C D}
    {N : FiniteBimoduleCategory.{max u z,u} k D E}

namespace BalancedProduct
variable (S : M.BalancedProduct N)
local notation "T" => S.model
local notation "B" => S.model.tensor.obj
local notation "J" => S.model.endProduct
local notation "L" => leftPair M N
local notation "R" => rightPair M N
local notation "P" => S.carrier

theorem interchange (X : C) (m : M.carrier) (n : N.carrier) (Y : E) :
    μₗ (MonoidalRightAction.actionRight (P) Y) X ((B).toFunctor.obj (m,n)) ≫
      (S.leftIso X m n).hom ⊵ᵣ Y ≫ (S.rightIso Y (X ⊙ₗ m) n).hom =
      X ⊴ₗ (S.rightIso Y m n).hom ≫ (S.leftIso X m (n ⊙ᵣ Y)).hom := by
  let U := (L).obj (mop X)
  let V := (R).obj Y
  let c : V ⊗ U ≅ U ⊗ V :=
    (CommutingTranslations.pair M.exactLeftTranslations N.exactTranslations).swap (mop X) Y
  let p := (B).toFunctor.obj (m,n)
  have h : ((J).map c.hom).app p ≫ ((T).pureIso (U ⊗ V) m n).hom =
      ((T).pureIso (V ⊗ U) m n).hom := by
    rw [(T).endMap_app]
    change _ ≫ (B).toFunctor.map ((𝟙 _ ≫ 𝟙 _) ×ₘ (𝟙 _ ≫ 𝟙 _)) = _
    rw [Category.id_comp, Category.id_comp]
    change _ ≫ (B).toFunctor.map (𝟙 _) = _
    rw [(B).toFunctor.map_id, Category.comp_id]
  have a := (T).endTensor_app U V m n
  have b := (T).endTensor_app V U m n
  change (((T).endTensor V U).hom.app p ≫ ((J).map c.hom).app p ≫
      ((T).endTensor U V).inv.app p) ≫
    ((J).obj V).map ((T).pureIso U m n).hom ≫
      ((T).pureIso V (X ⊙ₗ m) n).hom =
    ((J).obj U).map ((T).pureIso V m n).hom ≫
      ((T).pureIso U m (n ⊙ᵣ Y)).hom
  refine Eq.trans (congrArg (fun f => _ ≫ f) a.symm) (Eq.trans ?_ b)
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id_app_assoc, h]

theorem balanceLeft (X : C) (m : M.carrier) (d : D) (n : N.carrier) :
    (S.leftIso X (m ⊙ᵣ d) n).hom ≫
      ((B).first n).map (μₗ (MonoidalRightAction.actionRight M.carrier d) X m) ≫
      ((B).balance (X ⊙ₗ m) d n).hom =
      X ⊴ₗ ((B).balance m d n).hom ≫ (S.leftIso X m (d ⊙ₗ n)).hom := by
  let F := (L).obj (mop X)
  have h := ((T).mapModuleFunctorsIso (T) F.1 F.2).hom.comm m d n
  rw [(T).mapExterior_balance] at h
  change _ = _ ≫ _ ≫ _ ≫ (B).toFunctor.map (𝟙 _) at h
  rw [(B).toFunctor.map_id, Category.comp_id] at h
  exact h.symm

theorem balanceRight (m : M.carrier) (d : D) (n : N.carrier) (Y : E) :
    (S.rightIso Y (m ⊙ᵣ d) n).hom ≫ ((B).balance m d (n ⊙ᵣ Y)).hom ≫
      ((B).second m).map (μₗ (MonoidalRightAction.actionRight N.carrier Y) d n) =
      ((B).balance m d n).hom ⊵ᵣ Y ≫ (S.rightIso Y m (d ⊙ₗ n)).hom := by
  let F := (R).obj Y
  have h := ((T).mapModuleFunctorsIso (T) F.1 F.2).hom.comm m d n
  rw [(T).mapExterior_balance] at h
  change _ = _ ≫ (B).toFunctor.map (𝟙 _) ≫ _ ≫ _ at h
  rw [(B).toFunctor.map_id, Category.id_comp] at h
  exact h.symm

/-- Both equivariances on the balanced functor, including interchange and
compatibility with the balancing over the middle tensor category. -/
def outer : (B).OuterActions C E where
  leftLinear n := (S.firstModule n).linear
  rightLinear m := (S.secondModule m).toRightLinear
  left_naturality X m {_ _} g := by
    have h := (T).pureIso_natural ((L).obj (mop X)) (𝟙 m) g
    rw [CategoryTheory.Functor.map_id] at h
    exact h
  right_naturality f n Y := by
    have h := (T).pureIso_natural ((R).obj Y) f (𝟙 n)
    rw [CategoryTheory.Functor.map_id] at h
    exact h
  interchange := S.interchange
  balance_left := S.balanceLeft
  balance_right := S.balanceRight

/-- The chosen balanced product with all its outer equivariance data. -/
def tensor : BimoduleTensorProduct.{u,max u z} k C D E M.carrier N.carrier S.toBimodule.carrier where
  toRelativeDeligneTensorProduct := S.model
  outer := S.outer

end BalancedProduct

/-- The canonical bimodule pairing exhibiting the relative product. -/
def relativeTensor (M : FiniteBimoduleCategory.{max u z,u} k C D)
    (N : FiniteBimoduleCategory.{max u z,u} k D E) :
    BimoduleTensorProduct.{u,max u z} k C D E M.carrier N.carrier (M.relativeProduct N).carrier :=
  (M.balancedProduct N).tensor

end CatLib.FiniteBimoduleCategory

namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite
open scoped CategoryTheory.Prod MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear
attribute [local instance] endofunctorMonoidalCategory MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
universe u z
variable {k : Type*} [Field k]
    {C D E : Type z} [Category.{u} C] [Category.{u} D] [Category.{u} E]
    [MultifusionCategory k C] [MultifusionCategory k D] [MultifusionCategory k E]
    {M : FiniteSemisimpleBimoduleCategory.{max u z,u} k C D}
    {N : FiniteSemisimpleBimoduleCategory.{max u z,u} k D E}

/-- The linear tensor of semisimple models has the same exterior actions. -/
def BalancedProduct.tensor (S : M.BalancedProduct N) :
    BimoduleTensorProduct.{u,max u z} k C D E M.carrier N.carrier S.toBimodule.carrier :=
  S.toFinite.tensor

/-- The canonical bimodule pairing exhibiting the relative product. -/
def relativeTensor [IsAlgClosed k] [CharZero k] (M : FiniteSemisimpleBimoduleCategory.{max u z,u} k C D)
    (N : FiniteSemisimpleBimoduleCategory.{max u z,u} k D E) :
    BimoduleTensorProduct.{u,max u z} k C D E M.carrier N.carrier (M.relativeProduct N).carrier :=
  (M.balancedProduct N).tensor

end CatLib.FiniteSemisimpleBimoduleCategory
